"""Check research identity, work reservations and immutable publication history.

This is a coordination gate, not a proof checker or a distributed lock.
The compiled theorem audit remains in tools/evidence.py.
"""
from __future__ import annotations

import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parents[1]
SLUG = re.compile(r"[a-z][a-z0-9]*(?:-[a-z0-9]+)*\Z")
TASK_ID = re.compile(r"\d{4}-\d{2}-\d{2}-[a-z][a-z0-9]*(?:-[a-z0-9]+)*\Z")
BRANCH = re.compile(r"(?:research|formalize|fix|supervisor|release)/\d{4}-\d{2}-\d{2}-[a-z][a-z0-9]*(?:-[a-z0-9]+)*\Z")
SHA = re.compile(r"[0-9a-f]{40}\Z")
HASH = re.compile(r"[0-9a-f]{64}\Z")
KINDS = ("lean", "partial", "written", "conditional", "conjecture", "refuted")
TASK_STATES = {"active", "ready", "blocked", "handoff", "completed", "cancelled"}
OPEN_STATES = {"active", "ready", "blocked", "handoff"}
PLAN_STATES = {"available", "active", "blocked", "handoff", "completed", "deferred"}
# Retired on 19 December 2026 at Willy Nilsson's instruction (see AGENTS.md). The repository no longer
# runs several agents at once, so branch names, task reservations for new branches and overlapping
# task scopes are not enforced. Set this to True to restore those multi-agent coordination gates.
ENFORCE_COORDINATION = False
BRIEF_RESULTS = {"ongoing", "machine-verified", "written-proof", "numerical", "conjecture",
                 "conditional", "refuted", "inconclusive", "implementation", "review"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"Duplicate JSON key: {key}")
        result[key] = value
    return result


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique)


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def git(root, *args, check=True):
    env = dict(os.environ, GIT_NO_REPLACE_OBJECTS="1")
    return subprocess.run(["git", *args], cwd=root, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=check)


def valid_path(value):
    require(isinstance(value, str) and value and "\\" not in value,
            "Paths must be nonempty repository-relative POSIX paths")
    path = PurePosixPath(value)
    require(path.parts and not path.is_absolute() and all(p not in ("", ".", "..") for p in path.parts)
            and not value.startswith("-") and "\x00" not in value,
            f"Unsafe repository path: {value!r}")
    require(not any(c in value for c in "*?[]\n\r\t"), f"Use literal paths, not globs: {value}")
    require(value.rstrip("/") == path.as_posix(), f"Use a canonical path without empty or dot segments: {value}")
    return value.rstrip("/")


def local_file(root, value):
    value = valid_path(value)
    path = root / value
    require(path.is_file() and not path.is_symlink(), f"Missing or symlinked source: {value}")
    require(path.resolve().is_relative_to(root.resolve()), f"Source escapes repository: {value}")
    return path


def destination(root, value):
    """Reject symlinked destination components before writing tracked artifacts."""
    value = valid_path(value)
    path = root / value
    current = root
    for part in PurePosixPath(value).parts:
        current = current / part
        require(not current.is_symlink(), f"Refusing a symlinked output path: {value}")
    require(path.resolve().is_relative_to(root.resolve()), f"Output escapes repository: {value}")
    return path


def overlaps(left, right):
    a, b = valid_path(left), valid_path(right)
    return a == b or a.startswith(b + "/") or b.startswith(a + "/")


def reservation_scopes(item):
    """Include a task's own summary without rewriting its historical paths."""
    scopes = [valid_path(path) for path in item.get("paths", [])]
    brief = item.get("brief")
    if brief is not None:
        require(isinstance(brief, str) and (SLUG.fullmatch(brief) or TASK_ID.fullmatch(brief)),
                f"Invalid task brief identity: {brief!r}")
        scopes.append("research/briefs/" + brief + ".json")
    return list(dict.fromkeys(scopes))


def nonempty(value, label):
    require(isinstance(value, str) and len(value.strip()) >= 12, f"Explain {label}")


def utc(value):
    require(isinstance(value, str) and re.fullmatch(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z", value),
            "Record a full UTC date and time ending Z")
    result = datetime.fromisoformat(value[:-1] + "+00:00")
    require(result.tzinfo is not None and result.utcoffset().total_seconds() == 0, "Timestamp must be UTC-aware")
    return result


def timestamp():
    return datetime.now(timezone.utc).isoformat(timespec="seconds").replace("+00:00", "Z")


def validate_catalog(root, registry, catalog):
    require(catalog.get("schema") == 1, "Unsupported catalog schema")
    papers = catalog.get("papers", {})
    require(set(papers) == set(registry["papers"]), "Catalog and registry paper keys differ")
    ids = set()
    for key, item in papers.items():
        require(SLUG.fullmatch(key), f"Invalid paper key {key}")
        stable = item.get("id")
        expected = f'OAME-{registry["papers"][key]["issue"]:03d}'
        require(stable == expected and stable not in ids, f"Stable paper ID mismatch: {key}")
        ids.add(stable)
        require(type(item.get("legacy")) is bool, f"Legacy is a Boolean admission flag: {key}")
        local_file(root, f"notes/{key}.tex")
        for suffix in ("tex", "pdf", "json", "bib"):
            local_file(root, f"papers/{key}.{suffix}")
        main = item.get("central_claims", [])
        require(main and len(set(main)) == len(main) and set(main) <= set(registry["papers"][key]["claims"]),
                f"Central claims are missing or foreign for {key}")
        nonempty(item.get("question"), f"the question for {key}")
        require(item.get("novelty") in {"not-audited", "comparison-in-progress", "candidate-extension",
                                       "known-result", "comparison-complete"}, f"Unknown novelty status: {key}")
        if not item.get("legacy", False):
            admission = read_json(local_file(root, item.get("admission", "")))
            require(admission.get("schema") == 1 and admission.get("paper_key") == key,
                    f"Admission identity mismatch: {key}")
            for name in ("question", "main_claim", "relation_to_existing", "why_separate_paper",
                         "novelty_assessment", "falsification_attempts", "formalization_target", "success_criterion"):
                nonempty(admission.get(name), f"{name} for new paper {key}")
                require(not admission[name].startswith(("State ", "List ", "Explain ", "Record ", "Name ", "Describe ", "Distinguish ")),
                        f"Replace the admission template for {key}: {name}")
            sources = admission.get("closest_primary_sources")
            require(isinstance(sources, list) and sources and all(isinstance(s, str) and "https://" in s for s in sources),
                    f"New paper {key} needs primary-source comparisons")


def validate_tasks(root, registry, policy):
    tasks = []
    for path in sorted((root / "research/tasks").glob("*.json")):
        item = read_json(path)
        key = item.get("id", "")
        require(item.get("schema") == 1 and TASK_ID.fullmatch(key) and path.stem == key,
                f"Task filename/identity mismatch: {path.name}")
        require(BRANCH.fullmatch(item.get("branch", "")) or item.get("branch") in policy["legacy_branches"],
                f"Invalid task branch: {key}")
        require(SHA.fullmatch(item.get("base_commit", "")), f"Task needs a full base commit: {key}")
        nonempty(item.get("owner"), f"owner of {key}")
        nonempty(item.get("purpose"), f"purpose of {key}")
        require(item.get("status") in TASK_STATES, f"Invalid task state: {key}")
        require(utc(item["updated_utc"]) >= utc(item["created_utc"]), f"Task timestamp order: {key}")
        require(set(item.get("papers", [])) <= set(registry["papers"]), f"Unknown paper in task {key}")
        require(set(item.get("claims", [])) <= set(registry["claims"]), f"Unknown claim in task {key}")
        paths = item.get("paths", [])
        require(paths and len(paths) == len(set(paths)), f"Task needs unique path scopes: {key}")
        for name in paths:
            valid_path(name)
        reservation_scopes(item)
        acceptance = item.get("acceptance", [])
        require(acceptance and all(isinstance(x, str) and len(x.strip()) >= 12 for x in acceptance),
                f"Task needs concrete acceptance criteria: {key}")
        if item["status"] in {"ready", "handoff", "completed"}:
            local_file(root, item.get("handoff", ""))
        if item["status"] == "completed":
            require(item.get("evidence") and all(isinstance(x, str) and x.strip() for x in item["evidence"]),
                    f"Completed task needs evidence: {key}")
        tasks.append(item)
    ids = {x["id"] for x in tasks}
    for item in tasks:
        require(set(item.get("depends_on", [])) <= ids and item["id"] not in item.get("depends_on", []),
                f"Invalid task dependency: {item['id']}")
    for i, a in enumerate(tasks):
        if a["status"] not in OPEN_STATES:
            continue
        for b in tasks[i + 1:]:
            if b["status"] not in OPEN_STATES:
                continue
            shared = sorted({p for p in reservation_scopes(a) for q in reservation_scopes(b)
                             if overlaps(p, q)})
            require(not ENFORCE_COORDINATION or not shared,
                    f"Active path collision: {a['id']} / {b['id']}: {shared}")
    return tasks


def pinned_source_url(url, commit):
    parsed = urlsplit(url)
    parts = parsed.path.strip("/").split("/")
    if parsed.scheme != "https" or parsed.query or parsed.fragment:
        return False
    if parsed.netloc.lower() == "github.com":
        return (len(parts) >= 4 and all(parts[:2]) and parts[2] in {"blob", "tree", "commit"}
                and parts[3] == commit)
    if parsed.netloc.lower() == "raw.githubusercontent.com":
        return len(parts) >= 4 and all(parts[:2]) and parts[2] == commit
    return False


def validate_briefs(root, tasks, policy):
    """Check short cross-project handoffs without upgrading their scientific status."""
    by_task = {item["id"]: item for item in tasks}
    briefs = {}
    for path in sorted((root / "research/briefs").glob("*.json")):
        item = read_json(local_file(root, path.relative_to(root).as_posix()))
        key = item.get("id", "")
        require(item.get("schema") == 1 and (SLUG.fullmatch(key) or TASK_ID.fullmatch(key))
                and path.stem == key and key not in briefs, f"Invalid research brief identity: {path.name}")
        for field in ("title", "owner", "question", "summary", "limits", "evidence", "build_scope"):
            nonempty(item.get(field), f"{field} in research brief {key}")
        require(len(item["summary"].split()) <= 180, f"Keep the research brief short: {key}")
        require(item.get("result_kind") in BRIEF_RESULTS, f"Unknown evidence category in brief {key}")
        require(SHA.fullmatch(item.get("source_commit", "")), f"Brief needs an exact source commit: {key}")
        require(isinstance(item.get("branch"), str) and item["branch"], f"Brief needs an observed branch: {key}")
        utc(item.get("updated_utc"))
        sources = item.get("sources", [])
        require(sources and all(isinstance(s, str) and s.startswith("https://")
                               and not any(c in s for c in "\n\r\t<>") for s in sources),
                f"Brief needs public source links: {key}")
        require(any(pinned_source_url(s, item["source_commit"]) for s in sources),
                f"Brief source link must pin its commit: {key}")
        for field in ("reusable", "needs"):
            require(isinstance(item.get(field), list) and item[field]
                    and all(isinstance(x, str) and 12 <= len(x.strip()) <= 700 for x in item[field]),
                    f"Brief needs concise {field}: {key}")
        task_id = item.get("task")
        if task_id:
            require(task_id in by_task, f"Brief refers to an unknown task: {key}")
        require(isinstance(item.get("connections", []), list), f"Invalid brief connections: {key}")
        briefs[key] = item
    for key, item in briefs.items():
        for link in item.get("connections", []):
            require(isinstance(link, dict) and link.get("with") in briefs and link["with"] != key,
                    f"Brief connection has no target: {key}")
            require(link.get("status") in {"hypothesis", "proved-reuse", "tested", "refuted"},
                    f"Label the evidence for a suggested connection: {key}")
            nonempty(link.get("idea"), f"the connection from {key}")
    if policy.get("briefs_required"):
        legacy = set(policy.get("legacy_brief_tasks", []))
        require(legacy <= set(by_task), "Unknown grandfathered research brief task")
        for task in tasks:
            if task["id"] in legacy:
                continue
            key = task.get("brief")
            require(key in briefs and briefs[key].get("task") == task["id"],
                    f"Task needs its own research brief: {task['id']}")
            if task["status"] in {"ready", "handoff", "completed", "cancelled"}:
                brief = briefs[key]
                require(brief["result_kind"] != "ongoing", f"Update the research brief before handoff: {task['id']}")
                require(utc(brief["updated_utc"]) >= utc(task["updated_utc"]),
                        f"Research brief predates the task handoff: {task['id']}")
    return list(briefs.values())


def validate_plan(root, registry, plan, tasks):
    require(plan.get("schema") == 1 and plan.get("tasks"), "Missing formalization plan")
    ids, by_id = set(), {x["id"]: x for x in tasks}
    for item in plan["tasks"]:
        key = item.get("id", "")
        require(SLUG.fullmatch(key) and key not in ids, f"Duplicate/invalid formalization target {key}")
        ids.add(key)
        require(item.get("priority") in (1, 2, 3) and item.get("status") in PLAN_STATES,
                f"Missing target priority/state: {key}")
        claims = item.get("claims", [])
        require(claims and set(claims) <= set(registry["claims"]), f"Unknown target claim: {key}")
        for name in ("target", "missing", "acceptance", "scope_limit"):
            nonempty(item.get(name), f"{name} for {key}")
        intended = item.get("result_claims", [])
        require(intended and len(intended) == len(set(intended)) and all(SLUG.fullmatch(x) for x in intended),
                f"Target needs explicit intended result claims: {key}")
        if item["status"] == "active":
            require(item.get("reservation") in by_id and by_id[item["reservation"]]["status"] in OPEN_STATES,
                    f"Active target has no live reservation: {key}")
        if item["status"] == "completed":
            require(item.get("evidence") and item.get("closed_claims"), f"Completed target needs evidence and exact closed claims: {key}")
            require(set(item["closed_claims"]) <= set(registry["claims"]) and
                    all(registry["claims"][k]["kind"] == "lean" for k in item["closed_claims"]),
                    f"Completed target points to an unformalized claim: {key}")
            require(set(item["closed_claims"]) == set(intended),
                    f"Completed target must close its intended results, not unrelated components: {key}")
    for item in plan["tasks"]:
        require(set(item.get("depends_on", [])) <= ids and item["id"] not in item.get("depends_on", []),
                f"Unknown target dependency: {item['id']}")
    by_target = {x["id"]: x for x in plan["tasks"]}
    def walk(key, stack):
        require(key not in stack, f"Formalization dependency cycle: {key}")
        for dep in by_target[key].get("depends_on", []):
            walk(dep, stack | {key})
    for key in ids:
        walk(key, set())
    planned = {k for x in plan["tasks"] if x["status"] != "completed" for k in x["result_claims"]}
    central = {k for p in read_json(root / "research/catalog.json")["papers"].values() for k in p["central_claims"]}
    missing = {k for k in central if registry["claims"][k]["kind"] != "lean"} - planned
    require(not missing, f"Central non-Lean claims have no formalization plan: {sorted(missing)}")


def validate_publications(publications):
    require(publications.get("schema") == 1, "Unsupported publication ledger")
    ids = set()
    for entry in publications.get("editions", []):
        key = entry.get("edition_id", "")
        require(isinstance(key, str) and key and key not in ids, f"Duplicate publication edition: {key}")
        ids.add(key)
        require(SHA.fullmatch(entry.get("source_commit", "")), f"Publication needs an exact source commit: {key}")
        require(str(entry.get("source_repository", "")).startswith("https://github.com/"), f"Missing source repository: {key}")
        require(str(entry.get("url", "")).startswith("https://"), f"Missing publication URL: {key}")
        for path, digest in entry.get("manuscript_sha256", {}).items():
            valid_path(path)
            require(HASH.fullmatch(digest), f"Invalid publication digest: {key}")
    observations = set()
    for row in publications.get("observations", []):
        key = row.get("observation_id", "")
        require(isinstance(key, str) and key and key not in observations, "Duplicate or missing observation identity")
        observations.add(key)
        require(row.get("edition_id") in ids, f"Observation refers to an unknown edition: {key}")
        utc(row.get("observed_utc"))
        require(str(row.get("source_url", "")).startswith("https://"), f"Observation needs a source: {key}")
        nonempty(row.get("summary"), f"the observation {key}")
        if "snapshot_sha256" in row:
            require(HASH.fullmatch(row["snapshot_sha256"]), f"Invalid observation digest: {key}")


def compare_base(root, base, catalog, publications, policy):
    require(SHA.fullmatch(base), "Use a full base commit SHA")
    require(git(root, "cat-file", "-t", base).stdout.strip() == "commit", "Base is not a commit")
    def old(name):
        result = git(root, "show", f"{base}:{name}", check=False)
        return json.loads(result.stdout, object_pairs_hook=unique) if result.returncode == 0 else None
    old_catalog = old("research/catalog.json")
    baseline = old_catalog["papers"] if old_catalog else {k: {} for k in (old("research/registry.json") or {"papers": {}})["papers"]}
    for key, item in baseline.items():
        require(key in catalog["papers"], f"Existing paper removed/renamed: {key}")
        if "id" in item:
            require(item["id"] == catalog["papers"][key]["id"], f"Stable ID changed: {key}")
            require(item.get("legacy", False) or not catalog["papers"][key].get("legacy", False),
                    f"An admitted paper cannot become legacy to remove its admission: {key}")
    for key, item in catalog["papers"].items():
        require(key in baseline or not item.get("legacy", False), f"New paper cannot bypass admission as legacy: {key}")
    old_pubs = old("research/publications.json")
    if old_pubs:
        current = {x["edition_id"]: x for x in publications["editions"]}
        for entry in old_pubs["editions"]:
            require(current.get(entry["edition_id"]) == entry, f"Published edition changed or removed: {entry['edition_id']}")
        observations = {x["observation_id"]: x for x in publications.get("observations", [])}
        for entry in old_pubs.get("observations", []):
            require(observations.get(entry["observation_id"]) == entry,
                    f"Publication observation changed or removed: {entry['observation_id']}")
    old_policy = old("research/coordination.json")
    if old_policy:
        require(set(old_policy["immutable_paths"]) <= set(policy["immutable_paths"]), "Existing historical protections cannot be removed")
        require(set(policy["legacy_branches"]) <= set(old_policy["legacy_branches"]), "New branches must follow the naming rule, not be grandfathered")
        if old_policy.get("briefs_required"):
            require(policy.get("briefs_required"), "Research brief requirements cannot be disabled")
            require(set(policy.get("legacy_brief_tasks", [])) <= set(old_policy.get("legacy_brief_tasks", [])),
                    "New tasks cannot bypass research summaries as legacy")
    changes = git(root, "diff", "--name-status", "-z", "--no-renames", base, "--").stdout.split("\0")
    require(changes[-1] == "" and (len(changes) - 1) % 2 == 0, "Unexpected Git diff record")
    for status, path in zip(changes[0:-1:2], changes[1:-1:2]):
        if status != "A" and any(path == p or path.startswith(p.rstrip("/") + "/") for p in policy["immutable_paths"]):
            raise ValueError(f"Historical evidence changed: {path}; add a new observation instead")


def proof_source_checks(root):
    """Early guard only; strings/comments can cause conservative false positives."""
    blocked = re.compile(r"\b(?:sorry|admit|sorryAx)\b|(?m:^\s*(?:private\s+|protected\s+)?axiom\s)")
    for path in sorted((root / "Extensions").glob("*.lean")):
        require(re.fullmatch(r"[A-Z][A-Za-z0-9]*", path.stem), f"Invalid Lean module name: {path.name}")
        source = path.read_text(encoding="utf-8")
        require(not blocked.search(source), f"Prohibited proof placeholder or axiom in {path.name}; kernel audit still required")


def check(root=ROOT, base=None, branch=None):
    registry = read_json(root / "research/registry.json")
    catalog = read_json(root / "research/catalog.json")
    plan = read_json(root / "research/formalization.json")
    pubs = read_json(root / "research/publications.json")
    policy = read_json(root / "research/coordination.json")
    require(policy.get("schema") == 1, "Unsupported coordination policy")
    if ENFORCE_COORDINATION and branch and branch != "main":
        require(BRANCH.fullmatch(branch) or branch in policy["legacy_branches"], f"Branch naming policy: {branch}")
    validate_catalog(root, registry, catalog)
    tasks = validate_tasks(root, registry, policy)
    validate_briefs(root, tasks, policy)
    if ENFORCE_COORDINATION and branch and branch != "main" and branch not in policy["legacy_branches"]:
        require(any(task["branch"] == branch for task in tasks),
                f"New research branch has no task reservation: {branch}")
    validate_plan(root, registry, plan, tasks)
    validate_publications(pubs)
    proof_source_checks(root)
    if base:
        compare_base(root, base, catalog, pubs, policy)
    return registry, catalog, plan, tasks


def escape(value):
    return str(value).replace("|", "\\|").replace("\n", " ")


def dashboards(registry, catalog, plan, tasks, briefs=()):
    portfolio = ["# Research portfolio", "", "Generated by `python3 tools/coordination.py dashboard --write`. "
                 "The claim registry is authoritative. Counts describe claim groups, not percentages of a proof.", "",
                 "[Shared research overview](RESEARCH_RADAR.md) · [Contribution rules](../AGENTS.md) · [Formalization queue](FORMALIZATION.md) · "
                 "[Exact theorem types](theorems.md) · [Published editions](../research/publications.json)", "",
                 "| Stable ID / paper | Main question | Central claim status | Lean / partial / written / conditional groups |",
                 "|---|---|---|---|"]
    for key, item in sorted(catalog["papers"].items(), key=lambda p: p[1]["id"]):
        paper = registry["papers"][key]
        counts = Counter(registry["claims"][k]["kind"] for k in paper["claims"])
        central = "; ".join(f"`{k}`: {registry['claims'][k]['kind']}" for k in item["central_claims"])
        count_text = " / ".join(str(counts[k]) for k in KINDS[:4])
        portfolio.append(f"| {item['id']} · [{escape(paper['short'])}](../notes/{key}.tex) | {escape(item['question'])} | {central} | {count_text} |")
    portfolio += ["", "A central claim can remain written while many supporting declarations compile. "
                  "A `lean` claim describes the exact printed theorem; its hypotheses still matter. "
                  "A paper is not automatically fully formalized when every item selected for its appendix is checked.", "",
                  "## Active and recent work", "", "| Task | Owner | State | Scope |", "|---|---|---|---|"]
    for task in tasks:
        portfolio.append(f"| [{task['id']}](../research/tasks/{task['id']}.json) | {escape(task['owner'])} | {task['status']} | {escape(task['purpose'])} |")
    portfolio += ["", "Reservations are advisory. Run `python3 tools/coordination.py preflight --fetch` "
                  "to inspect fresh remote refs and published reservations. A dated local table cannot establish current ownership in another chat.", "",
                  "## Published and working versions", "", "The [append-only edition ledger](../research/publications.json) "
                  "records exact published source commits. Working manuscripts may be newer. The original eleven-paper batch remains "
                  "in its frozen publication repository. Keep AI evaluation, kernel verification and completed human review separate.", ""]
    formal = ["# Formalization work queue", "", "Generated from `research/formalization.json` and the current claim registry. "
              "Priorities measure the value of closing a scientific gap. They are not publication scores or promises that a difficult theorem will be completed.", "",
              "## Prioritized interfaces", "", "| Priority / target | State | Exact intended result | Remaining boundary |", "|---|---|---|---|"]
    for item in sorted(plan["tasks"], key=lambda x: (x["priority"], x["id"])):
        formal.append(f"| P{item['priority']} · `{item['id']}` | {item['status']} | {escape(item['target'])} | {escape(item['scope_limit'])} |")
    for item in sorted(plan["tasks"], key=lambda x: (x["priority"], x["id"])):
        formal += ["", "## " + item["id"], "", "**Claims:** " + ", ".join("`"+k+"`" for k in item["claims"]), "",
                   "**Intended result claims:** " + ", ".join("`"+k+"`" for k in item["result_claims"]), "",
                   "**Missing:** " + item["missing"], "", "**Acceptance:** " + item["acceptance"]]
        if item.get("depends_on"):
            formal += ["", "**Depends on:** " + ", ".join(item["depends_on"])]
        if item.get("reservation"):
            formal += ["", f"**Reservation:** [{item['reservation']}](../research/tasks/{item['reservation']}.json)"]
        if item.get("evidence"):
            formal += ["", "**Evidence:** " + " · ".join(item["evidence"])]
    formal += ["", "## Remaining claims by manuscript", "", "This is the complete current non-Lean claim list, "
               "including conditional results. It remains visible when a selected supporting component is completed."]
    for key, paper in registry["papers"].items():
        remaining = [(k, registry["claims"][k]) for k in paper["claims"] if registry["claims"][k]["kind"] != "lean"]
        if remaining:
            formal += ["", "### " + paper["title"], ""]
            formal += [f"- `{k}` ({c['kind']}): {c['scope']}" for k, c in remaining]
    formal += ["", "A completed dependency must be registered with its actual type and source. "
               "Only then may its status change. Full operational and asymptotic claims keep their own remaining obligations.", ""]
    radar = ["# Shared research overview", "", "Read this before choosing a direction or importing another workstream's result. "
             "Summaries are written by agents and tied to observed sources. Check the current branch before editing; "
             "this page cannot see unpublished work in another chat.", "",
             "[Active reservations](../research/tasks) · [Proof queue](FORMALIZATION.md) · "
             "[Contribution instructions](../AGENTS.md)", "", "## Work in progress", "",
             "| Task | State | Owner | Branch | Current question |", "|---|---|---|---|---|"]
    active = [task for task in tasks if task["status"] in OPEN_STATES]
    for task in active:
        radar.append(f"| [{task['id']}](../research/tasks/{task['id']}.json) | {task['status']} | {escape(task['owner'])} | "
                     f"`{escape(task['branch'])}` | {escape(task['purpose'])} |")
    if not active:
        radar += ["", "No live reservation is recorded in this checkout. Fetch current remote observations before starting."]
    radar += ["", "## Results, reusable ideas and requests", "",
              "A connection labelled **hypothesis** is a research suggestion. It is not a proved implication. "
              "The build scope and limitations below remain part of every result."]
    ordered = sorted(briefs, key=lambda x: (x["updated_utc"], x["id"]), reverse=True)
    if ordered:
        radar += ["", "| Topic | Evidence category | Question |", "|---|---|---|"]
        for item in ordered:
            radar.append(f"| [{escape(item['title'])}](#brief-{item['id']}) | "
                         f"{item['result_kind']} | {escape(item['question'])} |")
    for item in ordered:
        radar += ["", f"<a id=\"brief-{item['id']}\"></a>", "", f"## {item['title']}", "", f"**{item['result_kind']}** · {item['owner']} · observed {item['updated_utc']}",
                  "", item["question"], "", item["summary"], "", "**Reusable:** " + " ".join(item["reusable"]),
                  "", "**Needs / next question:** " + " ".join(item["needs"]), "", "**Limits:** " + item["limits"],
                  "", "**Evidence:** " + item["evidence"], "", "**Build scope:** " + item["build_scope"],
                  "", f"**Observed branch:** `{item['branch']}` · **Source:** `{item['source_commit']}`", "",
                  " · ".join(f"[Source {i+1}]({url})" for i, url in enumerate(item["sources"])) +
                  f" · [Editable summary](../research/briefs/{item['id']}.json)"]
        for link in item.get("connections", []):
            radar += ["", f"**Connection ({link['status']}) to [{link['with']}](#brief-{link['with']}):** {link['idea']}"]
    radar += ["", "At a meaningful checkpoint and before a handoff, update the short summary: result, evidence, "
              "reusable construction, failed approaches and next question. Keep the full proof and logs in their source files. "
              "Regenerate this page with `python3 tools/coordination.py dashboard --write`.", ""]
    return {"docs/PORTFOLIO.md": "\n".join(portfolio), "docs/FORMALIZATION.md": "\n".join(formal),
            "docs/RESEARCH_RADAR.md": "\n".join(radar)}


def resolve_reservations(rows):
    """A matching completed record on canonical main retires old branch copies.

    Completed scope may expand, but must cover every original effective scope.
    Narrowed scopes and divergent or ambiguous identities stay visible. This is
    not a lock or a judgment that the mathematical task was correctly completed.
    """
    canonical = [row["task"] for row in rows
                 if row.get("ref") == "origin/main" and "invalid_record" not in row
                 and isinstance(row.get("task"), dict)]
    identity = ("id", "owner", "branch", "base_commit")
    active, retired = [], []
    for row in rows:
        if "invalid_record" in row:
            active.append(row)
            continue
        task = row["task"]
        if task.get("status") not in OPEN_STATES:
            continue
        matches = [item for item in canonical if item.get("id") == task.get("id")]
        done = matches[0] if len(matches) == 1 else None
        try:
            if (done and done.get("status") in {"completed", "cancelled"}
                    and all(isinstance(task.get(key), str) and task[key].strip()
                            and done.get(key) == task[key] for key in identity)
                    and isinstance(task.get("papers"), list) and done.get("papers") == task["papers"]
                    and isinstance(task.get("paths"), list) and isinstance(done.get("paths"), list)
                    and utc(done["updated_utc"]) >= utc(task["updated_utc"])):
                original_scopes = reservation_scopes(task)
                completed_scopes = reservation_scopes(done)
                if original_scopes and all(
                        any(path == scope or path.startswith(scope + "/") for scope in completed_scopes)
                        for path in original_scopes):
                    retired.append({"ref": row["ref"], "id": task["id"], "reason": "Matching terminal reservation on origin/main"})
                    continue
        except (ValueError, KeyError, TypeError):
            pass  # Malformed comparison data cannot silently release a reservation.
        active.append(row)
    return active, retired


def preflight(root=ROOT, fetch=False):
    policy = read_json(root / "research/coordination.json")
    origin = git(root, "remote", "get-url", "origin").stdout.strip()
    require(origin.removesuffix(".git") == policy["repository"], "Unexpected origin; inspect the repository before work")
    if fetch:
        git(root, "fetch", "--no-tags", "--no-recurse-submodules", "origin")
    refs = git(root, "for-each-ref", "--format=%(refname) %(objectname) %(symref)", "refs/remotes/origin").stdout.splitlines()
    observed, reservations = {}, []
    for line in refs:
        full_ref, commit, symbolic = line.split(" ", 2)
        ref = full_ref.removeprefix("refs/remotes/")
        if symbolic or ref.startswith("origin/backup/"):
            continue
        observed[ref] = commit
        listing = git(root, "ls-tree", "-r", "--name-only", commit, "--", "research/tasks").stdout.splitlines()
        for path in listing:
            if not path.endswith(".json"):
                continue
            try:
                task = json.loads(git(root, "show", f"{commit}:{path}").stdout, object_pairs_hook=unique)
                require(isinstance(task, dict) and TASK_ID.fullmatch(task.get("id", "")), "Invalid remote task identity")
                require(task.get("status") in TASK_STATES, "Invalid remote task status")
                utc(task["updated_utc"])
                require(task.get("paths"), "Remote task has no path scope")
                reservation_scopes(task)
                reservations.append({"ref": ref, "commit": commit, "task": task})
            except (ValueError, KeyError) as error:
                reservations.append({"ref": ref, "commit": commit, "invalid_record": path, "error": str(error)})
    active, retired = resolve_reservations(reservations)
    result = {"schema": 1, "captured_utc": timestamp(), "fetched": fetch, "origin": origin,
              "head": git(root, "rev-parse", "HEAD").stdout.strip(), "refs": observed,
              "remote_reservations": active, "retired_reservations": retired,
              "limitation": "Advisory observations, not a distributed lock. Old branches may retain superseded reservations; inspect their handoffs."}
    if fetch:
        path = Path(git(root, "rev-parse", "--git-path", "research-preflight.json").stdout.strip())
        require(not (path if path.is_absolute() else root / path).is_symlink(), "Refusing a symlinked preflight receipt")
        write_json(path if path.is_absolute() else root / path, result)
    return result


def new_task(args, root=ROOT):
    policy = read_json(root / "research/coordination.json")
    registry = read_json(root / "research/registry.json")
    require(TASK_ID.fullmatch(args.id) and BRANCH.fullmatch(args.branch), "Use the documented date/task/branch names")
    path = destination(root, "research/tasks/" + args.id + ".json")
    require(not path.exists(), "Task already exists; preserve its history")
    receipt = Path(git(root, "rev-parse", "--git-path", "research-preflight.json").stdout.strip())
    receipt = receipt if receipt.is_absolute() else root / receipt
    require(not receipt.is_symlink(), "Refusing a symlinked preflight receipt")
    require(receipt.is_file(), "Run preflight --fetch before reserving work")
    observed = read_json(receipt)
    age = (datetime.now(timezone.utc) - utc(observed["captured_utc"])).total_seconds()
    require(observed.get("fetched") and 0 <= age <= 900 and observed.get("head") == git(root, "rev-parse", "HEAD").stdout.strip(),
            "Preflight is stale or the local base changed; run preflight --fetch again")
    prospective = {"paths": args.path}
    if policy.get("briefs_required"):
        prospective["brief"] = args.id
    scopes = reservation_scopes(prospective)
    for item in validate_tasks(root, registry, policy):
        if item["status"] in OPEN_STATES:
            require(not any(overlaps(a, b) for a in scopes for b in reservation_scopes(item)),
                    f"Active local scope overlaps {item['id']}; arrange a handoff first")
    for row in observed["remote_reservations"]:
        require("invalid_record" not in row, "A remote task record is invalid; inspect the preflight report")
        item = row["task"]
        require(not any(overlaps(a, b) for a in scopes for b in reservation_scopes(item)),
                f"Remote scope overlaps {item.get('id')} on {row['ref']}; inspect its handoff before reserving")
    now = timestamp()
    item = {"schema": 1, "id": args.id, "branch": args.branch, "base_commit": observed["head"],
            "owner": args.owner, "status": "active", "purpose": args.purpose, "papers": args.paper,
            "claims": args.claim, "paths": args.path, "acceptance": args.acceptance,
            "created_utc": now, "updated_utc": now, "depends_on": []}
    brief_path = None
    if policy.get("briefs_required"):
        item["brief"] = args.id
        brief_path = destination(root, "research/briefs/" + args.id + ".json")
        require(not brief_path.exists(), "Research brief already exists; preserve its history")
        brief = {"schema": 1, "id": args.id, "task": args.id, "title": args.purpose,
                 "owner": args.owner, "question": args.purpose, "result_kind": "ongoing",
                 "summary": "The task has been reserved. No new mathematical conclusion is asserted at this starting checkpoint.",
                 "reusable": ["Read the source and reservation before selecting a related task."],
                 "needs": args.acceptance, "limits": "The acceptance criteria remain obligations until the work and its evidence are complete.",
                 "evidence": "Reservation and fetched starting revision only; no new proof evidence yet.",
                 "build_scope": "Use the task's documented project and preserve separate upstream build boundaries.",
                 "branch": args.branch, "source_commit": observed["head"], "updated_utc": now,
                 "sources": [policy["repository"] + "/tree/" + observed["head"]], "connections": []}
    path.parent.mkdir(parents=True, exist_ok=True)
    task_written = False
    brief_written = False
    try:
        with path.open("x", encoding="utf-8") as handle:
            task_written = True
            handle.write(json.dumps(item, indent=2, ensure_ascii=False) + "\n")
        if brief_path:
            brief_path.parent.mkdir(parents=True, exist_ok=True)
            with brief_path.open("x", encoding="utf-8") as handle:
                brief_written = True
                handle.write(json.dumps(brief, indent=2, ensure_ascii=False) + "\n")
        current_tasks = validate_tasks(root, registry, policy)
        validate_briefs(root, current_tasks, policy)
    except Exception:
        if task_written:
            path.unlink()
        if brief_written:
            brief_path.unlink()
        raise
    return path


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    verify = sub.add_parser("check", help="Validate catalog, queue, reservations and publication history")
    verify.add_argument("--base", help="Full base commit for append-only and new-paper checks")
    verify.add_argument("--branch", default=os.environ.get("GITHUB_HEAD_REF") or None)
    dash = sub.add_parser("dashboard", help="Generate the portfolio and formalization dashboards")
    group = dash.add_mutually_exclusive_group(required=True)
    group.add_argument("--write", action="store_true")
    group.add_argument("--check", action="store_true")
    pre = sub.add_parser("preflight", help="Inspect current remote refs and published task reservations")
    pre.add_argument("--fetch", action="store_true")
    task = sub.add_parser("new-task", help="Reserve local work after a fresh fetched preflight; does not create/push a branch")
    for name in ("id", "branch", "owner", "purpose"):
        task.add_argument("--"+name, required=True)
    for name in ("paper", "claim", "path", "acceptance"):
        task.add_argument("--"+name, action="append", default=[], required=name in {"path", "acceptance"})
    args = parser.parse_args(argv)
    try:
        if args.command == "check":
            registry, catalog, plan, tasks = check(base=args.base, branch=args.branch)
            print(f"Coordination checks passed: {len(catalog['papers'])} papers, {len(plan['tasks'])} proof targets, {len(tasks)} task records.")
            if not args.base:
                print("Snapshot-only check: history has not been compared. Pass --base <full-commit> before a PR.")
            print("This gate does not replace kernel replay, semantic proof review, or server-side branch protection.")
        elif args.command == "dashboard":
            data = check()
            briefs = validate_briefs(ROOT, data[3], read_json(ROOT / "research/coordination.json"))
            for name, body in dashboards(*data, briefs=briefs).items():
                path = destination(ROOT, name)
                if args.write:
                    path.write_text(body, encoding="utf-8")
                else:
                    require(path.is_file() and path.read_text(encoding="utf-8") == body, f"Stale dashboard: {name}")
            print("Dashboards written." if args.write else "Dashboards match the current registry and plan.")
        elif args.command == "preflight":
            print(json.dumps(preflight(fetch=args.fetch), indent=2))
        elif args.command == "new-task":
            print(new_task(args).relative_to(ROOT))
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"Coordination check failed: {error}\n")


if __name__ == "__main__":
    main()
