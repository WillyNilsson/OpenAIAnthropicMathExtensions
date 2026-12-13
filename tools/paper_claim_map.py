#!/usr/bin/env python3
"""Export paper-specific evidence from a pinned, receipt-bound research release.

This reads Git objects and archived audit output. It does not execute Lean, confer
venue certification, or establish that a formal statement implies manuscript prose.
Only the combined-release receipt schema used by this portfolio is supported.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import zipfile

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
KINDS = {"lean", "partial", "written", "conditional", "conjecture", "refuted"}
FULL_SHA = re.compile(r"[0-9a-f]{40}")
DECLARATION = re.compile(r"Extensions(?:\.[A-Za-z_][A-Za-z_0-9']*)+")
DEFAULT_RECEIPT = "verification/2026-12-13-combined/receipt.json"
DEFAULT_ARCHIVE = "verification/2026-12-13-combined/combined-evidence.zip"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"Duplicate JSON key: {key}")
        result[key] = value
    return result


def read_json(raw):
    return json.loads(raw, object_pairs_hook=unique)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def safe_path(path):
    p = PurePosixPath(path)
    require(isinstance(path, str) and path and not p.is_absolute()
            and ".." not in p.parts and ":" not in path and "\\" not in path,
            f"Unsafe repository path: {path!r}")
    return path


class Snapshot:
    def __init__(self, repo, commit, repository_url):
        require(FULL_SHA.fullmatch(commit), "Use a full 40-character commit SHA")
        require(re.fullmatch(r"https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repository_url),
                "Use a canonical public GitHub repository URL")
        self.repo, self.commit, self.url = Path(repo), commit, repository_url
        origin = self.git("config", "--get", "remote.origin.url").decode().strip().removesuffix(".git")
        if origin.startswith("git@github.com:"):
            origin = "https://github.com/" + origin.removeprefix("git@github.com:")
        require(origin == repository_url, "Declared repository URL differs from Git origin")
        resolved = self.git("rev-parse", "--verify", commit + "^{commit}").decode().strip()
        require(resolved == commit, "Commit did not resolve exactly")
        self.paths = set(self.git("ls-tree", "-r", "--name-only", commit).decode().splitlines())
        self.cache = {}

    def git(self, *args):
        return subprocess.check_output(["git", "--no-replace-objects", "-C", str(self.repo), *args],
                                       stderr=subprocess.PIPE)

    def read(self, path):
        safe_path(path)
        require(path in self.paths, f"Missing source at pinned commit: {path}")
        if path not in self.cache:
            self.cache[path] = self.git("show", f"{self.commit}:{path}")
        return self.cache[path]

    def source(self, path):
        return {"path": path, "sha256": digest(self.read(path)),
                "url": f"{self.url}/blob/{self.commit}/{path}"}

    def check(self, path, expected):
        require(re.fullmatch(r"[0-9a-f]{64}", expected), f"Invalid SHA-256 for {path}")
        actual = self.source(path)
        require(actual["sha256"] == expected, f"Source digest mismatch: {path}")
        return actual


def parse_audit(raw):
    result, totals = {}, []
    for line in raw.decode("utf-8-sig").splitlines():
        if not line.strip():
            continue
        if line.startswith("TOTAL "):
            totals.append(int(line[6:]))
            continue
        require(line.startswith("AUDIT ") and not totals, "Unexpected audit output")
        row = read_json(line[6:])
        require(set(row) == {"module", "name", "statement", "axioms"}, "Unknown audit row shape")
        name = row["name"]
        require(DECLARATION.fullmatch(name), f"Declaration must be fully qualified: {name}")
        require(name not in result, f"Duplicate audited declaration: {name}")
        require(DECLARATION.fullmatch(row["module"]), f"Invalid module: {row['module']}")
        require(isinstance(row["statement"], str) and row["statement"].strip(), f"Missing type: {name}")
        axs = row["axioms"]
        require(isinstance(axs, list) and len(axs) == len(set(axs))
                and set(axs) <= ALLOWED_AXIOMS, f"Unapproved or duplicate axioms: {name}")
        result[name] = row
    require(result and totals == [len(result)], "Audit total mismatch")
    return result


def validate_registry(registry, audit):
    require(registry.get("schema") == 1, "Unsupported registry schema")
    claims, papers = registry["claims"], registry["papers"]
    mapped, done = [], set()

    def visit(key, stack):
        require(key in claims and key not in stack, f"Missing/cyclic claim: {key}")
        if key in done:
            return
        c = claims[key]
        require(c["kind"] in KINDS and c["scope"].strip() and c["title"].strip(), f"Invalid claim: {key}")
        formal = c.get("formal", [])
        require((c["kind"] == "lean") == bool(formal), f"Incorrect formal status: {key}")
        require(all(DECLARATION.fullmatch(n) for n in formal), f"Unqualified declaration: {key}")
        require(len(c.get("uses", [])) == len(set(c.get("uses", []))), f"Duplicate dependency: {key}")
        mapped.extend(formal)
        for dep in c.get("uses", []):
            visit(dep, stack | {key})
        done.add(key)

    for key in claims:
        visit(key, set())
    require(len(mapped) == len(set(mapped)), "Duplicate declaration in registry")
    require(set(mapped) == set(audit), "Missing or unregistered compiled declaration")
    for slug, paper in papers.items():
        ids = paper["claims"]
        require(ids and len(ids) == len(set(ids)) and set(ids) <= claims.keys(),
                f"Invalid paper mapping: {slug}")


def validate_release(snapshot, receipt_path, archive_path):
    receipt_raw, archive_raw = snapshot.read(receipt_path), snapshot.read(archive_path)
    receipt = read_json(receipt_raw)
    require(digest(archive_raw) == receipt["archive_sha256"], "Archive digest mismatch")
    with zipfile.ZipFile(io.BytesIO(archive_raw)) as archive:
        entries = archive.infolist()
        require(len(entries) == len({x.filename for x in entries}), "Duplicate archive member")
        require(sum(x.file_size for x in entries) <= 256 * 1024 * 1024, "Archive too large")
        expected = receipt["archive_entries"]
        require(set(expected) == {x.filename for x in entries}, "Archive inventory mismatch")
        blobs = {}
        for entry in entries:
            safe_path(entry.filename)
            raw = archive.read(entry)
            require(digest(raw) == expected[entry.filename], f"Archive member mismatch: {entry.filename}")
            blobs[entry.filename] = raw
    for flag in ["source_unchanged", "strict_source_build", "stock_default_kernel_check",
                 "whole_import_fresh_kernel_replay"]:
        require(receipt.get(flag) is True, f"Missing successful receipt flag: {flag}")
    for stage in ["compile", "default-check", "fresh-kernel", "audit", "index", "release-check"]:
        require(receipt["logs"][stage]["exit_code"] == 0, f"Unsuccessful archived stage: {stage}")
    evidence = read_json(blobs["build/evidence.json"])
    require(evidence["base_commit"] == receipt["verified_source_commit"], "Verified source commit mismatch")
    require(FULL_SHA.fullmatch(evidence["base_commit"]), "Invalid verified source commit")
    inputs = receipt["source_sha256"]
    require(evidence["lean"]["inputs"] == inputs, "Evidence input inventory mismatch")
    require(read_json(blobs["build/lean-input.json"]) == evidence["lean"], "Lean input record mismatch")
    expected_inputs = {p for p in snapshot.paths if p.startswith("Extensions/") and p.endswith(".lean")}
    expected_inputs |= {"Extensions.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json", "tools/Audit.lean"}
    require(set(inputs) == expected_inputs, "Incomplete proof input inventory")
    input_records = [snapshot.check(path, sha) for path, sha in sorted(inputs.items())]
    require(evidence["toolchain"] == snapshot.read("lean-toolchain").decode().strip(),
            "Evidence toolchain differs from pinned source")
    packages = read_json(snapshot.read("lake-manifest.json")).get("packages", [])
    pins = {}
    for package in packages:
        require(package["name"] not in pins and package["type"] == "git"
                and FULL_SHA.fullmatch(package["rev"]), "Invalid or duplicate dependency pin")
        pins[package["name"]] = package["rev"]
    require(pins == evidence["revisions"], "Evidence dependencies differ from lockfile")
    audit = parse_audit(blobs["build/audit.log"])
    require(audit == evidence["audit"], "Compiled audit differs from evidence index")
    require(len(audit) == receipt["named_declarations"], "Receipt declaration count mismatch")
    modules = {r["module"] for r in audit.values()}
    require(len(modules) == receipt["local_modules"], "Receipt module count mismatch")
    require({m.replace(".", "/") + ".lean" for m in modules}
            == {p for p in expected_inputs if p.startswith("Extensions/")}, "Unaudited source module")
    registry = read_json(snapshot.read("research/registry.json"))
    require(registry == evidence["registry"], "Registry differs from compiled evidence")
    validate_registry(registry, audit)
    for slug, sha in evidence["sources"].items():
        snapshot.check(f"notes/{slug}.tex", sha)
    manifest = read_json(snapshot.read("papers/manifest.json"))
    snapshot.check("papers/manifest.json", receipt["release_manifest_sha256"])
    return receipt, evidence, registry, manifest, audit, input_records


def upstream_records(snapshot):
    out = []
    for name, item in read_json(snapshot.read("research/upstream.json")).items():
        require(FULL_SHA.fullmatch(item["commit"]), f"Invalid upstream run commit: {name}")
        require(digest(item["audit"].encode()) == item["body_sha256"], f"Upstream transcript mismatch: {name}")
        require(item["audit"].strip().endswith("Application replay passed"), f"No upstream replay: {name}")
        lines = [s for s in item["audit"].splitlines() if s.startswith("Checked ")]
        expected = [f"Checked {n} via #[propext, Classical.choice, Quot.sound]" for n in item["checks"]]
        require(lines == expected, f"Upstream axiom inventory mismatch: {name}")
        inputs = [snapshot.check(p, h) for p, h in sorted(item["inputs"].items())]
        out.append({"id": name, "title": item["title"], "toolchain": item["lean"],
                    "recorded_run_commit": item["commit"], "declarations": item["checks"],
                    "run_url": f"https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/actions/runs/{item['run']}/job/{item['job']}",
                    "printed_types_and_axiom_audit": item["audit"], "inputs": inputs,
                    "evidence_status": "separately archived upstream application build; source hashes match",
                    "scope": "Outside the root replay and root theorem count. Applicability to a manuscript must be checked separately. No fresh replay was performed by this exporter."})
    return out


def paper_record(snapshot, slug, registry, manifest, audit):
    require(slug in registry["papers"], f"Unknown paper: {slug}")
    paper, record = registry["papers"][slug], manifest["papers"][slug]
    bindings = {f"papers/{slug}.pdf": "pdf_sha256", f"papers/{slug}.tex": "assembled_tex_sha256",
                f"papers/{slug}.json": "metadata_sha256", f"papers/{slug}.bib": "bibliography_sha256",
                f"notes/{slug}.tex": "note_sha256"}
    if "reading_record_sha256" in record:
        bindings[f"reviews/{slug}.md"] = "reading_record_sha256"
    artifacts = [snapshot.check(p, record[k]) for p, k in bindings.items()]
    for path, sha in record["modules"].items():
        snapshot.check(path, sha)
    for key, sha in record["diagnostics"].items():
        snapshot.check(f"diagnostics/{key}.py", sha)
    claims, seen = [], set()

    def add(key):
        if key in seen:
            return
        seen.add(key)
        c = registry["claims"][key]
        declarations = []
        for name in c.get("formal", []):
            row = audit[name]
            declarations.append({**row, "source": snapshot.source(row["module"].replace(".", "/") + ".lean"),
                                 "evidence_status": "compiled declaration in archived root audit",
                                 "manuscript_parity": "not inferred by this export"})
        claims.append({"claim_id": key, "title": c["title"], "kind": c["kind"], "scope": c["scope"],
                       "direct_paper_claim": key in paper["claims"], "uses": c.get("uses", []),
                       "declarations": declarations})
        for dep in c.get("uses", []):
            add(dep)

    for key in paper["claims"]:
        add(key)
    return {"paper": slug, "title": paper["title"], "artifacts": artifacts, "claims": claims,
            "unformalized_claim_ids": [c["claim_id"] for c in claims if c["kind"] != "lean"]}


def venue_comparison(path, papers, snapshot):
    raw = Path(path).read_bytes()
    record = read_json(raw)
    require(record.get("source_repo_url") == snapshot.url,
            "Venue snapshot repository differs from selected immutable source")
    matches = [p for p in papers if p["title"] == record.get("title")]
    require(len(matches) == 1, f"Venue title lacks unique selected-paper match: {path}")
    paper = matches[0]
    expected = {d["name"] for c in paper["claims"] for d in c["declarations"]}
    recorded = [c.get("lean_declaration") for c in record.get("claims", [])]
    jobs = record.get("verification_jobs", [])
    for job in jobs:
        require(job.get("repo_url") == snapshot.url and job.get("paper_id") == record["id"],
                "Venue verification job repository or paper identity mismatch")
    job_records = [{key: job.get(key) for key in
                    ("job_id", "paper_id", "repo_url", "commit_sha", "status", "runner_kind",
                     "earned_tcb", "proof_system", "report_url")} for job in jobs]
    return {"paper_id": record["id"], "paper": paper["paper"], "version": record.get("version"),
            "snapshot_sha256": digest(raw), "source_url": record.get("canonical_url"),
            "recorded_declarations": recorded,
            "bare_or_missing_names": [n for n in recorded if not isinstance(n, str) or not DECLARATION.fullmatch(n)],
            "exact_matches": sorted(expected & set(n for n in recorded if isinstance(n, str))),
            "unmatched_names": [n for n in recorded if n not in expected],
            "expected_names_absent": sorted(expected - set(n for n in recorded if isinstance(n, str))),
            "job_commits": sorted({j["commit_sha"] for j in jobs if j.get("commit_sha")}),
            "recorded_jobs": job_records,
            "pinned_commit_has_recorded_job": any(j.get("commit_sha") == snapshot.commit for j in jobs),
            "pinned_commit_has_reported_verified_job": any(j.get("commit_sha") == snapshot.commit
                                                          and j.get("status") == "verified" for j in jobs),
            "interpretation": "Exact-name comparison only. Bare names are not resolved heuristically. This does not invalidate a library replay or establish manuscript parity."}


def export(snapshot, slugs, receipt_path=DEFAULT_RECEIPT, archive_path=DEFAULT_ARCHIVE, venue_paths=()):
    receipt, evidence, registry, manifest, audit, inputs = validate_release(snapshot, receipt_path, archive_path)
    require(len(slugs) == len(set(slugs)), "Duplicate requested paper")
    papers = [paper_record(snapshot, slug, registry, manifest, audit) for slug in slugs]
    return {"schema": "supervisor-paper-evidence-v1", "repository_url": snapshot.url,
            "submission_commit": snapshot.commit, "original_replayed_commit": evidence["base_commit"],
            "toolchain": evidence["toolchain"], "dependencies": evidence["revisions"],
            "root_declaration_count": len(audit), "proof_inputs": inputs,
            "evidence_sources": [snapshot.source(receipt_path), snapshot.source(archive_path),
                                 snapshot.source("research/registry.json"), snapshot.source("papers/manifest.json")],
            "qualification": "Source hashes, archived compiled statements and manuscript artifacts are bound to this immutable commit. This is not a new Lean run, a venue certification, an originality assessment, or an automatic proof that manuscript claims follow from these types. All hypotheses remain visible in the exact statements.",
            "papers": papers, "separate_upstream_builds": upstream_records(snapshot),
            "venue_comparisons": [venue_comparison(p, papers, snapshot) for p in venue_paths]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--commit", required=True)
    parser.add_argument("--repository-url", required=True)
    parser.add_argument("--paper", action="append", required=True)
    parser.add_argument("--receipt", default=DEFAULT_RECEIPT)
    parser.add_argument("--archive", default=DEFAULT_ARCHIVE)
    parser.add_argument("--venue-snapshot", action="append", default=[])
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    try:
        data = export(Snapshot(args.repo, args.commit, args.repository_url), args.paper,
                      args.receipt, args.archive, args.venue_snapshot)
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError, zipfile.BadZipFile) as exc:
        parser.exit(1, f"Evidence export refused: {exc}\n")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"Exported {len(data['papers'])} paper mappings at {args.commit}; archived evidence only.")


if __name__ == "__main__":
    main()
