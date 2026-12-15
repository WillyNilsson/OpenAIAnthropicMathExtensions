"""Authenticate the completed PR31 artifact against its frozen Bell sources.

Run with the downloaded lean-evidence ZIP after recording terminal API metadata
in workflow-runs.json, research-jobs.json and artifacts.json. This command checks
the actual hosted outputs; it does not rerun Lean or infer success from a queue.
"""

import argparse
from datetime import datetime, timezone
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess
import zipfile


ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent
SOURCE = "7e0b199527c5195601f765d355ff02ea159f1349"
HEAD = "2ccf5198eadbabfc7d170d11504700508098895c"
BASE = "5e3d3870e17c5ede1f4ab29a64a677d5d8cf2d0f"
RUN = 49403928143
COORDINATION_RUN = 49403928155
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git(*args):
    return subprocess.check_output(["git", "--no-replace-objects", *args], cwd=ROOT)


def source_file(path, commit=SOURCE):
    return git("show", f"{commit}:{path}")


def parse_audit(body):
    records, totals = {}, []
    for line in body.decode("utf-8-sig").splitlines():
        if line.startswith("AUDIT "):
            row = json.loads(line[6:])
            require(row["name"] not in records, "Duplicate hosted declaration")
            require(set(row["axioms"]) <= ALLOWED, "Unapproved hosted axiom")
            records[row["name"]] = row
        elif line.startswith("TOTAL "):
            totals.append(int(line[6:]))
        else:
            require(not line.strip(), "Unexpected audit output")
    require(totals == [len(records)], "Hosted audit total mismatch")
    return records


def write_json(name, data):
    (OUT / name).write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def verify(archive_path):
    runs = json.loads((OUT / "workflow-runs.json").read_text())
    for run_id in (RUN, COORDINATION_RUN):
        run = next(r for r in runs if r["id"] == run_id)
        require(run["status"] == "completed" and run["conclusion"] == "success",
                f"Workflow {run_id} has not passed")
        require(run["head_sha"] == HEAD, "Workflow event refers to a different head")
    jobs = json.loads((OUT / "research-jobs.json").read_text())["jobs"]
    coordination = json.loads((OUT / "coordination-jobs.json").read_text())["jobs"]
    require(len(jobs) == 2 and len(coordination) == 1, "Unexpected hosted job scope")
    require(all(j["run_id"] == RUN for j in jobs)
            and all(j["run_id"] == COORDINATION_RUN for j in coordination),
            "Hosted job belongs to a different workflow run")
    require(all(j["status"] == "completed" and j["conclusion"] == "success"
                for j in jobs + coordination), "A hosted job did not pass")
    artifacts = json.loads((OUT / "artifacts.json").read_text())["artifacts"]
    artifact = next(a for a in artifacts if a["name"] == "lean-evidence")
    require(artifact["workflow_run"]["id"] == RUN
            and artifact["workflow_run"]["head_sha"] == HEAD,
            "Hosted artifact belongs to a different workflow run or source")
    data = archive_path.read_bytes()
    require(artifact["digest"] == "sha256:" + sha(data), "Downloaded artifact digest mismatch")
    require(artifact["size_in_bytes"] == len(data), "Downloaded artifact size mismatch")

    with zipfile.ZipFile(archive_path) as archive:
        contents = {p: archive.read(p) for p in archive.namelist() if not p.endswith("/")}

    def named(name):
        matches = [body for path, body in contents.items() if path == name or path.endswith("/" + name)]
        require(len(matches) == 1, f"Missing or ambiguous artifact member: {name}")
        return matches[0]

    toolchain = named("toolchain.txt").decode().splitlines()
    checked = [line.strip() for line in toolchain if re.fullmatch(r"[0-9a-f]{40}", line.strip())]
    require(len(checked) == 1, "No unique actual checkout in the toolchain log")
    checkout = checked[0]
    checked_tree = git("rev-parse", checkout + "^{tree}").decode().strip()
    head_tree = git("rev-parse", HEAD + "^{tree}").decode().strip()
    require(checked_tree == head_tree, "Checked merge tree differs from the publication head")
    require(git("show", "-s", "--format=%P", checkout).decode().split() == [BASE, HEAD],
            "Unexpected synthetic-merge parents")
    inputs = json.loads(named("lean-input.json"))
    frozen = json.loads(source_file("research/bell-strong-converse/verification/root_lean_inputs.json"))
    require(inputs == frozen, "Hosted proof inputs or Lean version differ from the frozen source")
    for path, digest in inputs["inputs"].items():
        require(sha(source_file(path, checkout)) == digest, f"Checked Git proof input differs: {path}")

    hosted = parse_audit(named("audit.log"))
    original = parse_audit(source_file("research/bell-strong-converse/verification/root_axiom_audit.txt"))
    require(hosted == original and len(hosted) == 1676, "Hosted theorem types differ from local audit")
    require(len({row["module"] for row in hosted.values()}) == 129, "Hosted module count mismatch")
    kernel = named("kernel.log").decode().strip().splitlines()
    require("replaying Extensions with --fresh" in kernel and kernel[-1] == "Fresh replay passed",
            "Missing fresh imported-environment replay completion")
    evidence = json.loads(named("evidence.json"))
    require(evidence["audit"] == hosted and evidence["lean"] == inputs, "Evidence and raw audit disagree")
    receipt = json.loads(source_file("research/bell-strong-converse/verification/ROOT_VERIFICATION.json"))
    require(evidence["revisions"] == receipt["dependency_revisions"], "Dependency revisions differ")
    require(evidence["sources"]["bell-formation"] == receipt["manuscript_source_sha256"]["bell-formation"],
            "Hosted Bell manuscript source differs")
    require(sha(named("bell-formation.tex")) == receipt["assembled_source_sha256"]["bell-formation"],
            "Hosted assembled Bell manuscript differs")
    require(named("bell-formation.pdf") == source_file("papers/bell-formation.pdf", HEAD),
            "Hosted rebuilt Bell PDF differs from the preserved published PDF")
    require(named("numbers.json") == source_file("research/expected.json"), "Hosted numerical evidence differs")

    write_json("artifact-members.json", {p: {"bytes": len(b), "sha256": sha(b)} for p, b in contents.items()})
    (OUT / "hosted-audit.json.gz").write_bytes(gzip.compress(
        json.dumps(hosted, sort_keys=True, ensure_ascii=False).encode(), mtime=0))
    (OUT / "hosted-evidence.json.gz").write_bytes(gzip.compress(named("evidence.json"), mtime=0))
    for src, dst in [("toolchain.txt", "toolchain.txt"), ("lean-input.json", "lean-input.json"),
                     ("kernel.log", "kernel.txt"), ("compile.log", "compile.txt"),
                     ("default-check.log", "ordinary-replay.txt"),
                     ("rebuilt-pdf.sha256", "rebuilt-pdf.sha256")]:
        (OUT / dst).write_bytes(named(src))

    result = {
        "schema": 1,
        "observed_utc": datetime.now(timezone.utc).isoformat(timespec="seconds").replace("+00:00", "Z"),
        "status": "passed",
        "pull_request": 31,
        "scientific_source_commit": SOURCE,
        "publication_head": HEAD,
        "event_head_sha": HEAD,
        "actual_checked_checkout": checkout,
        "checked_tree": checked_tree,
        "publication_tree": head_tree,
        "checked_merge_parents": [BASE, HEAD],
        "workflow_runs": [RUN, COORDINATION_RUN],
        "jobs": [{k: j[k] for k in ("id", "name", "status", "conclusion")} for j in jobs + coordination],
        "lean_artifact": {"id": artifact["id"], "sha256": sha(data), "size_in_bytes": len(data)},
        "proof_inputs": len(inputs["inputs"]),
        "public_declarations": len(hosted),
        "root_modules": 129,
        "new_declarations": 98,
        "all_1676_types_modules_and_axiom_sets_match_original": True,
        "allowed_axioms": sorted(ALLOWED),
        "proof_input_version": inputs["version"],
        "dependency_revisions": evidence["revisions"],
        "bell_manuscript_source_sha256": evidence["sources"]["bell-formation"],
        "bell_assembled_tex_sha256": sha(named("bell-formation.tex")),
        "preserved_published_bell_pdf_sha256": sha(source_file("papers/bell-formation.pdf", HEAD)),
        "hosted_rebuilt_bell_pdf_sha256": sha(named("bell-formation.pdf")),
        "hosted_rebuilt_bell_pdf_byte_identical": True,
        "qualification": "Completed hosted clean strict compilation, ordinary replay, compiled type/transitive-axiom audit, fresh imported-environment replay, numerical and manuscript gates. Actual synthetic-merge checkout authenticated from artifact logs and Git objects. Same Lean kernel implementation; pinned dependency cache reused. This is not human peer review, full analytic cost evaluation or external scientific-edition approval.",
    }
    write_json("HOSTED_VERIFICATION.json", result)
    print(json.dumps({"status": "passed", "checkout": checkout, "tree": checked_tree,
                      "proof_inputs": len(inputs["inputs"]), "public_declarations": len(hosted)}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    verify(parser.parse_args().archive)
