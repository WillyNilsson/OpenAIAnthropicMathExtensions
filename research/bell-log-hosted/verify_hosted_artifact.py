"""Authenticate the completed PR33 artifact against its frozen Bell sources.

Adapted from research/bell-converse-hosted/verify_hosted_artifact.py, preserving
that historical verifier unchanged. Deploy this file at
research/bell-log-hosted/verify_hosted_artifact.py before running it.

Run with the downloaded lean-evidence ZIP after recording terminal API metadata
in workflow-runs.json, research-jobs.json, coordination-jobs.json and
artifacts.json beside this script. The actual synthetic-merge Git object must
already be present locally. This command reads Git objects and hosted outputs;
it does not fetch, run Lean, or infer success from queued or running jobs.
No successful receipt is written unless every authentication check passes.
"""

import argparse
from collections import Counter
from datetime import datetime, timezone
import gzip
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import zipfile


ROOT = Path(__file__).resolve().parents[2]
OUT = Path(__file__).resolve().parent
SOURCE = "be15a623302aa4eb348a74965cbf5e762896d5dc"
HEAD = "9a2156a4db7e33416eca7f56d7f8d3e8cd8b7d4a"
BASE = "2ccf5198eadbabfc7d170d11504700508098895c"
PR = 33
RUN = 49421970106
COORDINATION_RUN = 49421970240
VERIFICATION = "research/bell-log-potential/verification"
DECLARATIONS = 1727
BASELINE_DECLARATIONS = 1676
NEW_DECLARATIONS = 51
ROOT_MODULES = 134
PROOF_INPUTS = 139
MANUSCRIPTS = 16
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
NEW_MODULE_COUNTS = {
    "Extensions.LogPotentialEnvelope": 5,
    "Extensions.LogPotentialIntegral": 7,
    "Extensions.LogPotentialKernel": 22,
    "Extensions.LogPotentialTail": 7,
    "Extensions.LogPotentialWeak": 10,
}
REQUIRED_STEPS = {
    "Clean build, proof audit and manuscripts": {
        "Compile the locked project, audit axioms and replay from an empty environment",
        "Recompute numerical examples and validate tables",
        "Match the theorem index to compiled types",
        "Validate release hashes and assemble manuscript sources",
        "Typeset fresh PDFs and inspect references and layout logs",
    },
    "Offline tests and numerical replay": {
        "Run python3 -m unittest discover -s tests -v",
        "Check manuscript files and bibliography keys without sending anything",
        "Reproduce published tables in isolated standard-library Python",
        "Run python3 tools/diagnostics.py",
    },
    "Paper identities, ownership and publication history": {
        "Test coordination failure cases",
        "Check current research records and immutable history",
        "Check generated portfolio and formalization queue",
    },
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git(*args):
    return subprocess.check_output(["git", "--no-replace-objects", *args], cwd=ROOT)


def source_file(path, commit=SOURCE):
    return git("show", f"{commit}:{path}")


def unique(items, predicate, label):
    matches = [item for item in items if predicate(item)]
    require(len(matches) == 1, f"Missing or ambiguous {label}")
    return matches[0]


def parse_audit(body):
    records, totals = {}, []
    for line in body.decode("utf-8-sig").splitlines():
        if line.startswith("AUDIT "):
            row = json.loads(line[6:])
            require(set(row) == {"name", "module", "statement", "axioms"},
                    "Unexpected compiled audit row schema")
            require(row["name"] not in records, "Duplicate audited declaration")
            require(isinstance(row["axioms"], list)
                    and set(row["axioms"]) <= ALLOWED, "Unapproved audited axiom")
            records[row["name"]] = row
        elif line.startswith("TOTAL "):
            totals.append(int(line[6:]))
        else:
            require(not line.strip(), "Unexpected audit output")
    require(totals == [len(records)], "Audit total mismatch")
    return records


def write_json(name, data):
    (OUT / name).write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def verify(archive_path):
    metadata_names = (
        "workflow-runs.json", "research-jobs.json", "coordination-jobs.json", "artifacts.json"
    )
    metadata_bytes = {name: (OUT / name).read_bytes() for name in metadata_names}
    metadata = {name: json.loads(body) for name, body in metadata_bytes.items()}
    runs = metadata["workflow-runs.json"]
    for run_id, run_name in ((RUN, "Check research"),
                             (COORDINATION_RUN, "Research coordination")):
        run = unique(runs, lambda r: r["id"] == run_id, f"workflow run {run_id}")
        require(run["status"] == "completed" and run["conclusion"] == "success",
                f"Workflow {run_id} has not passed")
        require(run["name"] == run_name and run["event"] == "pull_request",
                "Unexpected workflow or event")
        require(run["head_sha"] == HEAD, "Workflow event refers to a different head")
        if "pull_requests" in run:
            require(any(p["number"] == PR for p in run["pull_requests"]),
                    "Workflow PR metadata does not identify the expected pull request")

    jobs = metadata["research-jobs.json"]["jobs"]
    coordination = metadata["coordination-jobs.json"]["jobs"]
    require(len(jobs) == 2 and len(coordination) == 1, "Unexpected hosted job scope")
    require({j["name"] for j in jobs} == {
        "Clean build, proof audit and manuscripts", "Offline tests and numerical replay"
    } and coordination[0]["name"] == "Paper identities, ownership and publication history",
        "Unexpected hosted job names")
    require(len({j["id"] for j in jobs + coordination}) == 3, "Duplicate hosted job ID")
    require(all(j["run_id"] == RUN for j in jobs)
            and all(j["run_id"] == COORDINATION_RUN for j in coordination),
            "Hosted job belongs to a different workflow run")
    for job in jobs + coordination:
        require(job["status"] == "completed" and job["conclusion"] == "success",
                f"Hosted job has not passed: {job['name']}")
        if "head_sha" in job:
            require(job["head_sha"] == HEAD, "Hosted job refers to a different event head")
        for name in REQUIRED_STEPS[job["name"]]:
            step = unique(job["steps"], lambda s: s["name"] == name, f"job step {name}")
            require(step["status"] == "completed" and step["conclusion"] == "success",
                    f"Required hosted step has not passed: {name}")

    artifacts = metadata["artifacts.json"]["artifacts"]
    artifact = unique(artifacts, lambda a: a["name"] == "lean-evidence", "lean-evidence artifact")
    require(artifact["workflow_run"]["id"] == RUN
            and artifact["workflow_run"]["head_sha"] == HEAD,
            "Hosted artifact belongs to a different workflow run or source")
    data = archive_path.read_bytes()
    require(artifact["digest"] == "sha256:" + sha(data), "Downloaded artifact digest mismatch")
    require(artifact["size_in_bytes"] == len(data), "Downloaded artifact size mismatch")
    with zipfile.ZipFile(archive_path) as archive:
        members = [info for info in archive.infolist() if not info.is_dir()]
        require(len({info.filename for info in members}) == len(members), "Duplicate ZIP member")
        require(all(not PurePosixPath(info.filename).is_absolute()
                    and ".." not in PurePosixPath(info.filename).parts for info in members),
                "Unexpected ZIP member path")
        contents = {info.filename: archive.read(info) for info in members}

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
    git("merge-base", "--is-ancestor", SOURCE, HEAD)

    receipt_bytes = source_file(f"{VERIFICATION}/ROOT_VERIFICATION.json")
    receipt = json.loads(receipt_bytes)
    expected_counts = {
        "public_registered_theorems": DECLARATIONS,
        "baseline_public_theorems": BASELINE_DECLARATIONS,
        "new_public_theorems": NEW_DECLARATIONS,
        "root_modules": ROOT_MODULES,
        "new_modules": len(NEW_MODULE_COUNTS),
        "proof_inputs": PROOF_INPUTS,
        "manuscripts": MANUSCRIPTS,
    }
    require(all(receipt["counts"][key] == value for key, value in expected_counts.items()),
            "Frozen receipt inventory differs from this round")
    require(receipt["new_module_theorems"] == NEW_MODULE_COUNTS,
            "Frozen receipt has different new-module counts")
    require(set(receipt["axioms_allowed"]) == ALLOWED, "Frozen receipt axiom policy differs")
    frozen_bytes = source_file(f"{VERIFICATION}/root_lean_inputs.json")
    require(sha(frozen_bytes) == receipt["proof_inputs_manifest_sha256"],
            "Frozen input manifest does not match its source receipt")
    frozen = json.loads(frozen_bytes)
    inputs = json.loads(named("lean-input.json"))
    require(inputs == frozen, "Hosted proof inputs or Lean version differ from the frozen source")
    require(len(inputs["inputs"]) == PROOF_INPUTS, "Hosted proof-input count mismatch")
    require(inputs["version"] in toolchain, "Toolchain log and actual input-version record disagree")
    for path, digest in inputs["inputs"].items():
        require(sha(source_file(path)) == digest, f"Frozen Git proof input differs: {path}")
        require(sha(source_file(path, checkout)) == digest, f"Checked Git proof input differs: {path}")

    compressed_audit = source_file(f"{VERIFICATION}/root_axiom_audit.log.gz")
    audit_binding = receipt["compressed_logs"]["root_axiom_audit.log.gz"]
    require(sha(compressed_audit) == audit_binding["sha256"], "Compressed local audit hash mismatch")
    decoded_audit = gzip.decompress(compressed_audit)
    require(sha(decoded_audit) == audit_binding["decoded_sha256"]
            and len(decoded_audit) == audit_binding["decoded_bytes"],
            "Decoded local audit differs from the frozen receipt")
    original = parse_audit(decoded_audit)
    hosted = parse_audit(named("audit.log"))
    require(hosted == original and len(hosted) == DECLARATIONS,
            "Hosted theorem types, modules or axiom lists differ from the local audit")
    require(len({row["module"] for row in hosted.values()}) == ROOT_MODULES,
            "Hosted module count mismatch")
    baseline = parse_audit(source_file(
        "research/bell-strong-converse/verification/root_axiom_audit.txt", BASE))
    require(len(baseline) == BASELINE_DECLARATIONS
            and all(hosted.get(name) == row for name, row in baseline.items()),
            "A prior baseline theorem is missing or changed")
    added = set(hosted) - set(baseline)
    require(len(added) == NEW_DECLARATIONS
            and Counter(hosted[name]["module"] for name in added) == NEW_MODULE_COUNTS,
            "Unexpected new declaration inventory")

    kernel = named("kernel.log").decode().strip().splitlines()
    require(kernel and "replaying Extensions with --fresh" in kernel
            and kernel[-1] == "Fresh replay passed",
            "Missing fresh imported-environment replay completion")
    require("Build completed successfully" in named("compile.log").decode(),
            "Missing hosted compilation completion")
    named("default-check.log")  # An empty successful ordinary-checker log is valid.
    evidence = json.loads(named("evidence.json"))
    require(evidence["audit"] == hosted and evidence["lean"] == inputs,
            "Evidence and raw compiled audit disagree")
    pinned_toolchain = source_file("lean-toolchain").decode().strip()
    pinned_packages = json.loads(source_file("lake-manifest.json"))["packages"]
    pinned_revisions = {package["name"]: package["rev"] for package in pinned_packages}
    require(len(pinned_revisions) == len(pinned_packages), "Duplicate dependency pin")
    require(evidence["toolchain"] == receipt["toolchain"] == pinned_toolchain,
            "Lean toolchain pins differ")
    require(evidence["revisions"] == receipt["dependency_revisions"] == pinned_revisions,
            "Dependency revisions differ")
    # evidence.base_commit is an attribution base, not the actual Actions checkout.
    # The actual checkout and its tree/parents were authenticated above instead.

    pdf_paths = [path for path in git("ls-tree", "-r", "--name-only", HEAD, "--", "papers/")
                 .decode().splitlines() if re.fullmatch(r"papers/[^/]+\.pdf", path)]
    require(len(pdf_paths) == MANUSCRIPTS, "Unexpected preserved manuscript-PDF inventory")
    slugs = {PurePosixPath(path).stem for path in pdf_paths}
    require(set(evidence["sources"]) == slugs, "Hosted manuscript-source inventory differs")
    hosted_pdfs = [path for path in contents if path.endswith(".pdf")]
    require(len(hosted_pdfs) == MANUSCRIPTS
            and {PurePosixPath(path).stem for path in hosted_pdfs} == slugs,
            "Hosted manuscript-PDF inventory differs")
    rebuilt = {}
    for line in named("rebuilt-pdf.sha256").decode().splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (build/papers/[^/]+\.pdf)", line)
        require(match is not None, "Malformed rebuilt-PDF checksum record")
        digest, path = match.groups()
        require(path not in rebuilt, "Duplicate rebuilt-PDF checksum record")
        rebuilt[path] = digest
    require(set(rebuilt) == {"build/" + path for path in pdf_paths},
            "Rebuilt-PDF checksum inventory differs")

    manuscript_checks = {}
    for slug in sorted(slugs):
        manuscript = source_file(f"notes/{slug}.tex")
        require(source_file(f"notes/{slug}.tex", checkout) == manuscript,
                f"Checked manuscript differs from the scientific source: {slug}")
        require(evidence["sources"][slug] == sha(manuscript),
                f"Hosted manuscript-source digest differs: {slug}")
        assembled = named(f"{slug}.tex")
        require(assembled == source_file(f"papers/{slug}.tex", HEAD),
                f"Hosted assembled manuscript differs from the preserved version: {slug}")
        pdf = named(f"{slug}.pdf")
        preserved_pdf = source_file(f"papers/{slug}.pdf", HEAD)
        require(pdf == preserved_pdf, f"Hosted rebuilt PDF differs from the preserved version: {slug}")
        require(rebuilt[f"build/papers/{slug}.pdf"] == sha(pdf),
                f"Hosted rebuilt-PDF checksum differs: {slug}")
        manuscript_checks[slug] = {
            "source_sha256": sha(manuscript), "assembled_tex_sha256": sha(assembled),
            "preserved_pdf_sha256": sha(preserved_pdf), "hosted_pdf_sha256": sha(pdf),
            "pdf_bytes": len(pdf), "pdf_byte_identical": True,
            "assembled_tex_byte_identical": True,
        }
    bell = manuscript_checks["bell-formation"]
    require(bell["source_sha256"] == receipt["manuscript_source_sha256"]["bell-formation"],
            "Hosted Bell manuscript source differs from the receipt")
    require(bell["assembled_tex_sha256"] == receipt["assembled_source_sha256"]["bell-formation"],
            "Hosted assembled Bell manuscript differs from the receipt")
    require(bell["hosted_pdf_sha256"] == receipt["pdf_sha256"]["bell-formation"],
            "Hosted rebuilt Bell PDF differs from the receipt")
    numbers = named("numbers.json")
    require(numbers == source_file("research/expected.json"), "Hosted numerical evidence differs")
    require(evidence["diagnostics_sha256"] == sha(numbers), "Evidence and raw numerical output disagree")

    # Write archival products only after all metadata, Git, and artifact checks pass.
    (OUT / "lean-evidence.zip").write_bytes(data)
    write_json("artifact-members.json", {p: {"bytes": len(b), "sha256": sha(b)}
                                         for p, b in sorted(contents.items())})
    (OUT / "hosted-audit.json.gz").write_bytes(gzip.compress(
        json.dumps(hosted, sort_keys=True, ensure_ascii=False).encode(), mtime=0))
    (OUT / "hosted-audit.log.gz").write_bytes(gzip.compress(named("audit.log"), mtime=0))
    (OUT / "hosted-evidence.json.gz").write_bytes(gzip.compress(named("evidence.json"), mtime=0))
    for src, dst in [("toolchain.txt", "toolchain.txt"), ("lean-input.json", "lean-input.json"),
                     ("kernel.log", "kernel.txt"), ("compile.log", "compile.txt"),
                     ("default-check.log", "ordinary-replay.txt"),
                     ("rebuilt-pdf.sha256", "rebuilt-pdf.sha256"), ("numbers.json", "numbers.json")]:
        (OUT / dst).write_bytes(named(src))

    result = {
        "schema": 1,
        "observed_utc": datetime.now(timezone.utc).isoformat(timespec="seconds").replace("+00:00", "Z"),
        "status": "passed",
        "pull_request": PR,
        "scientific_source_commit": SOURCE,
        "publication_head": HEAD,
        "event_head_sha": HEAD,
        "actual_checked_checkout": checkout,
        "checked_tree": checked_tree,
        "publication_tree": head_tree,
        "checked_merge_parents": [BASE, HEAD],
        "workflow_runs": [RUN, COORDINATION_RUN],
        "jobs": [{k: j[k] for k in ("id", "name", "status", "conclusion")}
                 for j in jobs + coordination],
        "terminal_metadata_sha256": {name: sha(body) for name, body in metadata_bytes.items()},
        "lean_artifact": {"id": artifact["id"], "sha256": sha(data), "size_in_bytes": len(data)},
        "preserved_artifact": "lean-evidence.zip",
        "source_receipt_sha256": sha(receipt_bytes),
        "source_input_manifest_sha256": sha(frozen_bytes),
        "local_compressed_audit_sha256": sha(compressed_audit),
        "local_raw_audit_sha256": sha(decoded_audit),
        "hosted_raw_audit_sha256": sha(named("audit.log")),
        "proof_inputs": len(inputs["inputs"]),
        "public_declarations": len(hosted),
        "root_modules": ROOT_MODULES,
        "baseline_declarations": len(baseline),
        "new_declarations": len(added),
        "new_module_theorems": dict(Counter(hosted[name]["module"] for name in added)),
        "all_1727_types_modules_and_axiom_lists_match_original": True,
        "all_1676_baseline_rows_preserved": True,
        "allowed_axioms": sorted(ALLOWED),
        "proof_input_version": inputs["version"],
        "dependency_revisions": evidence["revisions"],
        "bell_manuscript_source_sha256": bell["source_sha256"],
        "bell_assembled_tex_sha256": bell["assembled_tex_sha256"],
        "preserved_published_bell_pdf_sha256": bell["preserved_pdf_sha256"],
        "hosted_rebuilt_bell_pdf_sha256": bell["hosted_pdf_sha256"],
        "hosted_rebuilt_bell_pdf_byte_identical": True,
        "all_16_hosted_pdfs_and_assembled_sources_byte_identical": True,
        "manuscripts": manuscript_checks,
        "numerical_output_sha256": sha(numbers),
        "qualification": "Completed hosted clean strict compilation, ordinary replay, compiled type/transitive-axiom audit, fresh imported-environment replay, numerical and manuscript gates. Actual synthetic-merge checkout authenticated from artifact logs and Git objects. All 16 hosted manuscript PDFs and assembled TeX files match the preserved publication head. Same Lean kernel implementation; pinned dependency cache reused. This is not human peer review, full analytic cost evaluation or external scientific-edition approval.",
    }
    write_json("HOSTED_VERIFICATION.json", result)
    print(json.dumps({"status": "passed", "checkout": checkout, "tree": checked_tree,
                      "proof_inputs": len(inputs["inputs"]), "public_declarations": len(hosted),
                      "byte_identical_manuscript_pdfs": len(manuscript_checks)}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    verify(parser.parse_args().archive)
