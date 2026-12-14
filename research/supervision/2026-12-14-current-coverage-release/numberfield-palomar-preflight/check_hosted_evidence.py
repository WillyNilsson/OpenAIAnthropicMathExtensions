"""Authenticate the passing hosted port without changing the submitted source."""
from __future__ import annotations

import datetime
import hashlib
import json
import pathlib
import re
import runpy
import subprocess

ROOT = pathlib.Path(__file__).resolve().parent
SOURCE = ROOT / "source"
COMMIT = "fc599c42de45557e85a7e7ad2586474305258a93"
LOCAL = "f5d87b25603e275920e42569e228640a40f6f4d1"
TREE = "9313a260ebe72ba9c5a551d226411c168cd1b04b"
PIPELINE = "e54accd4d2753bddebc7a485cad6f6ca73ec6df5"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def git(*args: str) -> str:
    return subprocess.check_output(["git", *args], cwd=SOURCE, text=True).strip()


def original(path: str) -> bytes:
    return subprocess.check_output(["git", "show", COMMIT + ":" + path], cwd=SOURCE)


def load(path: str):
    return json.loads((ROOT / path).read_text())


assert git("rev-parse", COMMIT + "^{tree}") == TREE
assert git("rev-parse", LOCAL + "^{tree}") == TREE
assert git("rev-parse", COMMIT + "^") == "ad39df948305206ca9cd7bf2187e1293854faf50"
assert git("status", "--porcelain") == ""

artifacts = load("hosted-artifact-metadata.json")["artifacts"]
artifact_results = []
for aid, path in [
    (16797894143, "hosted-mechanical-report-16797894143.zip"),
    (16798583732, "hosted-port-evidence-16798583732.zip"),
]:
    record = next(x for x in artifacts if x["id"] == aid)
    digest = sha((ROOT / path).read_bytes())
    assert record["digest"] == "sha256:" + digest
    assert record["workflow_run"]["head_sha"] == COMMIT
    assert record["workflow_run"]["id"] == 49366551165
    artifact_results.append({"id": aid, "path": path, "sha256": digest})

report = load("hosted-mechanical/mechanical-report.json")
assert report["source"]["commit"] == COMMIT
assert report["source"]["repository"] == "WillyNilsson/isometric-unit-lattices-lean"
assert report["status"] == "pass"
assert report["phase"] == "verification" and report["stage"] == "complete"
assert report["pipeline_commit"] == PIPELINE
assert report["execution_profile"] == "palomar-standard-v1"
assert not report["errors"] and not report["warnings"]
assert report["lean_toolchain"] == "leanprover/lean4:v4.35.0"
assert report["toolchain_commit"] == "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
assert report["mathlib_toolchain"] == [{"revision": "56a005855ea17e0b0958f73ec801ae140b0a1679", "toolchain": report["lean_toolchain"]}]
assert report["license"]["declared_identifier"] == report["license"]["detected_identifier"] == "CC-BY-4.0"
assert report["provenance"]["result_origin"] == "source-based"
assert report["source_requirements"]["files_checked"] == 26
assert report["challenge"]["untrusted_sources"] == []
assert report["challenge"]["trust_level"] == "high"
assert all(x.startswith("Mathlib.") for x in report["challenge"]["direct_imports"])
bindings = []
for key in ["challenge", "solution", "comparator", "formalization", "license", "lake_manifest", "lakefile"]:
    value = report[key]
    digest = sha(original(value["path"]))
    assert digest == value["sha256"], key
    bindings.append({"kind": key, "path": value["path"], "sha256": digest,
                     "git_blob": git("rev-parse", COMMIT + ":" + value["path"])})
assert sha(report["protected_config"].encode()) == report["protected_config_sha256"]
config = json.loads(report["protected_config"])
assert config["solution_module"] == "IsometricUnitsSolution"
assert config["theorem_names"] == ["IsometricUnits.degree_twelve_counterexample"]
assert set(config["permitted_axioms"]) == ALLOWED
assert config["definition_names"] == []
assert "Lean default kernel accepts the solution" in report["comparator_log_tail"]
assert "Your solution is okay!" in report["comparator_log_tail"]
attempts = {a["name"]: a for a in report["kernel_attempts"]}
assert set(attempts) == {"con-ron", "nanoda"}
for attempt in attempts.values():
    assert attempt["status"] == "accepted" and attempt["exit_code"] == 0
assert "accepted 63181 declarations" in attempts["con-ron"]["detail"]

manifest = json.loads(original("lake-manifest.json"))
actual_deps = {p["name"]: p["rev"] for p in manifest["packages"]}
reported_deps = {p["name"]: p["revision"] for p in report["project_dependencies"]}
assert actual_deps == reported_deps
fns = runpy.run_path(str(SOURCE / "tools/verify_palomar_port.py"))
preservation = fns["structure"]()
assert len(preservation["historical_files_preserved_modulo_visibility"]) == 24
hosted_structure = load("hosted-port/structure.json")
assert hosted_structure == preservation

axioms = load("hosted-port/axioms.json")
raw_axioms = (ROOT / "hosted-port/axioms.log").read_bytes()
assert sha(raw_axioms) == axioms["log_sha256"]
expected = set(original("theorems.list").decode().splitlines()) | {"IsometricUnits.degree_twelve_counterexample"}
assert len(expected) == axioms["theorem_count"] == 217
assert set(axioms["axioms"]) == expected
for names in axioms["axioms"].values():
    assert set(names) <= ALLOWED
parsed = {}
for match in re.finditer(r"'([^\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", raw_axioms.decode()):
    assert match[1] not in parsed
    parsed[match[1]] = sorted(x.strip() for x in (match[2] or "").split(",") if x.strip())
assert parsed == axioms["axioms"]

jobs = load("final-push-jobs.json")["jobs"]
assert all(j["status"] == "completed" and j["conclusion"] == "success" for j in jobs)
job = next(j for j in jobs if j["id"] == 151927692676)
fresh_step = next(s for s in job["steps"] if s["name"] == "Replay the whole substantive proof closure with Lean's fresh kernel")
assert fresh_step["conclusion"] == "success"
assert "Build completed successfully (3250 jobs)." in (ROOT / "hosted-port/build.log").read_text()
assert (ROOT / "hosted-port/fresh-kernel.log").read_text().strip() == "replaying ExplicitTarget with --fresh"

source_log = (ROOT / "hosted-source-job.log").read_text()
start = re.search(r"(?m)^(\S+) .*lake env leanchecker --fresh -v ExplicitTarget", source_log)[1]
end = re.search(r"(?m)^(\S+) replaying ExplicitTarget with --fresh", source_log)[1]
parse_time = lambda x: datetime.datetime.fromisoformat(x.replace("Z", "+00:00"))
fresh_seconds = (parse_time(end) - parse_time(start)).total_seconds()

result = {
    "schema": "numberfield-palomar-hosted-evidence-review-v1",
    "result": "passed",
    "checked_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "source_commit": COMMIT,
    "local_equivalent_commit": LOCAL,
    "tree": TREE,
    "pipeline_commit": PIPELINE,
    "mechanical_report_sha256": sha((ROOT / "hosted-mechanical/mechanical-report.json").read_bytes()),
    "artifacts": artifact_results,
    "source_bindings": bindings,
    "dependency_revisions": actual_deps,
    "source_preservation": {"authored_lean_files": 26, "historical_files_unchanged_except_visibility": 24,
                            "central_statement_sha256": preservation["central_statement_sha256"]},
    "comparison": {"declaration": config["theorem_names"][0], "lean_kernel": "accepted",
                   "independent_kernels": attempts, "errors": [], "warnings": []},
    "broader_source_check": {"build_jobs": 3250, "named_axiom_reports": 217,
                             "axiom_log_sha256": axioms["log_sha256"],
                             "fresh_module": "ExplicitTarget", "fresh_step": "success",
                             "fresh_logged_interval_seconds": round(fresh_seconds, 3),
                             "timing_note": "Derived from the runner's logged command/output timestamps, not a standalone process timer."},
    "resource_phases": [r for r in report["resource_usage"] if r["phase"] in {"challenge-export", "solution-build", "solution-export", "comparator", "second-kernel", "nanoda"}],
    "verification_profile": report["verification_profile"],
    "evidence_limit": "Official reusable full mechanical preflight plus source checks; not Palomar intake, editorial review, registration, or independent human review.",
}
(ROOT / "hosted-evidence-review.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({k: v for k, v in result.items() if k in {"result", "source_commit", "tree", "mechanical_report_sha256", "source_preservation", "broader_source_check"}}, indent=2))
