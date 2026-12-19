#!/usr/bin/env python3
"""Run the separate raw-body axiom audit against an existing strict build.

This supplements verify.py without modifying its source, snapshots, or outputs.
The main fresh replay may still be running; its status is recorded, never
promoted to success by this program. The raw audit has its own output/receipt.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time


HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
ROOT = PROJECT.parents[1]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def utc() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def write_json(path: Path, value: object) -> None:
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--proof-source-commit", required=True, help="Exact published proof-source commit to authenticate.")
    parser.add_argument("--receipt", type=Path, default=PROJECT / "build/verified/verification.json")
    parser.add_argument("--output", type=Path, default=PROJECT / "build/raw-axiom-verified")
    args = parser.parse_args()
    proof_commit = args.proof_source_commit
    require(sys.flags.optimize == 0, "Use normal Python execution, without -O or PYTHONOPTIMIZE.")
    receipt_path, out = args.receipt.resolve(), args.output.resolve()
    require(not out.exists() or not any(out.iterdir()), f"Output must be new or empty: {out}")
    out.mkdir(parents=True, exist_ok=True)
    source = HERE / "RawAxiomAudit.lean"
    report: dict = {
        "schema": "four-lab-exact-fidelity-raw-axiom-audit-v1",
        "result": "running",
        "started_utc": utc(),
        "proof_source_commit": proof_commit,
        "main_receipt": str(receipt_path),
        "main_receipt_sha256_before": sha(receipt_path),
        "python_optimize": sys.flags.optimize,
        "trust_boundary": {
            "reads_constant_info_bodies_directly": True,
            "uses_exported_axiom_metadata": False,
            "recompiles_scientific_proof_sources": False,
            "independently_implemented_kernel": False,
            "compiled_dependency_cache_authenticated_from_source": False,
            "main_fresh_replay_success_claimed_by_this_runner": False,
            "note": "An executable dependency inspection of the supplied compiled environment; the program, Lean runtime and imported ConstantInfo representation remain trusted. The separate main receipt controls the fresh replay claim.",
        },
    }
    write_json(out / "verification.json", report)
    try:
        main_receipt = json.loads(receipt_path.read_text())
        report["main_result_before"] = main_receipt["result"]
        require(main_receipt["result"] in {"running", "passed"}, "The main build has failed.")
        inputs = [row for row in main_receipt["inputs"] if "module" in row]
        require(bool(inputs), "Main receipt has no compiled project inputs.")
        stages = {row["name"]: row for row in main_receipt["stages"]}
        lean_path = main_receipt["lean_path"]
        require(bool(lean_path), "Main receipt has no isolated Lean import path.")
        report["lean_path"] = lean_path
        report["dependencies"] = main_receipt["dependencies"]
        guarded: dict[Path, str] = {}
        proof_inputs = []
        compiled_inputs = []
        for row in inputs:
            module = row["module"].removeprefix("Extensions.")
            require(module in stages and stages[module]["exit_code"] == 0,
                    f"No successful strict source compilation for {module}")
            original = ROOT / row["path"]
            snapshot = receipt_path.parent / "source/Extensions" / (module + ".lean")
            require(sha(original) == row["sha256"] == sha(snapshot), f"Source hash mismatch: {module}")
            committed = subprocess.check_output(
                ["git", "show", proof_commit + ":" + row["path"]], cwd=ROOT)
            require(hashlib.sha256(committed).hexdigest() == row["sha256"],
                    f"Source does not match frozen commit: {module}")
            guarded[original] = row["sha256"]
            guarded[snapshot] = row["sha256"]
            proof_inputs.append(row)
            artifact = Path(lean_path[0]) / "Extensions" / (module + ".olean")
            require(artifact.is_file(), f"Missing compiled local input: {artifact}")
            for path in sorted(artifact.parent.glob(artifact.name + "*")):
                require(path.is_file(), f"Unexpected non-file compiled artifact: {path}")
                digest = sha(path)
                guarded[path] = digest
                compiled_inputs.append({"path": str(path), "sha256": digest})
        report["proof_inputs"] = proof_inputs
        report["compiled_inputs"] = compiled_inputs
        report["main_checkout_base"] = main_receipt["checkout_base"]
        main_configuration_inputs = []
        for row in main_receipt["inputs"]:
            if "module" not in row:
                path = ROOT / row["path"]
                require(sha(path) == row["sha256"], f"Changed main verification input: {path}")
                committed = subprocess.check_output(
                    ["git", "show", proof_commit + ":" + row["path"]], cwd=ROOT)
                require(path.read_bytes() == committed,
                        f"Main verification input does not match frozen commit: {row['path']}")
                guarded[path] = row["sha256"]
                main_configuration_inputs.append(row)
        report["main_configuration_inputs"] = main_configuration_inputs
        supplemental_inputs = []
        for path in [source, Path(__file__).resolve(), ROOT / ".github/workflows/four-lab-exact-fidelity.yml"]:
            relative = str(path.relative_to(ROOT))
            contents = path.read_bytes()
            digest = hashlib.sha256(contents).hexdigest()
            committed = subprocess.check_output(
                ["git", "show", proof_commit + ":" + relative], cwd=ROOT)
            require(contents == committed,
                    f"Supplemental verification input does not match frozen commit: {relative}")
            guarded[path] = digest
            supplemental_inputs.append({
                "path": relative, "sha256": digest,
                "git_blob": subprocess.check_output(
                    ["git", "rev-parse", proof_commit + ":" + relative], cwd=ROOT, text=True).strip()})
        report["supplemental_inputs"] = supplemental_inputs
        snapshot_dir = out / "source"
        snapshot_dir.mkdir()
        snapshot = snapshot_dir / source.name
        shutil.copyfile(source, snapshot)
        require(sha(snapshot) == guarded[source], "Raw audit source copy mismatch.")
        guarded[snapshot] = guarded[source]
        report["raw_audit_sha256"] = guarded[source]
        report["runner_sha256"] = guarded[Path(__file__).resolve()]
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(lean_path)
        env["LEAN_NUM_THREADS"] = "1"
        version = subprocess.check_output(["lean", "--version"], cwd=ROOT, env=env, text=True).strip()
        require(version == main_receipt["toolchain"], "Lean toolchain differs from the main build.")
        report["toolchain"] = version
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, env=env, text=True).strip())
        binary = (prefix / "bin/lean").resolve()
        report["lean_executable"] = {"path": str(binary), "sha256": sha(binary)}
        guarded[binary] = sha(binary)
        cmd = ["lean", "-DautoImplicit=false", "-DwarningAsError=true", "-R", str(snapshot_dir),
               "-o", str(out / "RawAxiomAudit.olean"), str(snapshot)]
        report["command"] = cmd
        write_json(out / "verification.json", report)
        start = time.monotonic()
        log_path = out / "RawAxiomAudit.log"
        with log_path.open("w") as log:
            result = subprocess.run(cmd, cwd=ROOT, env=env, stdout=log, stderr=subprocess.STDOUT)
        report["exit_code"] = result.returncode
        report["seconds"] = round(time.monotonic() - start, 3)
        report["log_sha256"] = sha(log_path)
        require(result.returncode == 0, f"Raw audit exited {result.returncode}; see {log_path}")
        lines = log_path.read_text().splitlines()
        roots = [json.loads(line[len("RAW_ROOTS "):]) for line in lines if line.startswith("RAW_ROOTS ")]
        summaries = [json.loads(line[len("RAW_SUMMARY "):]) for line in lines if line.startswith("RAW_SUMMARY ")]
        require(len(summaries) == 1, "Expected one completed raw summary.")
        summary = summaries[0]
        expected_modules = {row["module"] for row in inputs}
        require(len(roots) == len(expected_modules), "Duplicate or missing raw module rows.")
        require({row["module"] for row in roots} == expected_modules == set(summary["modules"]),
                "Raw root modules differ from the frozen source closure.")
        root_names = {name for row in roots for name in row["names"]}
        require(len(root_names) == summary["root_declarations"] > 0, "Raw root count mismatch.")
        require(summary["reachable_declarations"] >= len(root_names), "Raw traversal count is too small.")
        require(set(summary["reachable_axioms"]) <= ALLOWED_AXIOMS, "Raw audit found disallowed axioms.")
        require(lines.count("RAW_AXIOM_AUDIT_PASSED") == 1, "Missing or duplicated raw success marker.")
        for path, digest in guarded.items():
            require(sha(path) == digest, f"Input changed during raw audit: {path}")
        report["summary"] = summary
        report["main_receipt_sha256_after"] = sha(receipt_path)
        report["main_result_after"] = json.loads(receipt_path.read_text())["result"]
        require(report["main_result_after"] in {"running", "passed"}, "Main verification failed during raw audit.")
        report["raw_audit_olean_sha256"] = sha(out / "RawAxiomAudit.olean")
        report["result"] = "passed"
        report["finished_utc"] = utc()
        write_json(out / "verification.json", report)
        (out / "SUCCESS.txt").write_text(
            "Supplemental direct-ConstantInfo axiom audit passed against the hash-bound compiled proof inputs.\n"
            "The main verifier receipt separately determines the strict rebuild and fresh replay result.\n")
        print(json.dumps({"result": report["result"], "summary": summary,
                          "main_result": report["main_result_after"]}, indent=2))
    except BaseException as error:
        report["result"] = "failed_or_interrupted"
        report["error"] = str(error)
        report["finished_utc"] = utc()
        write_json(out / "verification.json", report)
        raise


if __name__ == "__main__":
    main()
