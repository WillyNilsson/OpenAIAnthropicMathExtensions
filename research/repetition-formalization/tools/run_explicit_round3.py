#!/usr/bin/env python3
"""Display selected imported statements only after the primary verification passes.

Proof sources and all local imported object files are bound before and after.
The display tool and its selection are separately hashed: they need not have
existed in the earlier proof freeze. This never changes the primary receipt,
claims register, proof sources or replay result.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

import run_raw_audit as binding


HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
ROOT = PROJECT.parents[1]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_COMMANDS = {
    "compile": ["lake", "build", "Extensions.RepetitionAudit"],
    "axioms": ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
               "Extensions/RepetitionAudit.lean"],
    "fresh-kernel": ["lake", "env", "leanchecker", "--fresh", "-v", "Extensions.RepetitionAudit"],
}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verification", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--proof-source-commit", required=True)
    parser.add_argument("--source-kind", choices=["local-freeze", "published"], required=True)
    parser.add_argument("--selection", type=Path, default=PROJECT / "round3/EXPLICIT_SELECTION.json")
    args = parser.parse_args()
    require, sha = binding.require, binding.sha
    require(sys.flags.optimize == 0, "Python assertions/optimization must remain in ordinary mode.")
    require(Path(binding.__file__).resolve() == HERE / "run_raw_audit.py", "Unexpected binding helper module.")
    commit = args.proof_source_commit
    require(re.fullmatch(r"[0-9a-f]{40}", commit) is not None, "Require a full source commit SHA.")
    require(binding.capture(["git", "rev-parse", commit + "^{commit}"], ROOT) == commit,
            "The declared proof-source commit is not locally available.")
    verification, out = args.verification.resolve(), args.output.resolve()
    require(not out.exists() or not any(out.iterdir()), "Output must be new or empty.")
    out.mkdir(parents=True, exist_ok=True)
    report = {
        "schema": "repetition-round3-explicit-display-v1", "result": "running",
        "started_utc": binding.utc(), "proof_source_commit": commit,
        "proof_source_kind": args.source_kind,
        "source_binding_note": "The locally available commit binds exact proof/configuration and verifier bytes. A local-freeze label asserts no public ancestry. Publication requires a separate exact-content record or hosted checkout metadata.",
        "trust_boundary": {
            "supplementary_statement_and_definition_display": True,
            "new_mathematical_proof": False, "fresh_kernel_replay": False,
            "requires_separate_primary_verification_passed": True,
            "primary_receipt_modified": False,
            "tool_claimed_present_in_earlier_proof_commit": False,
            "compiled_external_dependencies_authenticated_from_source": False,
            "independently_implemented_verifier": False,
        },
    }
    binding.write_json(out / "verification.json", report)
    try:
        receipt_path = verification / "verification.json"
        receipt = json.loads(receipt_path.read_text())
        require(receipt["schema"] == "repetition-tensor-verification-v2" and receipt["result"] == "passed",
                "The clean combined primary verification must already have passed.")
        guarded: dict[Path, str] = {receipt_path: sha(receipt_path)}
        report["primary_receipt"] = str(receipt_path)
        report["primary_receipt_sha256"] = guarded[receipt_path]
        report["primary_checkout_head"] = receipt["checkout_head"]
        stages = {stage["name"]: stage for stage in receipt["stages"]}
        require(len(stages) == len(receipt["stages"]) == 3 and set(stages) == set(EXPECTED_COMMANDS),
                "Primary stages must be exactly compile, axioms and fresh-kernel.")
        for name, command in EXPECTED_COMMANDS.items():
            stage = stages[name]
            require(stage["command"] == command and stage["exit_code"] == 0,
                    f"Primary stage did not pass its exact command: {name}")
            log = verification / binding.relative_path(stage["log"])
            require(log.name == name + ".txt" and sha(log) == stage["log_sha256"],
                    f"Primary stage log changed: {name}")
            guarded[log] = sha(log)
        require("replaying Extensions.RepetitionAudit with --fresh" in
                (verification / "fresh-kernel.txt").read_text(), "Fresh replay marker missing.")

        snapshot = verification / "source"
        inputs = receipt["inputs"]
        originals = [row["path"] for row in inputs]
        snapshots = [row["snapshot_path"] for row in inputs]
        require(len(originals) == len(set(originals)) > 0, "Invalid original-source inventory.")
        require(len(snapshots) == len(set(snapshots)), "Duplicate compiled module destination.")
        require(set(originals) == binding.checkout_inventory(), "Current proof-source inventory changed.")
        require(set(snapshots) == binding.snapshot_inventory(snapshot), "Combined-source inventory changed.")
        expected_modules = set()
        for row in inputs:
            relative = binding.relative_path(row["path"])
            compiled_relative = binding.relative_path(row["snapshot_path"])
            scoped_relative = (PROJECT / "Extensions").relative_to(ROOT)
            canonical = (Path("Extensions") / relative.relative_to(scoped_relative)
                         if relative.is_relative_to(scoped_relative) else relative)
            require(compiled_relative == canonical, f"Incorrect combined module mapping: {relative}")
            original, copied = ROOT / relative, snapshot / compiled_relative
            require(sha(original) == row["sha256"] == sha(copied), f"Changed source input: {relative}")
            require(hashlib.sha256(binding.committed_bytes(commit, relative)).hexdigest() == row["sha256"],
                    f"Source differs from the declared freeze: {relative}")
            require(binding.capture(["git", "hash-object", str(original)], ROOT) == row["git_blob"],
                    f"Git blob mismatch: {relative}")
            guarded[original] = guarded[copied] = row["sha256"]
            if compiled_relative.suffix == ".lean":
                expected_modules.add(compiled_relative.with_suffix("").as_posix().replace("/", "."))

        compiled_root = snapshot / ".lake/build/lib/lean"

        def artifact_inventory() -> dict[str, str]:
            modules = {path.relative_to(compiled_root).with_suffix("").as_posix().replace("/", ".")
                       for path in compiled_root.rglob("*.olean")}
            require(modules == expected_modules, "Local compiled module set differs from the complete source set.")
            return {path.relative_to(snapshot).as_posix(): sha(path)
                    for path in sorted(compiled_root.rglob("*.olean*")) if path.is_file()}

        artifacts = artifact_inventory()
        require(artifacts, "No compiled imported artifacts found.")
        report["proof_inputs"] = inputs
        report["compiled_inputs"] = [{"path": path, "sha256": digest} for path, digest in artifacts.items()]
        report["expected_modules"] = sorted(expected_modules)
        primary_modules = [line[7:] for line in (verification / "axioms.txt").read_text().splitlines()
                           if line.startswith("MODULE ")]
        require(len(primary_modules) == len(set(primary_modules)) and
                set(primary_modules) == expected_modules - {"Extensions.RepetitionAudit"},
                "Primary audit did not cover the complete expected import set.")

        dependencies = (snapshot / ".lake/packages").resolve()
        manifest = json.loads((snapshot / "lake-manifest.json").read_text())
        dependency_rows = {row["name"]: row for row in receipt["dependencies"]}
        require(len(dependency_rows) == len(receipt["dependencies"]) == len(manifest["packages"]) and
                set(dependency_rows) == {row["name"] for row in manifest["packages"]}, "Dependency inventory mismatch.")

        def check_dependencies() -> list[dict]:
            require((snapshot / ".lake/packages").resolve() == dependencies, "Dependency directory changed.")
            checked = []
            for package in manifest["packages"]:
                name, revision = package["name"], package["rev"]
                recorded = dependency_rows[name]
                require(recorded["expected"] == recorded["actual"] == revision and
                        recorded["tracked_sources_clean"] is True, f"Incomplete primary dependency pin: {name}")
                path = dependencies / binding.relative_path(name)
                require(binding.capture(["git", "rev-parse", "HEAD"], path) == revision and
                        not binding.capture(["git", "status", "--porcelain", "--untracked-files=no"], path),
                        f"Dependency source pin changed: {name}")
                checked.append({"name": name, "revision": revision, "tracked_sources_clean": True})
            return checked

        report["dependencies_before"] = check_dependencies()
        for path in [PROJECT / "verify.py", HERE / "run_raw_audit.py"]:
            digest = sha(path)
            require(hashlib.sha256(binding.committed_bytes(commit, path.relative_to(ROOT))).hexdigest() == digest,
                    f"Frozen verification helper changed: {path}")
            guarded[path] = digest
        require(guarded[PROJECT / "verify.py"] == receipt["verifier_sha256"], "Primary verifier hash mismatch.")
        register = verification / "theorems.json"
        require(sha(register) == receipt["theorems_sha256"], "Compiled theorem register changed.")
        guarded[register] = sha(register)
        primary_rows = json.loads(register.read_text())
        primary_by_name = {row["name"]: row for row in primary_rows}
        require(len(primary_by_name) == len(primary_rows), "Duplicate primary theorem names.")

        tool, runner = HERE / "ExplicitStatementsRound3.lean", Path(__file__).resolve()
        selection_path = args.selection.resolve()
        selection = json.loads(selection_path.read_text())
        names, definitions = selection["flagship_declarations"], selection["definition_declarations"]
        require(names and len(names) == len(set(names)) and definitions and len(definitions) == len(set(definitions)),
                "Invalid selected theorem or definition names.")
        for path in [tool, runner, selection_path]:
            guarded[path] = sha(path)
        report["display_tool_sha256"] = guarded[tool]
        report["display_runner_sha256"] = guarded[runner]
        report["selection_sha256"] = guarded[selection_path]
        audit_source = out / "source"
        audit_source.mkdir()
        copied_tool, copied_selection = audit_source / tool.name, audit_source / "selection.json"
        for original, copied in [(tool, copied_tool), (selection_path, copied_selection)]:
            shutil.copyfile(original, copied)
            require(sha(copied) == guarded[original], "Supplemental source copy changed.")
            guarded[copied] = guarded[original]
        env = os.environ.copy()
        env.pop("LEAN_PATH", None)
        env["LEAN_NUM_THREADS"] = "1"
        version = binding.capture(["lake", "env", "lean", "--version"], snapshot, env)
        require(version == receipt["toolchain"], "Display Lean version differs from primary build.")
        report["toolchain"] = version
        prefix = Path(binding.capture(["lake", "env", "lean", "--print-prefix"], snapshot, env))
        binary = (prefix / "bin/lean").resolve()
        guarded[binary] = sha(binary)
        report["lean_executable"] = {"path": str(binary), "sha256": guarded[binary]}
        command = ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                   "-R", str(audit_source), "-o", str(out / "ExplicitStatementsRound3.olean"), str(copied_tool)]
        report["command"], report["command_cwd"] = command, str(snapshot)
        binding.write_json(out / "verification.json", report)
        started = time.monotonic()
        log = out / "explicit-statements.txt"
        with log.open("w") as stream:
            result = subprocess.run(command, cwd=snapshot, env=env, stdout=stream, stderr=subprocess.STDOUT)
        report["exit_code"], report["seconds"] = result.returncode, round(time.monotonic() - started, 3)
        report["log_sha256"] = sha(log)
        require(result.returncode == 0, f"Display tool exited {result.returncode}; see {log}")
        lines = log.read_text().splitlines()
        rows = [json.loads(line[len("EXPLICIT "):]) for line in lines if line.startswith("EXPLICIT ")]
        definition_rows = [json.loads(line[len("DEFINITION_EXPLICIT "):]) for line in lines
                           if line.startswith("DEFINITION_EXPLICIT ")]
        require([row["name"] for row in rows] == names and
                [row["name"] for row in definition_rows] == definitions, "Displayed names differ from selection.")
        require(lines.count(f"TOTAL {len(names)}") == 1 and
                lines.count(f"DEFINITION_TOTAL {len(definitions)}") == 1, "Missing or duplicate display totals.")
        for row in rows:
            require(row["name"] in primary_by_name, f"Theorem absent from primary register: {row['name']}")
            require({key: row[key] for key in ["module", "name", "statement", "axioms"]} == primary_by_name[row["name"]],
                    f"Displayed theorem differs from primary register: {row['name']}")
        for row in rows + definition_rows:
            require(row["module"] in expected_modules and set(row["axioms"]) <= ALLOWED_AXIOMS,
                    f"Unexpected source module or axiom: {row['name']}")
            fields = ["explicit_statement", "type_expr_repr"]
            if "explicit_value" in row:
                fields += ["explicit_value", "value_expr_repr"]
            require(all("..." not in row[field] and "…" not in row[field] for field in fields),
                    f"Truncated explicit display: {row['name']}")
        require(artifact_inventory() == artifacts, "Imported local artifacts changed during display.")
        require(set(originals) == binding.checkout_inventory() and
                set(snapshots) == binding.snapshot_inventory(snapshot), "Source inventory changed during display.")
        for path, digest in guarded.items():
            require(sha(path) == digest, f"Guarded source, register or receipt changed: {path}")
        report["dependencies_after"] = check_dependencies()
        binding.write_json(out / "explicit-statements.json", rows)
        binding.write_json(out / "explicit-definitions.json", definition_rows)
        report["theorem_count"], report["definition_count"] = len(rows), len(definition_rows)
        report["explicit_statements_sha256"] = sha(out / "explicit-statements.json")
        report["explicit_definitions_sha256"] = sha(out / "explicit-definitions.json")
        report["display_olean_sha256"] = sha(out / "ExplicitStatementsRound3.olean")
        report["result"], report["finished_utc"] = "passed", binding.utc()
        binding.write_json(out / "verification.json", report)
        (out / "SUCCESS.txt").write_text(
            "Supplementary explicit theorem/definition display passed against the exact verified source and compiled inputs.\n"
            "This is a statement display, not another proof or fresh kernel replay.\n")
        print(json.dumps({"result": "passed", "theorem_count": len(rows), "definition_count": len(definition_rows)}, indent=2))
    except BaseException as error:
        report["result"], report["error"], report["finished_utc"] = "failed_or_interrupted", str(error), binding.utc()
        binding.write_json(out / "verification.json", report)
        raise


if __name__ == "__main__":
    main()
