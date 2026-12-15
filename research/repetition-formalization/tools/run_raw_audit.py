#!/usr/bin/env python3
"""Supplement an existing combined build with direct declaration-body inspection.

The main verifier owns strict source compilation and fresh kernel replay.
This runner neither modifies nor promotes its receipt. It binds both source
copies and every canonical scientific .olean* artifact. The primary auditor is
separately executed and hash-bound as source, not an imported scientific module,
before and after an independent executable traversal of ConstantInfo bodies.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time


HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
ROOT = PROJECT.parents[1]
SCOPED_SOURCE = PROJECT / "Extensions"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AUDIT_SOURCE = "tools/RepetitionAudit.lean"
REQUIRED_STAGES = {
    "compile": ["lake", "build", "Extensions"],
    "axioms": ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
               AUDIT_SOURCE],
    "fresh-kernel": ["lake", "env", "leanchecker", "--fresh", "-v", "Extensions"],
}
UPSTREAM = {
    "repository": "WillyNilsson/OpenAIAnthropicMathExtensions",
    "commit": "08f9402f9e7ddcdc691978c0353fa164b61276c7",
    "path": "research/four-lab-converse/verification-extra/RawAxiomAudit.lean",
    "git_blob": "7a6dca1fc405e968325fb80340b4afdfcf6fad98",
    "adaptation": "Only the canonical project import, external auditor namespace and one explanatory comment change; the declaration-body traversal is unchanged.",
}


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def utc() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def write_json(path: Path, value: object) -> None:
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")


def capture(command: list[str], cwd: Path, env: dict | None = None) -> str:
    return subprocess.check_output(command, cwd=cwd, env=env, text=True).strip()


def relative_path(value: str) -> Path:
    require(isinstance(value, str) and bool(value), "Missing relative input path")
    path = Path(value)
    require(not path.is_absolute() and ".." not in path.parts and path.as_posix() == value,
            f"Noncanonical relative input path: {value}")
    return path


def checkout_inventory() -> set[str]:
    require(not list(SCOPED_SOURCE.rglob("*.lean")), "Scoped sources duplicate canonical modules.")
    result = {"Extensions.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json", AUDIT_SOURCE}
    result.update(path.relative_to(ROOT).as_posix() for path in (ROOT / "Extensions").rglob("*.lean"))
    return result


def snapshot_inventory(snapshot: Path) -> set[str]:
    result = {"Extensions.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json", AUDIT_SOURCE}
    result.update(path.relative_to(snapshot).as_posix() for path in (snapshot / "Extensions").rglob("*.lean"))
    return result


def committed_bytes(commit: str, path: Path) -> bytes:
    return subprocess.check_output(["git", "show", commit + ":" + path.as_posix()], cwd=ROOT)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--proof-source-commit", required=True,
                        help="Full Git commit whose input bytes are checked; it must exist locally.")
    parser.add_argument("--source-kind", choices=["local-freeze", "published"], required=True,
                        help="Explicitly label a local freeze or a published source revision; publication is bound separately.")
    args = parser.parse_args()
    require(sys.flags.optimize == 0, "Use ordinary Python; -O and PYTHONOPTIMIZE are not permitted.")
    commit = args.proof_source_commit
    require(re.fullmatch(r"[0-9a-f]{40}", commit) is not None, "Require a full hexadecimal source commit SHA.")
    require(capture(["git", "rev-parse", commit + "^{commit}"], ROOT) == commit,
            "The explicit proof-source commit is unavailable or does not identify a commit.")
    receipt_path, out = args.receipt.resolve(), args.output.resolve()
    require(not out.exists() or not any(out.iterdir()), f"Output must be new or empty: {out}")
    out.mkdir(parents=True, exist_ok=True)
    auditor = HERE / "RawAxiomAudit.lean"
    runner = Path(__file__).resolve()
    report = {
        "schema": "repetition-canonical-raw-body-audit-v2", "result": "running", "started_utc": utc(),
        "proof_source_commit": commit,
        "proof_source_kind": args.source_kind,
        "source_binding_note": (
            "This is a committed local freeze, not a claim of public Git ancestry. "
            "A separate exact-content binding must identify the public source."
            if args.source_kind == "local-freeze" else
            "The caller identifies this as a published source commit. This runner checks the local "
            "commit's exact content; hosted checkout metadata or a separate binding establishes publication."
        ),
        "main_receipt": str(receipt_path), "main_receipt_sha256_before": sha(receipt_path),
        "python_optimize": sys.flags.optimize, "auditor_provenance": UPSTREAM,
        "trust_boundary": {
            "reads_constant_info_types_and_bodies_directly": True,
            "uses_exported_axiom_metadata": False,
            "includes_all_scientific_private_and_generated_roots": True,
            "primary_auditor_source_hash_bound_and_executed_separately": True,
            "primary_auditor_imported_as_a_scientific_module": False,
            "recompiles_scientific_proof_sources": False,
            "independently_implemented_kernel": False,
            "compiled_external_dependencies_authenticated_from_source": False,
            "source_commit_publication_checked_by_this_runner": False,
            "main_fresh_replay_success_claimed_by_this_runner": False,
            "note": "This executable inspects the supplied compiled environment. Lean's runtime, the stored ConstantInfo representation and this program remain trusted. The separate main receipt alone determines strict rebuild and fresh replay outcomes. Unsafe/partial declarations are traversed and their actual counts reported, never filtered out.",
        },
    }
    write_json(out / "verification.json", report)
    try:
        main_receipt = json.loads(receipt_path.read_text())
        require(main_receipt["schema"] == "repetition-canonical-verification-v3", "Unsupported main receipt schema.")
        require(main_receipt["result"] == "passed", "The main verification must have passed.")
        require(main_receipt.get("local_module_coverage_complete") is True and
                main_receipt.get("audit_module_compiled_separately") == AUDIT_SOURCE,
                "Missing canonical scientific-module coverage or separate primary-auditor binding.")
        report["main_result_before"] = main_receipt["result"]
        report["main_checkout_head"] = main_receipt["checkout_head"]
        report["dependencies"] = main_receipt["dependencies"]
        snapshot = receipt_path.parent / "source"
        require(snapshot.is_dir(), "Missing combined compiled-source snapshot.")
        dependencies = (snapshot / ".lake/packages").resolve()
        manifest = json.loads((snapshot / "lake-manifest.json").read_text())
        recorded_dependencies = {row["name"]: row for row in main_receipt["dependencies"]}
        require(len(recorded_dependencies) == len(main_receipt["dependencies"]) == len(manifest["packages"])
                and set(recorded_dependencies) == {row["name"] for row in manifest["packages"]},
                "Dependency receipt does not match the locked manifest.")

        def check_dependency_pins() -> list[dict]:
            require((snapshot / ".lake/packages").resolve() == dependencies,
                    "The compiled environment's dependency directory changed.")
            checked = []
            for package in manifest["packages"]:
                name, revision = package["name"], package["rev"]
                recorded = recorded_dependencies[name]
                require(recorded["expected"] == recorded["actual"] == revision and
                        recorded["tracked_sources_clean"] is True,
                        f"Main dependency binding is incomplete: {name}")
                path = dependencies / relative_path(name)
                require(capture(["git", "rev-parse", "HEAD"], path) == revision and
                        not capture(["git", "status", "--porcelain", "--untracked-files=no"], path),
                        f"Dependency source pin changed: {name}")
                checked.append({"name": name, "revision": revision, "tracked_sources_clean": True})
            return checked

        report["dependency_pins_rechecked_before"] = check_dependency_pins()
        stages = {stage["name"]: stage for stage in main_receipt["stages"]}
        require(len(stages) == len(main_receipt["stages"]) == len(REQUIRED_STAGES) and
                set(stages) == set(REQUIRED_STAGES), "Incorrect or duplicate main-stage inventory.")
        guarded: dict[Path, str] = {}
        for name, command in REQUIRED_STAGES.items():
            require(name in stages and stages[name]["command"] == command and stages[name]["exit_code"] == 0,
                    f"The strict combined {name} stage has not completed successfully.")
            log = receipt_path.parent / relative_path(stages[name]["log"])
            require(log.name == name + ".txt" and sha(log) == stages[name]["log_sha256"],
                    f"Main {name} log is missing or changed.")
            guarded[log] = sha(log)
        require("replaying Extensions with --fresh" in
                (receipt_path.parent / "fresh-kernel.txt").read_text(), "Missing fresh replay marker.")

        inputs = main_receipt["inputs"]
        originals = [row["path"] for row in inputs]
        snapshots = [row["snapshot_path"] for row in inputs]
        require(len(originals) == len(set(originals)) > 0, "Invalid original input inventory.")
        require(len(snapshots) == len(set(snapshots)), "Combined module destination collision.")
        require(set(originals) == checkout_inventory(), "Checkout input inventory changed.")
        require(set(snapshots) == snapshot_inventory(snapshot), "Compiled-source inventory changed.")
        compiled_root = snapshot / ".lake/build/lib/lean"
        compiled_inputs = []
        expected_modules = set()
        for row in inputs:
            relative = relative_path(row["path"])
            compiled_relative = relative_path(row["snapshot_path"])
            require(compiled_relative == relative, f"Incorrect canonical module mapping: {relative}")
            original, copied = ROOT / relative, snapshot / compiled_relative
            require(sha(original) == row["sha256"] == sha(copied), f"Changed source input: {relative}")
            frozen = committed_bytes(commit, relative)
            require(hashlib.sha256(frozen).hexdigest() == row["sha256"],
                    f"Input differs from the stated source commit: {relative}")
            require(capture(["git", "hash-object", str(original)], ROOT) == row["git_blob"],
                    f"Git blob differs from the main receipt: {relative}")
            guarded[original] = guarded[copied] = row["sha256"]
            if copied.suffix != ".lean" or relative.as_posix() == AUDIT_SOURCE:
                continue
            module = compiled_relative.with_suffix("").as_posix().replace("/", ".")
            expected_modules.add(module)
            artifact = (compiled_root / compiled_relative).with_suffix(".olean")
            require(artifact.is_file(), f"Missing compiled local artifact: {artifact}")
            for path in sorted(artifact.parent.glob(artifact.name + "*")):
                require(path.is_file(), f"Unexpected non-file import artifact: {path}")
                digest = sha(path)
                guarded[path] = digest
                compiled_inputs.append({"module": module,
                                        "path": path.relative_to(snapshot).as_posix(), "sha256": digest})
        require(set(main_receipt["imported_local_modules"]) == expected_modules,
                "Primary receipt does not cover every canonical scientific module.")
        actual_modules = {path.relative_to(compiled_root).with_suffix("").as_posix().replace("/", ".")
                          for path in compiled_root.rglob("*.olean")}
        require(actual_modules == expected_modules, "Local compiled modules differ from the exact source closure.")
        compiled_names = {row["path"] for row in compiled_inputs}
        require({path.relative_to(snapshot).as_posix() for path in compiled_root.rglob("*.olean*")
                 if path.is_file()} == compiled_names, "Unregistered local imported artifact.")
        report["proof_inputs"] = inputs
        report["compiled_inputs"] = compiled_inputs
        report["expected_root_modules"] = sorted(expected_modules)

        primary_lines = (receipt_path.parent / "axioms.txt").read_text().splitlines()
        primary_modules = [line[7:] for line in primary_lines if line.startswith("MODULE ")]
        require(len(primary_modules) == len(set(primary_modules)) and
                set(primary_modules) == expected_modules,
                "Primary declaration audit does not cover every canonical scientific module.")
        report["primary_imported_module_count"] = len(primary_modules)
        verifier = PROJECT / "verify.py"
        require(sha(verifier) == main_receipt["verifier_sha256"], "Main verifier changed after the build.")
        for path in [verifier, auditor, runner]:
            digest = sha(path)
            require(hashlib.sha256(committed_bytes(commit, path.relative_to(ROOT))).hexdigest() == digest,
                    f"Verification source differs from the source commit: {path}")
            guarded[path] = digest
        upstream_text = auditor.read_text().replace("import Extensions\n",
                                                  "import Extensions.ObservationConverseAudit\n").replace(
            "RepetitionVerificationExtra.RawAxiomAudit", "FourLabVerificationExtra.RawAxiomAudit").replace(
            "including private/generated declarations. The primary auditor is run separately. It walks",
            "including private/generated declarations and the frozen audit module. It walks")
        blob_bytes = upstream_text.encode()
        upstream_blob = hashlib.sha1(b"blob " + str(len(blob_bytes)).encode() + b"\0" + blob_bytes).hexdigest()
        require(upstream_blob == UPSTREAM["git_blob"], "Auditor differs from the reviewed upstream traversal.")
        report["raw_audit_sha256"] = guarded[auditor]
        report["runner_sha256"] = guarded[runner]
        audit_source_dir = out / "source"
        audit_source_dir.mkdir()
        audit_snapshot = audit_source_dir / auditor.name
        shutil.copyfile(auditor, audit_snapshot)
        require(sha(audit_snapshot) == guarded[auditor], "Supplemental auditor source-copy mismatch.")
        guarded[audit_snapshot] = guarded[auditor]

        env = os.environ.copy()
        env.pop("LEAN_PATH", None)
        env["LEAN_NUM_THREADS"] = "1"
        version = capture(["lake", "env", "lean", "--version"], snapshot, env)
        require(version == main_receipt["toolchain"], "Lean toolchain differs from the main build.")
        report["toolchain"] = version
        prefix = Path(capture(["lake", "env", "lean", "--print-prefix"], snapshot, env))
        binary = (prefix / "bin/lean").resolve()
        report["lean_executable"] = {"path": str(binary), "sha256": sha(binary)}
        guarded[binary] = sha(binary)
        command = ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                   "-R", str(audit_source_dir), "-o", str(out / "RawAxiomAudit.olean"), str(audit_snapshot)]
        report["command"] = command
        report["command_cwd"] = str(snapshot)
        write_json(out / "verification.json", report)
        started = time.monotonic()
        log_path = out / "RawAxiomAudit.log"
        with log_path.open("w") as log:
            result = subprocess.run(command, cwd=snapshot, env=env, stdout=log, stderr=subprocess.STDOUT)
        report["exit_code"] = result.returncode
        report["seconds"] = round(time.monotonic() - started, 3)
        report["log_sha256"] = sha(log_path)
        require(result.returncode == 0, f"Raw auditor exited {result.returncode}; see {log_path}")
        lines = log_path.read_text().splitlines()
        roots = [json.loads(line[10:]) for line in lines if line.startswith("RAW_ROOTS ")]
        summaries = [json.loads(line[12:]) for line in lines if line.startswith("RAW_SUMMARY ")]
        require(len(summaries) == 1, "Expected one completed raw summary.")
        summary = summaries[0]
        require(len(roots) == len(expected_modules) and
                {row["module"] for row in roots} == expected_modules == set(summary["modules"]),
                "Raw root modules do not match the complete compiled-source closure.")
        root_names = {name for row in roots for name in row["names"]}
        require(len(root_names) == summary["root_declarations"] > 0, "Raw root count mismatch.")
        require(summary["reachable_declarations"] >= len(root_names), "Raw traversal count is too small.")
        require(set(summary["reachable_axioms"]) <= ALLOWED_AXIOMS, "Disallowed raw-body axiom dependency.")
        require(lines.count("RAW_AXIOM_AUDIT_PASSED") == 1, "Missing or duplicated raw success marker.")
        require(set(originals) == checkout_inventory() and set(snapshots) == snapshot_inventory(snapshot),
                "Source inventory changed during the raw audit.")
        for path, digest in guarded.items():
            require(sha(path) == digest, f"Guarded input changed during the raw audit: {path}")
        require({path.relative_to(compiled_root).with_suffix("").as_posix().replace("/", ".")
                 for path in compiled_root.rglob("*.olean")} == actual_modules,
                "Compiled local module inventory changed during the raw audit.")
        require({path.relative_to(snapshot).as_posix() for path in compiled_root.rglob("*.olean*")
                 if path.is_file()} == compiled_names, "Local import-artifact inventory changed during the raw audit.")
        report["dependency_pins_rechecked_after"] = check_dependency_pins()
        after = json.loads(receipt_path.read_text())
        for key in ["inputs", "dependencies", "verifier_sha256", "toolchain", "checkout_head"]:
            require(after[key] == main_receipt[key], f"Main receipt binding changed: {key}")
        require(after["result"] == "passed" and sha(receipt_path) == report["main_receipt_sha256_before"],
                "The passed primary receipt changed during the raw audit.")
        report["summary"] = summary
        report["root_metadata_occurrences"] = sum(len(row["names"]) for row in roots)
        report["main_receipt_sha256_after"] = sha(receipt_path)
        report["main_result_after"] = after["result"]
        report["raw_audit_olean_sha256"] = sha(out / "RawAxiomAudit.olean")
        report["result"] = "passed"
        report["finished_utc"] = utc()
        write_json(out / "verification.json", report)
        (out / "SUCCESS.txt").write_text(
            "Supplemental direct-ConstantInfo body audit passed against the hash-bound combined compiled inputs.\n"
            "The separate main receipt determines strict rebuild and fresh replay outcomes.\n")
        print(json.dumps({"result": "passed", "summary": summary, "main_result": after["result"]}, indent=2))
    except BaseException as error:
        report["result"] = "failed_or_interrupted"
        report["error"] = str(error)
        report["finished_utc"] = utc()
        write_json(out / "verification.json", report)
        raise


if __name__ == "__main__":
    main()
