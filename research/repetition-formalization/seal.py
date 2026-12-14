#!/usr/bin/env python3
"""Seal a completed repetition verification without changing its receipt.

This supplements verify.py with post-run checks of both source copies, locked
dependency revisions, evidence logs, and the published theorem register. It
does not rerun Lean and is not an independent mathematical verifier.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
STAGES = {
    "compile": ["lake", "build", "Extensions.RepetitionAudit"],
    "axioms": ["lake", "env", "lean", "-DautoImplicit=false",
               "-DwarningAsError=true", "Extensions/RepetitionAudit.lean"],
    "fresh-kernel": ["lake", "env", "leanchecker", "--fresh", "-v",
                     "Extensions.RepetitionAudit"],
}


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def capture(args: list[str], cwd: Path) -> str:
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def read_json(path: Path) -> object:
    return json.loads(path.read_text())


def relative_path(value: str) -> Path:
    path = Path(value)
    require(not path.is_absolute() and ".." not in path.parts,
            f"Unsafe relative evidence path: {value}")
    return path


def theorem_map(rows: object, label: str) -> dict:
    require(isinstance(rows, list) and bool(rows), f"Empty theorem list: {label}")
    result = {}
    for row in rows:
        require(isinstance(row, dict) and set(row) ==
                {"module", "name", "statement", "axioms"},
                f"Malformed theorem row: {label}")
        name = row["name"]
        require(isinstance(name, str) and name not in result,
                f"Invalid or duplicate theorem name in {label}: {name}")
        require(isinstance(row["axioms"], list) and
                set(row["axioms"]) <= ALLOWED_AXIOMS,
                f"Unapproved theorem axioms: {name}")
        result[name] = dict(row, axioms=sorted(row["axioms"]))
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verification", type=Path, required=True)
    parser.add_argument("--deps-root", type=Path, default=ROOT / ".lake/packages")
    parser.add_argument("--claims", type=Path, help="Exact exported theorem register; defaults to the receipt generation’s register")
    args = parser.parse_args()
    verification, deps = args.verification.resolve(), args.deps_root.resolve()
    output = verification / "seal.json"
    require(not output.exists(), f"Refusing to overwrite an existing seal: {output}")
    receipt_path = verification / "verification.json"
    receipt_digest = sha(receipt_path)
    receipt = read_json(receipt_path)
    require(receipt["schema"] in {"repetition-foundations-verification-v1", "repetition-tensor-verification-v2"},
            "Unrecognized verification receipt schema")
    require(receipt["result"] == "passed", "Verification has not completed successfully")
    require(bool(receipt.get("finished_utc")), "Missing verification finish time")
    require((verification / "SUCCESS.txt").is_file(), "Missing success marker")
    watched = {receipt_path: receipt_digest,
               Path(__file__).resolve(): sha(Path(__file__).resolve()),
               verification / "SUCCESS.txt": sha(verification / "SUCCESS.txt")}

    stages = receipt["stages"]
    require(len(stages) == len(STAGES) and
            {stage["name"] for stage in stages} == set(STAGES),
            "Verification stages do not match the required three-stage pipeline")
    logs = []
    for stage in stages:
        name = stage["name"]
        require(stage["command"] == STAGES[name] and stage["exit_code"] == 0,
                f"Incorrect or failed verification command: {name}")
        require(stage["log"] == name + ".txt", f"Unexpected stage log: {name}")
        path = verification / relative_path(stage["log"])
        require(sha(path) == stage["log_sha256"], f"Changed verification log: {name}")
        watched[path] = stage["log_sha256"]
        logs.append({"path": stage["log"], "sha256": stage["log_sha256"]})
    require("replaying Extensions.RepetitionAudit with --fresh" in
            (verification / "fresh-kernel.txt").read_text(), "Missing fresh-replay marker")

    source = verification / "source"
    require((source / ".lake/packages").resolve() == deps,
            "Dependency directory differs from the cache used by the compiled snapshot")
    require(capture(["lean", "--version"], source) == receipt["toolchain"],
            "Active Lean version differs from the verification receipt")
    inputs = receipt["inputs"]
    names = [entry["path"] for entry in inputs]
    snapshot_names = [entry.get("snapshot_path", entry["path"]) for entry in inputs]
    require(bool(names) and len(names) == len(set(names)), "Invalid input inventory")
    require(len(snapshot_names) == len(set(snapshot_names)), "Duplicate compiled module path")
    input_checks = []
    expected_checkout = {"Extensions.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json"}
    expected_checkout.update(path.relative_to(ROOT).as_posix()
                             for path in (ROOT / "Extensions").rglob("*.lean"))
    expected_checkout.update(path.relative_to(ROOT).as_posix()
                             for path in (HERE / "Extensions").rglob("*.lean"))
    require(set(names) == expected_checkout, "Input inventory differs from checkout source trees")
    expected_snapshot = {"Extensions.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json"}
    expected_snapshot.update(path.relative_to(source).as_posix()
                             for path in (source / "Extensions").rglob("*.lean"))
    require(set(snapshot_names) == expected_snapshot, "Input inventory differs from compiled source tree")
    for entry in inputs:
        relative = relative_path(entry["path"])
        snapshot_relative = relative_path(entry.get("snapshot_path", entry["path"]))
        scoped_relative = (HERE / "Extensions").relative_to(ROOT)
        canonical_snapshot = (Path("Extensions") / relative.relative_to(scoped_relative)
                              if relative.is_relative_to(scoped_relative) else relative)
        require(snapshot_relative == canonical_snapshot,
                f"Incorrect source-to-snapshot module mapping: {relative}")
        checkout, snapshot = ROOT / relative, source / snapshot_relative
        require(sha(checkout) == entry["sha256"], f"Changed checkout input: {relative}")
        require(sha(snapshot) == entry["sha256"], f"Changed compiled snapshot input: {relative}")
        require(capture(["git", "hash-object", str(checkout)], ROOT) == entry["git_blob"],
                f"Git blob mismatch: {relative}")
        watched[checkout] = watched[snapshot] = entry["sha256"]
        input_checks.append({"path": entry["path"], "snapshot_path": snapshot_relative.as_posix(),
                             "sha256": entry["sha256"],
                             "checkout_matches": True, "compiled_snapshot_matches": True})
    verifier = HERE / "verify.py"
    require(sha(verifier) == receipt["verifier_sha256"], "Verification script changed during run")
    watched[verifier] = receipt["verifier_sha256"]

    manifest = read_json(source / "lake-manifest.json")
    packages = manifest["packages"]
    recorded = {item["name"]: item for item in receipt["dependencies"]}
    require(len(recorded) == len(receipt["dependencies"]) == len(packages) and
            set(recorded) == {package["name"] for package in packages},
            "Dependency inventory does not match the locked manifest")
    dependency_checks = []
    for package in packages:
        name, revision = package["name"], package["rev"]
        path = deps / relative_path(name)
        require(recorded[name]["expected"] == recorded[name]["actual"] == revision and
                recorded[name]["tracked_sources_clean"] is True,
                f"Initial dependency receipt did not establish the manifest pin: {name}")
        actual = capture(["git", "rev-parse", "HEAD"], path)
        require(actual == revision, f"Dependency revision changed after build: {name}")
        require(not capture(["git", "status", "--porcelain", "--untracked-files=no"], path),
                f"Dependency tracked sources changed after build: {name}")
        dependency_checks.append({"name": name, "expected": revision, "actual": actual,
                                  "tracked_sources_clean": True})

    claims_path = (args.claims.resolve() if args.claims else
                   HERE / ("round2/claims.json" if receipt["schema"] == "repetition-tensor-verification-v2"
                           else "claims.json"))
    theorem_path = verification / "theorems.json"
    if receipt["schema"] == "repetition-tensor-verification-v2":
        require(receipt.get("local_module_coverage_complete") is True, "Missing complete import coverage")
        expected_modules = {name[:-5].replace("/", ".") for name in snapshot_names if name.endswith(".lean")}
        expected_modules.remove("Extensions.RepetitionAudit")
        require(set(receipt["imported_local_modules"]) == expected_modules,
                "Imported modules do not cover the recorded local source inventory")
    claims_digest, theorem_digest = sha(claims_path), sha(theorem_path)
    require(theorem_digest == receipt["theorems_sha256"], "Compiled theorem register changed")
    claimed = theorem_map(read_json(claims_path)["theorems"], "claims.json")
    compiled = theorem_map(read_json(theorem_path), "theorems.json")
    if receipt["schema"] == "repetition-tensor-verification-v2":
        audit_lines = (verification / "axioms.txt").read_text().splitlines()
        audit_modules = [line[7:] for line in audit_lines if line.startswith("MODULE ")]
        require(len(audit_modules) == len(set(audit_modules)) and
                set(audit_modules) == expected_modules,
                "Hashed audit log does not report the complete imported-module inventory")
        audit_rows = [json.loads(line[6:]) for line in audit_lines if line.startswith("AUDIT ")]
        audit_map = theorem_map(audit_rows, "axioms.txt")
        new_modules = {name for name in expected_modules
                       if name.startswith("Extensions.Repetition") and
                       name != "Extensions.RepetitionBridge"}
        audit_selected = {name: row for name, row in audit_map.items() if row["module"] in new_modules}
        require(audit_selected == compiled,
                "Theorem register differs from actual AUDIT rows in the hashed log")
        require(len(audit_rows) == receipt["combined_exported_theorems"],
                "Incorrect combined audit theorem count")
    require(claimed == compiled,
            "Claim register differs from compiled theorem names, modules, statements or axioms")
    require(len(compiled) == receipt["new_exported_theorems"], "Incorrect theorem count")
    watched[claims_path], watched[theorem_path] = claims_digest, theorem_digest
    for path, digest in watched.items():
        require(sha(path) == digest, f"Input or evidence changed while sealing: {path}")

    seal = {
        "schema": ("repetition-tensor-seal-v2" if receipt["schema"] == "repetition-tensor-verification-v2"
                   else "repetition-foundations-seal-v1"), "result": "passed",
        "checked_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "checkout_head_at_seal": capture(["git", "rev-parse", "HEAD"], ROOT),
        "verification_receipt_sha256": receipt_digest,
        "verification_script_sha256": receipt["verifier_sha256"],
        "seal_script_sha256": watched[Path(__file__).resolve()],
        "claims_path": str(claims_path.relative_to(ROOT)), "claims_sha256": claims_digest, "compiled_theorems_sha256": theorem_digest,
        "matched_theorems": len(compiled), "inputs": input_checks,
        "dependencies_rechecked": dependency_checks, "logs": logs,
        "success_marker_sha256": watched[verification / "SUCCESS.txt"],
        "scope": "Post-run source, dependency-pin and evidence binding; no additional proof replay. "
                 "Both checkout and compiled snapshot match every recorded input. "
                 "External compiled artifacts are reused, not rebuilt or authenticated by this seal. "
                 "The claim register exactly matches the compiled theorem statements and axioms. "
                 "The original verification receipt is not modified.",
    }
    with output.open("x") as stream:
        stream.write(json.dumps(seal, indent=2, ensure_ascii=False) + "\n")
    print(f"Sealed {len(inputs)} inputs, {len(packages)} dependency pins and "
          f"{len(compiled)} theorem statements: {output}")


if __name__ == "__main__":
    main()
