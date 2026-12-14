#!/usr/bin/env python3
"""Rebuild, audit and freshly kernel-replay the composed four-lab endpoint.

Run from any directory. A read-only pinned dependency cache can be supplied
with --deps-root or FOURLAB_DEPS_ROOT. Otherwise use this repository's
.lake/packages after fetching its locked dependencies. Outputs are isolated;
the dependency cache and other worktrees are never modified.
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
ROOT = HERE.parents[1]
DISCOVERY = "0ea48977eb5831fd03b8fa08d5ce628e680fb21a"
COMPARISON = "research/observation-thresholds/Extensions/ObservationComparison.lean"
COMPARISON_BLOB = "4bcd2e3a7e1b792a6cebd0c95a4d4693a6bb1fb5"
LEAN_VERSION = "4.33.1"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
MODULES = [
    "ObservationComparison", "ObservationPermutation", "ObservationLabelStates",
    "ObservationLabelDensity", "ObservationLabelMoments", "ObservationTensorInvariant",
    "ObservationTensorBlocks", "ObservationUnitaryHaar", "ObservationTensorHaar",
    "ObservationFourLabBlindness",
    "ObservationCodedOperators", "ObservationCodedDensity", "ObservationCodedPreparation",
    "ObservationLabelEquivalence", "ObservationCodedStates", "ObservationFourPartyMarginals",
    "ObservationCodedLabels", "ObservationCodedWitness", "ObservationCodedRank",
    "ObservationFourContraction", "ObservationLabelWitness", "ObservationLocalFrames",
    "ObservationHermitianWitness",
    "ObservationCodedObservation", "ObservationCodedDecoder", "ObservationCodedFidelity",
    "ObservationFourLabThreshold", "ObservationFourLabAudit",
]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def utc() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def capture(args: list[str], cwd: Path = ROOT) -> str:
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def write_json(path: Path, value: object) -> None:
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--deps-root", type=Path,
                        default=Path(os.environ.get("FOURLAB_DEPS_ROOT", ROOT / ".lake/packages")))
    parser.add_argument("--output", type=Path, default=HERE / "build/verified")
    args = parser.parse_args()
    deps, out = args.deps_root.resolve(), args.output.resolve()
    if out.exists() and any(out.iterdir()):
        raise SystemExit(f"Output must be new or empty: {out}")
    out.mkdir(parents=True, exist_ok=True)
    (out / "lean/Extensions").mkdir(parents=True)
    (out / "source/Extensions").mkdir(parents=True)
    receipt: dict = {
        "schema": "four-lab-combined-verification-v1", "started_utc": utc(),
        "discovery_commit": DISCOVERY,
        "checkout_base": capture(["git", "rev-parse", "HEAD"]),
        "checkout_branch": capture(["git", "branch", "--show-current"]),
        "proof_source_commit": None,
        "proof_source_commit_note": "Bind the recorded source hashes to the published source commit separately.",
        "result": "running", "stages": [], "inputs": [], "dependencies": [],
        "trust_boundary": {
            "new_project_sources_recompiled": True,
            "pinned_compiled_dependency_imports_used": True,
            "all_dependency_sources_recompiled": False,
            "fresh_replay": "One combined import; all imported and local constants replayed from an empty environment by the Lean kernel in a separate process.",
            "independently_implemented_verifier": False,
            "scientific_scope": "The exact compiled theorem types. Full four-laboratory Bell separation is not inferred from the observation endpoint.",
        },
    }
    write_json(out / "verification.json", receipt)
    try:
        assert (ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v" + LEAN_VERSION
        toolchain = capture(["lean", "--version"])
        assert f"version {LEAN_VERSION}" in toolchain and LEAN_COMMIT[:12] in toolchain, toolchain
        receipt["toolchain"] = toolchain
        (out / "toolchain.txt").write_text(toolchain + "\n")
        manifest = json.loads((ROOT / "lake-manifest.json").read_text())
        assert next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib") == MATHLIB_COMMIT
        search_path = [str(out / "lean")]
        for package in manifest["packages"]:
            path = deps / package["name"]
            actual = capture(["git", "rev-parse", "HEAD"], path)
            assert actual == package["rev"], (package["name"], actual, package["rev"])
            dirty = capture(["git", "status", "--porcelain", "--untracked-files=no"], path)
            assert not dirty, f"Tracked dependency source is modified: {package['name']}"
            lib = path / ".lake/build/lib/lean"
            if package["name"] == "mathlib":
                assert lib.is_dir(), f"Missing compiled Mathlib imports: {lib}"
            # Some locked packages (for example Cli) are Lake build dependencies,
            # not proof imports. Lean itself rejects any missing required module.
            if lib.is_dir():
                search_path.append(str(lib))
            receipt["dependencies"].append({"name": package["name"], "expected": package["rev"],
                                             "actual": actual, "tracked_sources_clean": True,
                                             "compiled_import_directory_present": lib.is_dir()})
        env = os.environ.copy()
        # Do not inherit application modules or another task's output path.
        env["LEAN_PATH"] = os.pathsep.join(search_path)
        # Match the repository's replay harness and keep the closure replay bounded.
        env["LEAN_NUM_THREADS"] = "1"
        receipt["lean_path"] = search_path
        receipt["lean_num_threads"] = 1
        assert capture(["git", "hash-object", COMPARISON]) == COMPARISON_BLOB
        originals = {}
        blocked = re.compile(r"\b(?:sorry|admit|sorryAx)\b|(?m:^\s*(?:(?:private|protected)\s+)?axiom\s)")
        for module in MODULES:
            path = ROOT / COMPARISON if module == "ObservationComparison" else HERE / "Extensions" / f"{module}.lean"
            contents = path.read_text()
            assert not blocked.search(contents), f"Prohibited proof placeholder or axiom in {path}"
            if re.search(r"set_option\s+(?:debug\.skipKernelTC|trace\.compiler|kernel\.trustLevel)", contents):
                raise AssertionError(f"Unexpected checking option in {path}")
            snapshot = out / "source/Extensions" / path.name
            shutil.copyfile(path, snapshot)
            digest = sha(path)
            assert sha(snapshot) == digest
            originals[path] = digest
            receipt["inputs"].append({"module": "Extensions." + module,
                                      "path": str(path.relative_to(ROOT)), "sha256": digest,
                                      "git_blob": capture(["git", "hash-object", str(path)])})
        for path in [ROOT / "lean-toolchain", ROOT / "lake-manifest.json", Path(__file__).resolve()]:
            originals[path] = sha(path)
            receipt["inputs"].append({"path": str(path.relative_to(ROOT)), "sha256": sha(path),
                                      "git_blob": capture(["git", "hash-object", str(path)])})
        write_json(out / "verification.json", receipt)

        def run(name: str, cmd: list[str]) -> None:
            print(f"Starting {name}", flush=True)
            log = out / f"{name}.log"
            start = time.monotonic()
            with log.open("w") as stream:
                result = subprocess.run(cmd, cwd=ROOT, env=env, stdout=stream, stderr=subprocess.STDOUT)
            record = {"name": name, "command": cmd, "exit_code": result.returncode,
                      "seconds": round(time.monotonic() - start, 3), "log": log.name,
                      "log_sha256": sha(log)}
            receipt["stages"].append(record)
            write_json(out / "verification.json", receipt)
            if result.returncode:
                print(log.read_text()[-12000:], file=sys.stderr)
                raise RuntimeError(f"{name} exited {result.returncode}")
            print(f"Passed {name} ({record['seconds']} s)", flush=True)

        for module in MODULES:
            run(module, ["lean", "-DautoImplicit=false", "-DwarningAsError=true",
                         "-R", str(out / "source"), "-o", str(out / "lean/Extensions" / f"{module}.olean"),
                         str(out / "source/Extensions" / f"{module}.lean")])
        audit = (out / "ObservationFourLabAudit.log").read_text()
        rows = [json.loads(line[6:]) for line in audit.splitlines() if line.startswith("AUDIT ")]
        total = re.search(r"^TOTAL (\d+)$", audit, re.MULTILINE)
        assert total and len(rows) == int(total[1]) and rows
        assert len({row["name"] for row in rows}) == len(rows)
        assert all(set(row["axioms"]) <= ALLOWED_AXIOMS for row in rows)
        found_modules = {row["module"] for row in rows}
        expected_modules = {"Extensions." + module for module in MODULES[:-1]}
        assert found_modules == expected_modules, (found_modules, expected_modules)
        write_json(out / "theorems.json", rows)
        receipt["exported_theorems"] = len(rows)
        receipt["inspected_declarations"] = int(re.search(r"^INSPECTED (\d+)$", audit, re.MULTILINE)[1])
        run("fresh-kernel", ["leanchecker", "--fresh", "-v", "Extensions.ObservationFourLabAudit"])
        assert "replaying Extensions.ObservationFourLabAudit with --fresh" in (out / "fresh-kernel.log").read_text()
        for path, digest in originals.items():
            assert sha(path) == digest, f"Source changed during verification: {path}"
        receipt["result"] = "passed"
        receipt["finished_utc"] = utc()
        receipt["theorems_sha256"] = sha(out / "theorems.json")
        write_json(out / "verification.json", receipt)
        (out / "SUCCESS.txt").write_text("Strict source rebuild, environment axiom audit and full-closure fresh kernel replay passed.\n")
        print("Combined verification passed.", flush=True)
    except BaseException as error:
        receipt["result"] = "failed_or_interrupted"
        receipt["error"] = str(error)
        receipt["finished_utc"] = utc()
        write_json(out / "verification.json", receipt)
        raise


if __name__ == "__main__":
    main()
