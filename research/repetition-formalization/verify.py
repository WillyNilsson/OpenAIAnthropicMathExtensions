#!/usr/bin/env python3
"""Cleanly rebuild and audit the canonical root and repetition packet, then replay.

The source snapshot contains no project object files. Locked compiled external
dependencies are reused and identified; the final Lean-kernel process freshly
replays the entire imported closure. External dependencies are not recompiled
from source, and the checker is not an independently implemented kernel.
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
import time


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SCOPED_SOURCE = HERE / "Extensions"
LEAN_VERSION = "4.33.1"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
FOUNDATION_MODULES = {
    'Extensions.RepetitionPolar',
    'Extensions.RepetitionGram',
    'Extensions.RepetitionContraction',
    'Extensions.RepetitionCovariance',
    'Extensions.RepetitionMarginal',
    'Extensions.RepetitionFinite',
}
ROUND2_MODULES = {
    'Extensions.RepetitionBlockContraction',
    'Extensions.RepetitionClassical',
    'Extensions.RepetitionComplexRate',
    'Extensions.RepetitionConditioning',
    'Extensions.RepetitionConvex',
    'Extensions.RepetitionDeFinetti',
    'Extensions.RepetitionEffectBound',
    'Extensions.RepetitionFiniteAssembly',
    'Extensions.RepetitionHaarMoment',
    'Extensions.RepetitionInsertion',
    'Extensions.RepetitionLaw',
    'Extensions.RepetitionLimit',
    'Extensions.RepetitionMeasurement',
    'Extensions.RepetitionMixed',
    'Extensions.RepetitionOperational',
    'Extensions.RepetitionOperationalProduct',
    'Extensions.RepetitionPrefactor',
    'Extensions.RepetitionPurification',
    'Extensions.RepetitionQuantumMixture',
    'Extensions.RepetitionRamsey',
    'Extensions.RepetitionRate',
    'Extensions.RepetitionSelection',
    'Extensions.RepetitionSquareRoot',
    'Extensions.RepetitionStateSpace',
    'Extensions.RepetitionSymmetric',
    'Extensions.RepetitionTail',
    'Extensions.RepetitionTensorPower',
    'Extensions.RepetitionTensorTheorem',
    'Extensions.RepetitionTomography',
    'Extensions.RepetitionTraceNorm',
    'Extensions.RepetitionUniversal',
    'Extensions.RepetitionVectorized',
}
REUSED_MODULES = {
    'Extensions.ObservationUnitaryHaar',
    'Extensions.ObservationTensorInvariant',
    'Extensions.ObservationPermutation',
    'Extensions.ObservationTensorBlocks',
    'Extensions.ObservationTensorHaar',
}
ROUND3_MODULES = {
    'Extensions.RepetitionAttainment',
    'Extensions.RepetitionCountBounds',
    'Extensions.RepetitionCountConditional',
    'Extensions.RepetitionCountDiagonal',
    'Extensions.RepetitionCountEnvironment',
    'Extensions.RepetitionCountLatent',
    'Extensions.RepetitionCountLaw',
    'Extensions.RepetitionCountLocal',
    'Extensions.RepetitionCountMultinomial',
    'Extensions.RepetitionCountParity',
    'Extensions.RepetitionCountPushforward',
    'Extensions.RepetitionCountRestriction',
    'Extensions.RepetitionCountStirling',
    'Extensions.RepetitionCountTilt',
    'Extensions.RepetitionCountUniform',
    'Extensions.RepetitionEntropyRemainder',
    'Extensions.RepetitionIidMoments',
    'Extensions.RepetitionPOVM',
    'Extensions.RepetitionPOVMClosure',
    'Extensions.RepetitionPOVMCompare',
    'Extensions.RepetitionPOVMEntropy',
    'Extensions.RepetitionPOVMFaithful',
    'Extensions.RepetitionPOVMOptima',
    'Extensions.RepetitionPOVMPair',
    'Extensions.RepetitionPOVMProducts',
    'Extensions.RepetitionPOVMRestriction',
    'Extensions.RepetitionPOVMState',
    'Extensions.RepetitionPairDuality',
    'Extensions.RepetitionPairFace',
    'Extensions.RepetitionPairFamily',
    'Extensions.RepetitionPairOptimizer',
    'Extensions.RepetitionPositivePair',
    'Extensions.RepetitionRelativeEntropy',
    'Extensions.RepetitionTypeLaw',
    'Extensions.RepetitionTypeRemainder',
    'Extensions.RepetitionTypeSites',
    'Extensions.RepetitionWernerBridge',
    'Extensions.RepetitionWernerRate',
    'Extensions.RepetitionWernerSharpness',
    'Extensions.RepetitionWernerValues',
}
NEW_MODULES = FOUNDATION_MODULES | ROUND2_MODULES | ROUND3_MODULES

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def utc() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def capture(args: list[str], cwd: Path = ROOT) -> str:
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def save(path: Path, value: object) -> None:
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")


def main() -> None:
    if not __debug__:
        raise SystemExit("Verification requires Python assertions enabled; unset PYTHONOPTIMIZE and do not use -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--deps-root", type=Path, default=ROOT / ".lake/packages")
    parser.add_argument("--output", type=Path, default=HERE / "build/verified")
    args = parser.parse_args()
    deps, out = args.deps_root.resolve(), args.output.resolve()
    if out.exists() and any(out.iterdir()):
        raise SystemExit(f"Output must be new or empty: {out}")
    out.mkdir(parents=True, exist_ok=True)
    source = out / "source"
    (source / "Extensions").mkdir(parents=True)
    receipt = {
        "schema": "repetition-canonical-verification-v3", "started_utc": utc(),
        "checkout_head": capture(["git", "rev-parse", "HEAD"]),
        "checkout_branch": capture(["git", "branch", "--show-current"]),
        "result": "running", "stages": [], "inputs": [], "dependencies": [],
        "source_binding": "Exact input hashes are bound to a published commit in a separate record.",
        "trust_boundary": {
            "all_local_project_sources_recompiled": True,
            "existing_local_project_object_files_imported": False,
            "pinned_compiled_external_dependencies_used": True,
            "all_external_dependency_sources_recompiled": False,
            "fresh_replay": "Entire combined import closure replayed from an empty environment by the Lean kernel in a separate process.",
            "independently_implemented_verifier": False,
            "scientific_scope": "Exact reported theorem types and explicit imported-module coverage. Central tensor and operational results must appear as unconditional statements in the audited register; this receipt does not certify novelty, external peer review or unrelated manuscript claims.",
        },
    }
    save(out / "verification.json", receipt)
    try:
        assert (ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v" + LEAN_VERSION
        toolchain = capture(["lean", "--version"])
        assert f"version {LEAN_VERSION}" in toolchain and LEAN_COMMIT[:12] in toolchain
        receipt["toolchain"] = toolchain
        (out / "toolchain.txt").write_text(toolchain + "\n")
        manifest = json.loads((ROOT / "lake-manifest.json").read_text())
        assert next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib") == MATHLIB_COMMIT
        for package in manifest["packages"]:
            path = deps / package["name"]
            actual = capture(["git", "rev-parse", "HEAD"], path)
            assert actual == package["rev"], (package["name"], actual, package["rev"])
            assert not capture(["git", "status", "--porcelain", "--untracked-files=no"], path), package["name"]
            receipt["dependencies"].append({"name": package["name"], "expected": package["rev"],
                                             "actual": actual, "tracked_sources_clean": True})
        originals = {}
        inputs = [ROOT / "Extensions.lean", *sorted((ROOT / "Extensions").rglob("*.lean")),
                  ROOT / "tools/RepetitionAudit.lean",
                  ROOT / "lean-toolchain", ROOT / "lakefile.toml", ROOT / "lake-manifest.json"]
        assert not list(SCOPED_SOURCE.rglob("*.lean")), "Scoped repetition sources duplicate the canonical root"
        root_modules = {".".join(p.relative_to(ROOT).with_suffix("").parts)
                        for p in (ROOT / "Extensions").rglob("*.lean")}
        assert NEW_MODULES | REUSED_MODULES <= root_modules, "Incomplete canonical repetition/Observation source set"
        canonical_packet = {name for name in root_modules
                            if name.startswith("Extensions.Repetition") and
                            name != "Extensions.RepetitionBridge"} | REUSED_MODULES
        assert canonical_packet == NEW_MODULES | REUSED_MODULES, "Unregistered canonical repetition module"
        compiled_paths = set()
        blocked = re.compile(r"\b(?:sorry|admit|sorryAx)\b|(?m:^\s*(?:(?:private|protected)\s+)?axiom\s)")
        for path in inputs:
            relative = path.relative_to(ROOT)
            compiled_relative = relative
            assert compiled_relative not in compiled_paths, f"Duplicate combined module path: {compiled_relative}"
            compiled_paths.add(compiled_relative)
            if path.suffix == ".lean":
                assert not blocked.search(path.read_text()), f"Prohibited proof placeholder or axiom in {path}"
                assert not re.search(r"set_option\s+(?:debug\.skipKernelTC|kernel\.trustLevel)", path.read_text())
            destination = source / compiled_relative
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, destination)
            digest = sha(path)
            assert sha(destination) == digest
            originals[path] = digest
            receipt["inputs"].append({"path": relative.as_posix(),
                                      "snapshot_path": compiled_relative.as_posix(), "sha256": digest,
                                      "git_blob": capture(["git", "hash-object", str(path)])})
        originals[Path(__file__).resolve()] = sha(Path(__file__).resolve())
        receipt["verifier_sha256"] = sha(Path(__file__).resolve())
        (source / ".lake").mkdir()
        (source / ".lake/packages").symlink_to(deps, target_is_directory=True)
        env = os.environ.copy()
        env.pop("LEAN_PATH", None)
        env["LEAN_NUM_THREADS"] = "2"
        receipt["lean_num_threads_build"] = 2
        save(out / "verification.json", receipt)

        def run(name: str, cmd: list[str], threads: int = 2) -> None:
            print(f"Starting {name}", flush=True)
            log = out / f"{name}.txt"
            stage_env = dict(env, LEAN_NUM_THREADS=str(threads))
            started = time.monotonic()
            with log.open("w") as stream:
                result = subprocess.run(cmd, cwd=source, env=stage_env,
                                        stdout=stream, stderr=subprocess.STDOUT)
            receipt["stages"].append({"name": name, "command": cmd,
                                       "exit_code": result.returncode,
                                       "seconds": round(time.monotonic() - started, 3),
                                       "log": log.name, "log_sha256": sha(log)})
            save(out / "verification.json", receipt)
            if result.returncode:
                raise RuntimeError(f"{name} exited {result.returncode}; see {log}")
            print(f"Passed {name} ({receipt['stages'][-1]['seconds']} s)", flush=True)

        run("compile", ["lake", "build", "Extensions"])
        run("axioms", ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                       "tools/RepetitionAudit.lean"])
        audit = (out / "axioms.txt").read_text()
        rows = [json.loads(line[6:]) for line in audit.splitlines() if line.startswith("AUDIT ")]
        total = re.search(r"^TOTAL (\d+)$", audit, re.MULTILINE)
        assert total and len(rows) == int(total[1]) and rows
        assert len({row["name"] for row in rows}) == len(rows)
        assert all(set(row["axioms"]) <= ALLOWED_AXIOMS for row in rows)
        imported = {line[7:] for line in audit.splitlines() if line.startswith("MODULE ")}
        expected = {entry["snapshot_path"][:-5].replace("/", ".") for entry in receipt["inputs"]
                    if entry["snapshot_path"].endswith(".lean") and
                    (entry["snapshot_path"] == "Extensions.lean" or
                     entry["snapshot_path"].startswith("Extensions/"))}
        assert imported == expected, {"missing": sorted(expected - imported),
                                      "unexpected": sorted(imported - expected)}
        receipt["imported_local_modules"] = sorted(imported)
        receipt["audit_module_compiled_separately"] = "tools/RepetitionAudit.lean"
        receipt["local_module_coverage_complete"] = True
        receipt["source_module_groups"] = {
            "foundation": sorted(FOUNDATION_MODULES),
            "round2": sorted(ROUND2_MODULES), "round3": sorted(ROUND3_MODULES),
            "reused": sorted(REUSED_MODULES)}
        new_rows = [row for row in rows if row["module"] in NEW_MODULES]
        assert {row["module"] for row in new_rows} == NEW_MODULES
        save(out / "theorems.json", new_rows)
        receipt["combined_exported_theorems"] = len(rows)
        receipt["new_exported_theorems"] = len(new_rows)
        receipt["round3_exported_theorems"] = sum(row["module"] in ROUND3_MODULES for row in rows)
        receipt["round2_exported_theorems"] = sum(row["module"] in ROUND2_MODULES for row in rows)
        receipt["foundation_exported_theorems"] = sum(row["module"] in FOUNDATION_MODULES for row in rows)
        receipt["reused_exported_theorems"] = sum(row["module"] in REUSED_MODULES for row in rows)
        receipt["inspected_project_declarations"] = int(re.search(r"^INSPECTED (\d+)$", audit, re.MULTILINE)[1])
        run("fresh-kernel", ["lake", "env", "leanchecker", "--fresh", "-v", "Extensions"], threads=1)
        assert "replaying Extensions with --fresh" in (out / "fresh-kernel.txt").read_text()
        for path, digest in originals.items():
            assert sha(path) == digest, f"Source changed during verification: {path}"
        receipt["result"] = "passed"
        receipt["finished_utc"] = utc()
        receipt["theorems_sha256"] = sha(out / "theorems.json")
        save(out / "verification.json", receipt)
        (out / "SUCCESS.txt").write_text("Clean root-union source build, complete local import coverage, recursive axiom audit and full-closure fresh Lean-kernel replay passed.\n")
        print("Combined verification passed.", flush=True)
    except BaseException as error:
        receipt["result"] = "failed_or_interrupted"
        receipt["error"] = str(error)
        receipt["finished_utc"] = utc()
        save(out / "verification.json", receipt)
        raise


if __name__ == "__main__":
    main()
