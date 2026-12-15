#!/usr/bin/env python3
"""Rebuild, audit and freshly kernel-replay the four-lab cubic label-optimality closure.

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
AUDIT = "ObservationLabelLowerAudit"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sources() -> tuple[dict[str, Path], list[str]]:
    """Resolve every local import from explicit, disjoint source directories."""
    ordered: dict[str, Path] = {}
    visiting: set[str] = set()
    mathlib: set[str] = set()
    roots = [HERE / "Extensions",
             ROOT / "research/four-lab-labelsize/Extensions",
             ROOT / "research/four-lab-converse/Extensions",
             ROOT / "research/four-lab-converse/vendor/Extensions",
             ROOT / "research/four-lab-formalization/Extensions",
             ROOT / "research/observation-thresholds/Extensions", ROOT / "Extensions"]

    def visit(name: str) -> None:
        if name in ordered:
            return
        assert name not in visiting, f"Import cycle: {name}"
        visiting.add(name)
        found = [root / f"{name}.lean" for root in roots if (root / f"{name}.lean").is_file()]
        assert found, f"Missing local import: {name}"
        # A later supervisor integration can introduce an upstream snapshot
        # at its canonical root path. Identical aliases are harmless; an
        # evolved, different version must be reviewed instead of shadowed.
        assert all(candidate.read_bytes() == found[0].read_bytes() for candidate in found), (
            "Divergent local module aliases", name, found)
        path = found[0]
        for line in path.read_text().splitlines():
            if not line.startswith("import "):
                continue
            for imported in line.split()[1:]:
                if imported.startswith("Extensions."):
                    visit(imported.removeprefix("Extensions."))
                elif imported == "Mathlib" or imported.startswith("Mathlib."):
                    mathlib.add(imported)
        ordered[name] = path
        visiting.remove(name)

    visit(AUDIT)
    return ordered, sorted(mathlib)


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def utc() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def capture(args: list[str], cwd: Path = ROOT) -> str:
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def write_json(path: Path, value: object) -> None:
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")


def main() -> None:
    if sys.flags.optimize:
        raise SystemExit("Use normal Python without -O or PYTHONOPTIMIZE.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--deps-root", type=Path,
                        default=Path(os.environ.get("FOURLAB_DEPS_ROOT", ROOT / ".lake/packages")))
    parser.add_argument("--output", type=Path, default=HERE / "build/verified")
    parser.add_argument("--mathlib-roots", action="store_true",
                        help="Print only the actual transitive closure's direct Mathlib imports.")
    args = parser.parse_args()
    modules, mathlib_roots = sources()
    if args.mathlib_roots:
        print("\n".join(mathlib_roots))
        return
    deps, out = args.deps_root.resolve(), args.output.resolve()
    if out.exists() and any(out.iterdir()):
        raise SystemExit(f"Output must be new or empty: {out}")
    out.mkdir(parents=True, exist_ok=True)
    (out / "lean/Extensions").mkdir(parents=True)
    (out / "source/Extensions").mkdir(parents=True)
    receipt: dict = {
        "schema": "four-lab-label-lower-verification-v1", "started_utc": utc(),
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
            "fresh_replay": "One combined import; safe imported and local proof declarations replayed from an empty environment by the Lean kernel in a separate process. Unsafe/partial implementation constants are outside this claim.",
            "independently_implemented_verifier": False,
            "compiled_cache_authenticated_from_source": False,
            "scientific_scope": "Complete cubic cardinality optimality for finite positive normalized signed labels with vanishing moments 2 through k (k>=3); actual persistent four-frame blindness is equivalent to those moments for the stated nontrivial full-rank complementary coded sources when k>=5; attained physical minima with and without a first signal at k+1 have matching uniform bounds. The constructed actual quantum threshold retains k>=3. Optimality is within this complementary-label class, not unrestricted quantum dimension optimality. The finite adaptive protocol grammar and recursive local-integral converse class do not establish an unrestricted jointly measurable adaptive-policy representation theorem.",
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
        upstream = json.loads((HERE / "UPSTREAM.json").read_text())
        # Every inherited module in the actual import closure has exactly one
        # provenance row, and every provenance row must actually be used.
        # Comparing both names and paths also rejects an accidental snapshot
        # shadowing a pinned module under the new packet's source directory.
        pins = upstream["sources"]
        assert len({row["module"] for row in pins}) == len(pins), "Duplicate upstream module pins"
        assert len({row["path"] for row in pins}) == len(pins), "Duplicate upstream source paths"
        inherited = {"Extensions." + name: str(path.relative_to(ROOT))
                     for name, path in modules.items()
                     if not path.is_relative_to(HERE / "Extensions")}
        pinned = {row["module"]: row["path"] for row in pins}
        assert inherited == pinned, (
            "Inherited import closure and provenance pins differ",
            {name: path for name, path in inherited.items() if pinned.get(name) != path},
            {name: path for name, path in pinned.items() if inherited.get(name) != path})
        receipt["inherited_pin_check"] = {
            "inherited_source_count": len(inherited), "unique_pin_count": len(pins),
            "exact_module_and_path_match": True, "modules": sorted(inherited)}
        for row in pins:
            path = ROOT / row["path"]
            assert sha(path) == row["sha256"], row
            assert capture(["git", "hash-object", str(path)]) == row["git_blob"], row
            # This also authenticates the claimed path at the exact upstream Git commit.
            assert capture(["git", "rev-parse", row["source_commit"] + ":" + row["source_path"]]) == row["git_blob"], row
        receipt["upstream_sources"] = upstream["sources"]
        receipt["mathlib_roots"] = mathlib_roots
        blocked = re.compile(r"\b(?:sorry|admit|sorryAx)\b|(?m:^\s*(?:(?:private|protected)\s+)?axiom\s)")
        for module, path in modules.items():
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
        for path in [ROOT / "lean-toolchain", ROOT / "lake-manifest.json", ROOT / "lakefile.toml",
                     Path(__file__).resolve(), HERE / "UPSTREAM.json"]:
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

        for module in modules:
            run(module, ["lean", "-DautoImplicit=false", "-DwarningAsError=true",
                         "-R", str(out / "source"), "-o", str(out / "lean/Extensions" / f"{module}.olean"),
                         str(out / "source/Extensions" / f"{module}.lean")])
        audit = (out / f"{AUDIT}.log").read_text()
        rows = [json.loads(line[6:]) for line in audit.splitlines() if line.startswith("AUDIT ")]
        total = re.search(r"^TOTAL (\d+)$", audit, re.MULTILINE)
        assert total and len(rows) == int(total[1]) and rows
        assert len({row["name"] for row in rows}) == len(rows)
        assert all(set(row["axioms"]) <= ALLOWED_AXIOMS for row in rows)
        found_modules = set(re.findall(r"^MODULE (Extensions\.[A-Za-z0-9_]+)$", audit, re.MULTILINE))
        expected_modules = {"Extensions." + module for module in modules if module != AUDIT}
        assert found_modules == expected_modules, (found_modules, expected_modules)
        assert {row["module"] for row in rows} <= expected_modules
        write_json(out / "theorems.json", rows)
        receipt["exported_theorems"] = len(rows)
        receipt["inspected_declarations"] = int(re.search(r"^INSPECTED (\d+)$", audit, re.MULTILINE)[1])
        run("fresh-kernel", ["leanchecker", "--fresh", "-v", "Extensions." + AUDIT])
        assert f"replaying Extensions.{AUDIT} with --fresh" in (out / "fresh-kernel.log").read_text()
        for path, digest in originals.items():
            assert sha(path) == digest, f"Source changed during verification: {path}"
        for row in receipt["inputs"]:
            if "module" in row:
                snapshot = out / "source/Extensions" / (row["module"].removeprefix("Extensions.") + ".lean")
                assert sha(snapshot) == row["sha256"], f"Checked source snapshot changed: {snapshot}"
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
