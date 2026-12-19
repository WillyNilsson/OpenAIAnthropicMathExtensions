#!/usr/bin/env python3
"""Reproduce the original transfer-lemma verification in an available Mathlib tree.

Usage:
  python verify_extensions.py --packages /path/to/lake/packages

The packages directory contains mathlib and its auxiliary Lake packages, each
with compiled .lake/build/lib/lean artifacts for the chosen Lean toolchain.
This verifies only EffectiveCancellation.lean, not the upstream Alpöge archive.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--packages", type=Path, required=True)
    parser.add_argument("--toolchain", default="leanprover/lean4:v4.35.0")
    parser.add_argument("--receipt-from-log", action="store_true",
                        help="Record the just-completed successful verification without recompiling")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    source = here / "EffectiveCancellation.lean"
    package_dirs = sorted(p for p in args.packages.iterdir() if p.is_dir())
    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join(str(p / ".lake/build/lib/lean") for p in package_dirs)
    command = ["lean", "+" + args.toolchain, str(source)]
    if args.receipt_from_log:
        log = (here / "EffectiveCancellation.build.log").read_text()
        if not log.rstrip().endswith("exit=0"):
            raise RuntimeError("The existing log does not record successful compilation")
        returncode = 0
    else:
        result = subprocess.run(command, env=env, text=True, capture_output=True, timeout=60)
        log = result.stdout + result.stderr
        returncode = result.returncode
        (here / "EffectiveCancellation.build.log").write_text(log + f"\nexit={returncode}\n")
    mathlib = args.packages / "mathlib"
    head = mathlib / ".git/HEAD"
    mathlib_commit = head.read_text().strip() if head.exists() else None
    if mathlib_commit is not None and mathlib_commit.startswith("ref: "):
        ref = mathlib / ".git" / mathlib_commit[5:]
        mathlib_commit = ref.read_text().strip() if ref.exists() else None
    manifest = mathlib / "lake-manifest.json"
    receipt = {
        "scope": "Original inequality transfer lemmas only; upstream number-field theorem is a hypothesis.",
        "toolchain": args.toolchain,
        "mathlib_commit": mathlib_commit,
        "mathlib_lake_manifest_sha256": sha256(manifest) if manifest.exists() else None,
        "source_sha256": sha256(source),
        "exit_code": returncode,
        "axiom_lines": [line for line in log.splitlines() if "depends on axioms:" in line],
        "not_verified": ["Alpoge original proof closure", "number-field adapter", "complete decision algorithm"],
    }
    (here / "extension_verification.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(log)
    print(json.dumps(receipt, indent=2))
    raise SystemExit(returncode)


if __name__ == "__main__":
    main()
