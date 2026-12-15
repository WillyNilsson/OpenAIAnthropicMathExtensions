#!/usr/bin/env python3
"""Development-only compilation against the preserved round-two build.

This is not release verification. The final clean verifier rebuilds every
local source and audits/replays the combined imported closure separately.
"""
from pathlib import Path
import os
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
WORKSPACE = ROOT.parent
BASE = WORKSPACE / "repetition-round2-verified/source/.lake/build/lib/lean"
OUTPUT = WORKSPACE / "repetition-round3-dev"
PACKAGES = ROOT / ".lake/packages"

def main():
    OUTPUT.mkdir(exist_ok=True)
    # Lean chooses one root for the whole Extensions package. Populate that
    # root with read-only links to preserved imports before adding new outputs.
    for existing in BASE.rglob("*"):
        if existing.is_file():
            target = OUTPUT / existing.relative_to(BASE)
            if not target.exists():
                target.parent.mkdir(parents=True, exist_ok=True)
                try:
                    target.symlink_to(existing)
                except FileExistsError:
                    pass
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, [OUTPUT, BASE, *sorted(PACKAGES.glob("*/.lake/build/lib/lean"))]))
    env["LEAN_NUM_THREADS"] = "2"
    for arg in sys.argv[1:]:
        source = Path(arg)
        if not source.is_absolute():
            source = ROOT / source
        if source.parent.name != "Extensions" or source.suffix != ".lean":
            raise SystemExit("Expected an Extensions/*.lean source file")
        dest = OUTPUT / "Extensions" / (source.stem + ".olean")
        dest.parent.mkdir(exist_ok=True)
        for old in dest.parent.glob(source.stem + ".*"):
            if old.is_symlink():
                old.unlink()
        result = subprocess.run(["lean", "-DautoImplicit=false", "-DwarningAsError=true",
                                 "-o", str(dest), str(source)], cwd=ROOT, env=env)
        if result.returncode:
            raise SystemExit(result.returncode)

if __name__ == "__main__":
    main()
