#!/usr/bin/env python3
"""Rerun the preserved exploratory probes in a separate output directory.

The original scripts and JSON files stay unchanged. Only the original
absolute scratch-file literals are redirected in memory. This utility
does not provide a global optimizer or an independent certificate.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import platform
import shutil


HERE = Path(__file__).resolve().parent
ORIGINAL = "/workspace/scratch/ec5bde2533fa/audit-tensor/probe"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--kind", choices=("random", "structured", "both"), default="both")
    args = parser.parse_args()
    output = args.output.resolve()
    if output.exists() and any(output.iterdir()):
        raise SystemExit(f"Output must be new or empty: {output}")
    output.mkdir(parents=True, exist_ok=True)
    import numpy as np

    for name in ("probe.py", "structured.py"):
        shutil.copyfile(HERE / name, output / name)
    metadata = {
        "started_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "python": platform.python_version(),
        "numpy": np.__version__,
        "kind": args.kind,
        "global_optimality_certificate": False,
        "script_change": "Original absolute file paths redirected in memory only.",
    }
    (output / "rerun.json").write_text(json.dumps(metadata, indent=2) + "\n")
    scripts = {"random": ("probe.py",), "structured": ("structured.py",),
               "both": ("probe.py", "structured.py")}[args.kind]
    for name in scripts:
        script = (HERE / name).read_text()
        for filename in ("probe.py", "candidate.npz", "results.json", "structured-results.json"):
            script = script.replace(repr(ORIGINAL + "/" + filename), repr(str(output / filename)))
        exec(compile(script, str(HERE / name), "exec"),
             {"__name__": "__main__", "__file__": str(HERE / name)})
    metadata["finished_utc"] = datetime.now(timezone.utc).isoformat(timespec="seconds")
    (output / "rerun.json").write_text(json.dumps(metadata, indent=2) + "\n")


if __name__ == "__main__":
    main()
