#!/usr/bin/env python3
"""Run the package's independent numerical diagnostics and record inputs.

This command verifies numeric identities and explicit constructions, not the
truth of all the written research claims. Lean verification is a separate gate.
"""

from __future__ import annotations

import hashlib
import importlib.metadata
import json
from pathlib import Path
import subprocess
import sys


def main() -> None:
    root = Path(__file__).resolve().parents[1]
    results = root / "results"
    results.mkdir(exist_ok=True)
    diagnostics = [
        ("verify_spectral_free.py", "spectral_free.json", True),
        ("verify_large_systems.py", "large_systems.json", False),
        ("verify_seven_site.py", "seven_site.json", False),
        ("operational.py", "operational.json", False),
    ]
    checked = []
    for script, output, from_stdout in diagnostics:
        p = subprocess.run([sys.executable, str(root / "diagnostics" / script)],
                           cwd=root, check=True, text=True, capture_output=True)
        if from_stdout:
            data = json.loads(p.stdout)
            (results / output).write_text(json.dumps(data, indent=2, allow_nan=False) + "\n")
        else:
            data = json.loads((results / output).read_text())
        assert data
        checked.append({"script": script, "output": output, "exit_code": p.returncode})
        print(f"PASS {script}", flush=True)
    inputs = {}
    for path in sorted(root.rglob("*")):
        if not path.is_file() or path.is_symlink():
            continue
        relative = path.relative_to(root)
        if any(part in {".lake", "results", "__pycache__", "figures"} for part in relative.parts):
            continue
        if path.suffix not in {".py", ".md", ".lean", ".toml", ".json", ".txt"} and path.name != "lean-toolchain":
            continue
        inputs[str(relative)] = hashlib.sha256(path.read_bytes()).hexdigest()
    manifest = {
        "scope": "All four numerical diagnostic commands exited successfully. These checks are not proofs.",
        "python": sys.version.split()[0],
        "dependencies": {name: importlib.metadata.version(name) for name in ("numpy", "scipy", "mpmath")},
        "commands": checked,
        "inputs_sha256": inputs,
    }
    (results / "numerical-verification.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print("Recorded numerical-verification.json")


if __name__ == "__main__":
    main()
