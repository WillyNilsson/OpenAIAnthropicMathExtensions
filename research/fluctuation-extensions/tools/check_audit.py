#!/usr/bin/env python3
"""Check every declared Lean claim against its printed recursive axiom audit."""
import json
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
claims = json.loads((root / "claims.json").read_text())
expected = {name for claim in claims["claims"] if claim["status"] == "lean_verified"
            for name in claim["declarations"]}
text = Path(sys.argv[1]).read_text()
seen = {}
for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", text):
    dependencies = {x.strip() for x in axioms.split(",") if x.strip()}
    unexpected = dependencies - {"propext", "Classical.choice", "Quot.sound"}
    if unexpected:
        raise SystemExit(f"Unexpected axioms for {name}: {sorted(unexpected)}")
    seen[name] = sorted(dependencies)
if set(seen) != expected:
    raise SystemExit(f"Audit declarations mismatch: missing={expected-set(seen)}, extra={set(seen)-expected}")
print(json.dumps({"status": "pass", "theorems": seen}, indent=2))
