"""Create a reviewable module-visibility port; do not rewrite proof bodies."""
import json
import pathlib
import re

root = pathlib.Path(__file__).resolve().parent / "source"
changes = []
for path in sorted(root.glob("*.lean")) + sorted((root / "Twin").glob("*.lean")):
    text = path.read_text()
    if re.search(r"(?m)^module\s*$", text):
        continue
    new = "module\n\n" + re.sub(r"(?m)^import ", "public import ", text)
    if "noncomputable section" in new:
        new = new.replace("noncomputable section", "@[expose] public noncomputable section", 1)
    else:
        lines = new.splitlines(keepends=True)
        last_import = max(i for i, line in enumerate(lines) if line.startswith("public import "))
        lines.insert(last_import + 1, "\n@[expose] public section\n")
        new = "".join(lines)
    path.write_text(new)
    changes.append(str(path.relative_to(root)))
print(json.dumps({"migrated_files": changes, "count": len(changes)}, indent=2))
