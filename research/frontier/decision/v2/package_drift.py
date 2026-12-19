"""Isolate only the source and build metadata required for Theorem 1.3."""
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
import hashlib
import io
import json
import sys

here = Path(__file__).resolve().parent
lean = here.parent / "lean"
root = "FixedQuery.DriftSyntax"
todo, modules = [root], set()
while todo:
    m = todo.pop()
    if m in modules:
        continue
    modules.add(m)
    path = lean / (m.replace(".", "/") + ".lean")
    todo.extend(line.split()[1] for line in path.read_text().splitlines()
                if line.startswith("import FixedQuery."))
files = sorted(m.replace(".", "/") + ".lean" for m in modules)
files += ["lakefile.toml", "lake-manifest.json", "lean-toolchain"]
data = {name: (lean / name).read_bytes() for name in files}
for name, contents in data.items():
    expected = json.loads((lean / "theorems.json").read_text())["files"][name]
    if hashlib.sha256(contents).hexdigest() != expected:
        raise SystemExit(f"Unregistered change to {name}")
# The eight-module deposit predates the separate single-fold library.
# Verify the live manifest above, then remove only that exact trailing
# stanza. The original Lake configuration and submitted ZIP are pinned.
single_fold = b'\n[[lean_lib]]\nname = "OAI"\nglobs = ["OAI.NumberTheory.SingleFold.+"]\n'
data["lakefile.toml"] = data["lakefile.toml"].removesuffix(single_fold)
if hashlib.sha256(data["lakefile.toml"]).hexdigest() != (
        "0028aed35409de6ebc508e0cc3c2c80ec1574c19b0738462977909730f3ef001"):
    raise SystemExit("Changed build configuration for the original drift project")
data["FixedQuery.lean"] = f"import {root}\n".encode()
data["README.md"] = b"""# Positive existential multiplication from polynomial drift

Theorem 1.3 of https://certxiv.org/abs/certxiv:2612.00110v2
Willy Nilsson directed the research. ChatGPT and Codex developed the mathematical argument and wrote the Lean proof.
The original mathematical sources are released under CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
External packages retain their own licences. No dependency sources or binaries are included.

These eight modules are the complete local dependency closure of FixedQuery.DriftSyntax from
https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/tree/1ec0c80cdc42fffadf1c0bb5650310b7b11b6daf/research/frontier/decision/lean
The umbrella imports this theorem alone. The paper's other claims lie outside this deposit.

Run lake exe cache get, lake build and lake env leanchecker --fresh -v FixedQuery
with the pinned Lean 4.33.1 toolchain and Mathlib dependency.

* FixedQuery.DriftSyntax.polynomial_multiplication
* FixedQuery.DriftSyntax.concrete_multiplication

The first theorem constructs a finite positive existential formula in a deep syntax, with a proof of
its semantics for every triple of natural numbers. The second explicitly treats n times B^n plus n.
"""
out = io.BytesIO()
with ZipFile(out, "w") as archive:
    for name in sorted(data):
        info = ZipInfo(name, (2026, 12, 15, 0, 0, 0))
        info.external_attr = 0o100644 << 16
        archive.writestr(info, data[name], compress_type=ZIP_DEFLATED)
target = here / "polynomial-drift-lean.zip"
submitted = json.loads((here / "software-record.json").read_text())["submitted_sha256"]
if sys.argv[1:] == ["--write"]:
    # Preserve the deposited bytes even on platforms with different zlib builds.
    if hashlib.sha256(out.getvalue()).hexdigest() != submitted:
        raise SystemExit("Repacked bytes differ from the original deposit")
    target.write_bytes(out.getvalue())
if hashlib.sha256(target.read_bytes()).hexdigest() != submitted:
    raise SystemExit("Archive digest differs from the original deposit")
with ZipFile(target) as archived:
    if sorted(archived.namelist()) != sorted(data) or any(
            archived.read(item) != payload for item, payload in data.items()):
        raise SystemExit("Incorrect project archive contents")
print(len(modules), "Lean modules in the theorem-specific dependency closure")
print(hashlib.sha256(target.read_bytes()).hexdigest(), target.name)
