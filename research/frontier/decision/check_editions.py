"""Cross-check approved local edition bytes, printed evidence and preserved controls."""
from hashlib import sha256
import json
from pathlib import Path

root = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def check():
    for path in (root / "one-entry-decision.json", root / "entry-v2/decision.json"):
        files = json.loads(path.read_text(encoding="utf-8"))["sha256"]
        for name, expected in files.items():
            # The first release's Lean project has its own fixed snapshot.
            # The development umbrella has since gained additional modules.
            if name.startswith("lean/"):
                continue
            require(digest(path.parent / name) == expected, f"Changed release file {name}")
    for name in ("verify.py", "table_excerpt.py", "expected.txt", "edge_cases.py", "source-map.json"):
        require(digest(root / "v6" / name) == digest(root / "v7" / name), f"Changed control {name}")
    src = (root / "v7/fixed-query-v7.tex").read_text(encoding="utf-8")
    _, code, transcript = src.split("Appendix B.")[1].split(r"\begin{verbatim}")
    for text, file in [(code, "table_excerpt.py"), (transcript, "expected.txt")]:
        original = (root / "v7" / file).read_text(encoding="utf-8").strip()
        printed = text.split(r"\end{verbatim}")[0].strip()
        if file.endswith(".txt"):
            original, printed = original.split(), printed.split()
        require(original == printed, f"Appendix changed for {file}")
    evidence = (root / "v7/Evidence.md").read_text(encoding="utf-8")
    registry = json.loads((root / "lean/theorems.json").read_text(encoding="utf-8"))
    rows = {r["name"]: r for r in registry["theorems"]}
    names = set()
    for block in evidence.split("\n### ")[1:]:
        name, _, rest = block.partition("\n")
        statement = rest.split("```lean\n", 1)[1].split("\n```", 1)[0]
        require(rows[name]["statement"] == statement, f"Check printed type of {name}")
        require("The recorded axioms are " + ", ".join(rows[name]["axioms"]) + "." in rest,
                f"Check printed axioms of {name}")
        names.add(name)
    required = {"FixedQuery." + n for n in ("Front.every_fixed_query", "Wiring.marker",
                "Tape.arbitrary_cost", "classification", "Jump.second_jump", "Direct.uniform_spectrum")}
    require(required <= names, "Missing a central statement from the edition evidence")
    print(f"Matched {len(names)} printed types and axiom lists, preserved controls and article bytes.")


if __name__ == "__main__":
    check()
