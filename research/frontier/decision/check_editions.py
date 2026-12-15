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


def evidence(edition, rows, required):
    text = (root / edition / "Evidence.md").read_text(encoding="utf-8")
    names = set()
    for block in text.split("\n### ")[1:]:
        name, _, rest = block.partition("\n")
        statement = rest.split("```lean\n", 1)[1].split("\n```", 1)[0]
        require(name in rows and name not in names, f"Unexpected evidence row {name}")
        require(rows[name]["statement"] == statement, f"Check printed type of {name}")
        expected = ", ".join(rows[name]["axioms"])
        require("The recorded axioms are " + expected + "." in rest, f"Check axioms of {name}")
        names.add(name)
    require({"FixedQuery." + n for n in required} <= names, f"Missing statements in {edition}")
    if edition != "v7":
        prefix = "OAI/NumberTheory/SingleFold/"
        manifest = json.loads((root / "lean/vendor/manifest.json").read_text(encoding="utf-8"))
        for file in ("Model.lean", "Main.lean"):
            record = manifest["files"][prefix + file]
            require(record["source_sha256"] in text and record["port_sha256"] in text,
                    f"Check source attribution for {file}")
            body = (root / "lean" / prefix / file).read_text(encoding="utf-8")
            require(body[body.index("namespace OAI"):].strip() in text, f"Check extract of {file}")
    print(f"{edition} matched {len(names)} printed Lean statements and axiom lists.")


def appendix(edition):
    src = (root / edition / f"fixed-query-{edition}.tex").read_text(encoding="utf-8")
    _, code, transcript = src.split("Appendix B.")[1].split(r"\begin{verbatim}")
    for text, file in [(code, "table_excerpt.py"), (transcript, "expected.txt")]:
        original = (root / edition / file).read_text(encoding="utf-8").strip()
        printed = text.split(r"\end{verbatim}")[0].strip()
        if file.endswith(".txt"):
            original, printed = original.split(), printed.split()
        require(original == printed, f"Appendix changed for {file}")


def check():
    for path in (root / "one-entry-decision.json", root / "entry-v2/decision.json",
                 root / "v7/decision.json", root / "entry-v3/decision.json", root / "v8/decision.json"):
        files = json.loads(path.read_text(encoding="utf-8"))["sha256"]
        for name, expected in files.items():
            # Historical project snapshots have their own immutable release commits.
            if not name.startswith("lean/"):
                require(digest(path.parent / name) == expected, f"Changed release file {path.parent / name}")
    require(digest(root / "entry-v2/Article.lean") == digest(root / "lean/FixedQuery/Article.lean"),
            "The original combined theorem changed")
    for edition in ("v7", "v8"):
        for name in ("verify.py", "table_excerpt.py", "expected.txt", "edge_cases.py", "source-map.json"):
            require(digest(root / "v6" / name) == digest(root / edition / name), f"Changed control {name}")
        appendix(edition)
    registry = json.loads((root / "lean/theorems.json").read_text(encoding="utf-8"))
    rows = {r["name"]: r for r in registry["theorems"]}
    evidence("v7", rows, ["Front.every_fixed_query", "Wiring.marker", "Tape.arbitrary_cost",
                          "classification", "Jump.second_jump", "Direct.uniform_spectrum"])
    evidence("entry-v3", rows, ["Direct.article_fibers", "Direct.matrix_re", "Direct.uniform_spectrum",
                                "Direct.sparse_spectrum", "Direct.finite_counts"])
    evidence("v8", rows, ["Front.every_fixed_query", "Wiring.marker_exact", "Tarski.compiler_domains",
                          "Tarski.truth_degree", "Tarski.positive_degree", "Tarski.positive_complete",
                          "Tarski.table_hardness", "AllTargets.uniform_long", "Promise.halting"])
    print("Release digests, controls and printed appendices agree.")


if __name__ == "__main__":
    check()
