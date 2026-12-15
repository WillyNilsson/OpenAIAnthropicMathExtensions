"""Check the files named in the second-edition record and replay the examples."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
DECISIONS = json.loads((ROOT / "decisions.json").read_text(encoding="utf-8"))
ORIGINAL = json.loads((ROOT.parent / "receipts.json").read_text(encoding="utf-8"))


def require(value, message):
    if not value:
        raise ValueError(message)


def verify():
    by_id = {a["id"]: a for a in DECISIONS["articles"]}
    require(len(by_id) == len(DECISIONS["articles"]) == 4, "edition count")
    require(by_id.keys() == ORIGINAL.keys(), "edition keys")
    for key, article in by_id.items():
        package = ROOT / key
        require(article["title"] == ORIGINAL[key]["title"], key + " title changed")
        require(article["revises"] == ORIGINAL[key]["edition_id"], key + " version mismatch")
        expected = {key + "-v2.tex", key + "-v2.pdf", "verify.py", "refs.bib", "expected.txt"}
        checks = [line.split("  ") for line in (package / "SHA256SUMS").read_text().splitlines()]
        require(len(checks) == 5 and {f for _, f in checks} == expected, key + " manifest")
        for digest, name in checks:
            actual = sha256((package / name).read_bytes()).hexdigest()
            require(digest == article["sha256"]["v2/" + key + "/" + name] == actual, name)
        with tempfile.TemporaryDirectory() as workdir:
            data = subprocess.check_output(
                [sys.executable, "-I", "-S", "-B", str(package / "verify.py")],
                cwd=workdir, timeout=45,
            )
        require(data.replace(b"\r\n", b"\n") == (package / "expected.txt").read_bytes(),
                key + " output changed")
        print(key, "five digests and finite replay passed")
    print("Source", DECISIONS["source_commit"])


if __name__ == "__main__":
    verify()
