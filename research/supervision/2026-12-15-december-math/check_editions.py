"""Replay the four pinned finite computations. Does not verify the proofs."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
DECISION = json.loads((HERE / "decisions.json").read_text(encoding="utf-8"))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def verify():
    keys = [x["id"] for x in DECISION["articles"]]
    require(sorted(keys) == ["clocks", "powers", "serre", "spectrum"], "edition list")
    for article in DECISION["articles"]:
        key = article["id"]
        package = HERE / key
        expected = {key + ".tex", key + ".pdf", "verify.py", "refs.bib", "expected.txt"}
        require({key + "/" + item for item in expected} == set(article["sha256"]), key)
        sums = {}
        for line in (package / "SHA256SUMS").read_text(encoding="ascii").splitlines():
            digest, name = line.split("  ")
            require(name in expected and name not in sums, name)
            sums[name] = digest
        require(set(sums) == expected, key)
        for name in sorted(expected):
            digest = hashlib.sha256((package / name).read_bytes()).hexdigest()
            require(digest == article["sha256"][key + "/" + name] == sums[name], key + "/" + name)
        admission = json.loads((HERE / "admission" / (key + ".json")).read_text(encoding="utf-8"))
        require(admission["paper_key"] == key and admission["main_claim"], key)
        with tempfile.TemporaryDirectory() as workdir:
            result = subprocess.run(
                [sys.executable, "-I", "-S", "-B", str(package / "verify.py")],
                cwd=workdir, check=True, stdout=subprocess.PIPE, timeout=45,
            )
        require(result.stdout.replace(b"\r\n", b"\n") == (package / "expected.txt").read_bytes(),
                key + " output changed")
        print(key, "5 file hashes and finite replay passed")
    print("Source", DECISION["source_commit"])


if __name__ == "__main__":
    verify()
