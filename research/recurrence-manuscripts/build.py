"""Rebuild or check the three stand-alone articles with TeX Live and Poppler."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
PAPERS = ("hidden-indices", "shrinking-rotations", "recurrence-ranges")


def pdf_text(file):
    return subprocess.check_output(["pdftotext", "-layout", str(file), "-"])


def build(key, check):
    paper = ROOT / key
    with tempfile.TemporaryDirectory() as output:
        env = dict(os.environ, SOURCE_DATE_EPOCH="1797552000", FORCE_SOURCE_DATE="1")
        for _ in range(2):
            subprocess.run(
                ["pdflatex", "-no-shell-escape", "-interaction=batchmode",
                 "-halt-on-error", "-output-directory=" + output, "manuscript.tex"],
                cwd=paper, env=env, check=True,
            )
        log = (Path(output) / "manuscript.log").read_text(errors="replace")
        for error in ("Overfull", "undefined references", "undefined citations"):
            if error in log:
                raise RuntimeError(f"{key} — {error}")
        document = Path(output) / "manuscript.pdf"
        if check:
            if pdf_text(document) != pdf_text(paper / document.name):
                raise RuntimeError(f"{key} differs from the checked-in PDF on this TeX system")
        else:
            shutil.copyfile(document, paper / document.name)
        print(f"{key} OK")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare typeset text without writing PDFs")
    options = parser.parse_args()
    for name in PAPERS:
        build(name, options.check)
