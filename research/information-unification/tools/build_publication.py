#!/usr/bin/env python3
"""Build the research PDFs from their version-controlled Markdown/TeX sources.

Requires Pandoc, Tectonic (or XeLaTeX), DejaVu Serif and the standard LaTeX
packages named in the templates. Tectonic may download its pinned TeX bundle
on first use. This script does not publish any files.
"""
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
PUB = ROOT / "publication"
BUILD = PUB / "build"


def convert(source: str, target: str, first_heading: str | None,
            promote: bool, tag_prefix: str = "") -> None:
    text = (ROOT / source).read_text()
    if first_heading is None:
        text = text.split("\n", 1)[1]
    else:
        text = text[text.index(first_heading):]
    # Section numbers come from LaTeX; original theorem/equation numbers remain.
    text = re.sub(r"^(#{2,6})\s+\d+(?:\.\d+)*\.?\s+", r"\1 ", text,
                  flags=re.MULTILINE)
    if promote:
        text = re.sub(r"^(#{2,6})", lambda m: m.group(1)[1:], text,
                      flags=re.MULTILINE)
    text = text.replace("∎", r"$\square$")
    if tag_prefix:
        tags = set(re.findall(r"\\tag\{(\d+)\}", text))
        text = re.sub(r"\\tag\{(\d+)\}",
                      lambda m: "\\tag{" + tag_prefix + m.group(1) + "}", text)
        text = re.sub(r"\((\d+)\)",
                      lambda m: ("(" + tag_prefix + m.group(1) + ")"
                                 if m.group(1) in tags else m.group(0)), text)
    proc = subprocess.run(
        ["pandoc", "--from=markdown+tex_math_dollars+tex_math_single_backslash+raw_tex", "--to=latex",
         "--no-highlight", "--wrap=none"], input=text, text=True,
        capture_output=True, check=True)
    latex = proc.stdout.replace(r"\begin{verbatim}",
                               r"\begin{Verbatim}[breaklines=true,fontsize=\small]")
    latex = latex.replace(r"\end{verbatim}", r"\end{Verbatim}")
    # Let long source filenames and Lean declaration names wrap at safe points.
    latex = re.sub(r"\\texttt\{([^{}]*)\}",
                   lambda m: "\\nolinkurl{" + m.group(1).replace(r"\_", "_") + "}",
                   latex)
    (PUB / target).write_text(latex)


def build(tex: str, pdf: str) -> None:
    BUILD.mkdir(exist_ok=True)
    if shutil.which("tectonic"):
        commands = [["tectonic", "-X", "compile", tex,
                     "--outdir", str(BUILD), "--keep-logs"]]
    else:
        commands = [["xelatex", "-interaction=nonstopmode", "-halt-on-error",
                     f"-output-directory={BUILD}", tex]] * 2
    output = []
    for command in commands:
        result = subprocess.run(
            command, cwd=PUB,
            capture_output=True, text=True)
        output.append(result.stdout + result.stderr)
        (BUILD / (Path(tex).stem + ".build.log")).write_text("\n".join(output))
        if result.returncode:
            print((result.stdout + result.stderr)[-10000:])
            raise SystemExit(result.returncode)
    shutil.copyfile(BUILD / Path(tex).with_suffix(".pdf").name, PUB / pdf)
    print(f"Built {pdf}")


def main() -> None:
    convert("MAIN_RESULT.md", "physical-body.tex", "## 1. Main statement", True)
    convert("FINITE_SAMPLE.md", "finite-copy-body.tex", "## The question", False)
    convert("FRONTIER_EXPLORATION.md", "frontier-body.tex", "## 1. The frontier", False)
    convert("FRONTIER_DIMENSION_THREE.md", "frontier-three-body.tex", None, False)
    convert("FRONTIER_DIMENSION_TWO.md", "frontier-two-body.tex", None, False, "E")
    convert("UNIFIED_ARGUMENT.md", "unified-body.tex", None, True)
    build("physical.tex", "Physical_Information_Resources.pdf")
    if (PUB / "capacity.tex").exists():
        build("capacity.tex", "Fixed_Capacity_Renyi_Envelopes.pdf")
    build("unified.tex", "Information_Budgets.pdf")


if __name__ == "__main__":
    main()
