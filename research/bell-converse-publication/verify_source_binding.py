"""Bind the recovered Bell proof archive to its immutable public Git source.

This verifies source identity and recorded audit consistency. It does not run
Lean or manufacture a new proof-replay receipt. Hosted replay is recorded
separately. Run from any directory inside the repository.
"""

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[2]
SOURCE = "7e0b199527c5195601f765d355ff02ea159f1349"
BASE = "5e3d3870e17c5ede1f4ab29a64a677d5d8cf2d0f"
PACKET = "research/bell-strong-converse"
ARCHIVE = PACKET + "/verification"
URL = "https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def blob(path, commit=SOURCE):
    return git("show", f"{commit}:{path}")


def read_json(path, commit=SOURCE):
    return json.loads(blob(path, commit))


def digest(data):
    return hashlib.sha256(data).hexdigest()


def audit(path, commit=SOURCE):
    rows = {}
    totals = []
    for line in blob(path, commit).decode().splitlines():
        if line.startswith("AUDIT "):
            row = json.loads(line[6:])
            require(row["name"] not in rows, "Duplicate audit declaration")
            require(set(row["axioms"]) <= ALLOWED, "Nonstandard axiom")
            rows[row["name"]] = row
        elif line.startswith("TOTAL "):
            totals.append(int(line[6:]))
        else:
            require(not line.strip(), "Unexpected audit output")
    require(totals == [len(rows)], "Audit count does not match records")
    return rows


def verify(check_worktree=False):
    original = read_json(ARCHIVE + "/ROOT_VERIFICATION.json")
    checked = read_json(ARCHIVE + "/root_lean_inputs.json")
    inputs = checked["inputs"]
    require(len(inputs) == 134, "Expected the recovered 134-input root")
    for path, expected in inputs.items():
        require(digest(blob(path)) == expected, f"Proof input mismatch: {path}")
    aggregate = digest("\n".join(f"{p}={h}" for p, h in sorted(inputs.items())).encode())
    require(aggregate == original["proof_inputs_aggregate_sha256"], "Input aggregate mismatch")
    for name, expected in original["file_sha256"].items():
        require(digest(blob(ARCHIVE + "/" + name)) == expected, f"Archived log mismatch: {name}")
    require(digest(blob(PACKET + "/release-gates.json")) == original["release_gates_sha256"],
            "Release-gate receipt mismatch")

    frozen = read_json(PACKET + "/proof-freeze.json")
    names = set()
    for module in frozen["modules"]:
        require(digest(blob(module["path"])) == module["sha256"], "Module freeze mismatch")
        names.update(module["theorems"])
    require(len(frozen["modules"]) == 6 and len(names) == 98, "Six-module inventory mismatch")

    rows = audit(ARCHIVE + "/root_axiom_audit.txt")
    earlier = audit("research/bell-asymptotic-bridge/verification/root_axiom_audit.txt", BASE)
    require(len(rows) == 1676 and len(earlier) == 1578, "Root declaration count mismatch")
    require(all(rows.get(name) == row for name, row in earlier.items()), "Prior theorem changed")
    require(set(rows) - set(earlier) == names, "Added declarations differ from freeze")
    require(len({row["module"] for row in rows.values()}) == 129, "Root module count mismatch")
    printed = read_json(PACKET + "/compiled-statements.json")["theorems"]
    printed_rows = printed.values() if isinstance(printed, dict) else printed
    require({row["name"]: row for row in printed_rows} == {name: rows[name] for name in names},
            "Focused compiled statements differ from root audit")

    required = {
        "notes/bell-formation.tex": original["manuscript_source_sha256"]["bell-formation"],
        "papers/bell-formation.pdf": original["pdf_sha256"]["bell-formation"],
        "papers/bell-formation.tex": original["assembled_source_sha256"]["bell-formation"],
    }
    for path, expected in required.items():
        require(digest(blob(path)) == expected, f"Manuscript mismatch: {path}")
    for path in ["papers/bell-formation.json", "papers/bell-formation.bib", "papers/manifest.json",
                 "research/registry.json", "research/formalization.json", "docs/theorems.md",
                 "reviews/bell-formation.md", ARCHIVE + "/ROOT_VERIFICATION.json",
                 ARCHIVE + "/root_lean_inputs.json", PACKET + "/proof-freeze.json"]:
        required[path] = digest(blob(path))
    if check_worktree:
        for path, expected in {**inputs, **required}.items():
            require(digest((ROOT / path).read_bytes()) == expected, f"Working copy differs: {path}")

    return {
        "schema": 1,
        "observed_utc": datetime.now(timezone.utc).isoformat(timespec="seconds").replace("+00:00", "Z"),
        "status": "passed",
        "scientific_source_commit": SOURCE,
        "scientific_source_tree": git("rev-parse", SOURCE + "^{tree}").decode().strip(),
        "source_url": URL + "/tree/" + SOURCE,
        "original_checked_checkout_head": original["checked_checkout_head"],
        "original_receipt": ARCHIVE + "/ROOT_VERIFICATION.json",
        "method": "Read immutable Git blobs, compare all frozen proof and artifact SHA-256 values, and compare complete recorded audit rows with PR25.",
        "proof_input_count": len(inputs),
        "proof_inputs_aggregate_sha256": aggregate,
        "aggregate_encoding": "UTF-8 of sorted path=sha256 lines joined by LF, without a trailing LF",
        "archived_log_hashes_checked": len(original["file_sha256"]),
        "public_declarations": len(rows),
        "unchanged_baseline_declarations": len(earlier),
        "new_public_declarations": len(names),
        "root_modules": 129,
        "new_modules": 6,
        "allowed_axioms": sorted(ALLOWED),
        "working_copy_scientific_bytes_checked": check_worktree,
        "scientific_file_sha256": required,
        "qualification": "Source identity and consistency of preserved verification evidence. Original proof checks ran before the scientific commit was created. This command does not rerun Lean; a hosted clean build and replay are separate observations. Counts do not measure scientific completeness.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-worktree", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = verify(args.check_worktree)
    content = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    if args.output:
        args.output.write_text(content, encoding="utf-8")
        print(f"Verified {result['proof_input_count']} proof inputs and {result['public_declarations']} recorded declarations at {SOURCE}.")
    else:
        print(content, end="")


if __name__ == "__main__":
    main()
