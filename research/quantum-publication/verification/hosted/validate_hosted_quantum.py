#!/usr/bin/env python3
"""Read-only validation of PR 13's downloaded GitHub Actions evidence.

Uses only Python's standard library and read-only Git commands. It never extracts
or executes ZIP members. Missing artifacts produce exit code 3 and NO result file.
A passed report validates artifact contents and matching source bytes; it does not
query GitHub's job conclusion or replace Lean/kernel verification.
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import tomllib
import zipfile

WORK = Path(__file__).resolve().parent
PUBLISHED_HEAD = "e5d28963183ce2db12eafaf179a8df3d86e2edbe"
SOURCE_EDITION = "261f64057819bb15c78ffe793f507b63020cd4fb"
RUN_ID, JOB_ID = 49302896942, 151699822757
PAPERS = ("repetition", "bell-formation", "ppt-distillation")
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
EXPECTED_TOTAL = 964
MAX_MEMBER = 64 * 1024 * 1024
MAX_TOTAL = 512 * 1024 * 1024
SHA40 = re.compile(r"[0-9a-f]{40}")
SHA64 = re.compile(r"[0-9a-f]{64}")
ANSI = re.compile(r"\x1b\[[0-?]*[ -/]*[@-~]")
FORMAL_REQUIRED = (
    "audit.log", "kernel.log", "compile.log", "default-check.log",
    "toolchain.txt", "lean-input.json", "evidence.json", "numbers.json",
    *(f"claim-maps/{paper}.json" for paper in PAPERS),
)


class InvalidEvidence(ValueError):
    pass


def require(condition: bool, message: str) -> None:
    if not condition:
        raise InvalidEvidence(message)


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def unique_pairs(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"Duplicate JSON key: {key!r}")
        result[key] = value
    return result


def json_bytes(data: bytes):
    def bad_constant(value):
        raise InvalidEvidence(f"Non-finite JSON number: {value}")
    return json.loads(data.decode("utf-8-sig"), object_pairs_hook=unique_pairs,
                      parse_constant=bad_constant)


def difference(a, b, path="$") -> str:
    if type(a) is not type(b):
        return f"{path}: types {type(a).__name__} != {type(b).__name__}"
    if isinstance(a, dict):
        if set(a) != set(b):
            return f"{path}: missing={sorted(set(b)-set(a))[:8]}, extra={sorted(set(a)-set(b))[:8]}"
        for key in a:
            diff = difference(a[key], b[key], path + "." + str(key))
            if diff:
                return diff
    elif isinstance(a, list):
        if len(a) != len(b):
            return f"{path}: lengths {len(a)} != {len(b)}"
        for index, (left, right) in enumerate(zip(a, b)):
            diff = difference(left, right, f"{path}[{index}]")
            if diff:
                return diff
    elif a != b:
        return f"{path}: values differ ({str(a)[:160]!r} != {str(b)[:160]!r})"
    return ""


def same(actual, expected, label: str) -> None:
    diff = difference(actual, expected)
    require(not diff, f"{label}: {diff}")


def safe_relative(name: str) -> None:
    require(isinstance(name, str) and name and not any(ord(c) < 32 for c in name),
            f"Invalid archive/path name: {name!r}")
    require("\\" not in name and ":" not in name and not name.startswith("/"),
            f"Non-relative POSIX path: {name!r}")
    parts = name.rstrip("/").split("/")
    require(all(p not in ("", ".", "..") for p in parts), f"Unsafe path components: {name!r}")
    require(PurePosixPath(name).as_posix() == name.rstrip("/"), f"Noncanonical path: {name!r}")


class SafeArchive:
    def __init__(self, path: Path, required: tuple[str, ...]):
        self.path = path
        require(path.stat().st_size <= MAX_TOTAL, f"Archive is unexpectedly large: {path}")
        self.archive = zipfile.ZipFile(path)
        self.read_records = {}
        try:
            infos = self.archive.infolist()
            require(len(infos) <= 4096, f"Too many entries in {path.name}")
            self.entries = {}
            total = 0
            for info in infos:
                require(info.filename == info.orig_filename, "ZIP filename contains a NUL or truncation")
                safe_relative(info.filename)
                name = info.filename.rstrip("/")
                require(name not in self.entries, f"Duplicate ZIP member: {name}")
                require(not (info.flag_bits & 1), f"Encrypted ZIP member: {name}")
                mode = stat.S_IFMT(info.external_attr >> 16)
                require(mode in (0, stat.S_IFREG, stat.S_IFDIR), f"Non-regular ZIP member: {name}")
                require(info.file_size <= MAX_MEMBER, f"Oversized ZIP member: {name}")
                require(info.file_size == 0 or info.compress_size > 0, f"Invalid compressed size: {name}")
                require(info.file_size <= max(1, info.compress_size) * 2500,
                        f"Excessive ZIP compression ratio: {name}")
                total += info.file_size
                require(total <= MAX_TOTAL, "Excessive total uncompressed ZIP size")
                self.entries[name] = info
            choices = [p for p in ("", "build/") if all(p + n in self.entries for n in required)]
            require(len(choices) == 1,
                    f"Expected entries not found unambiguously in {path.name}: {list(required)}")
            self.prefix = choices[0]
            self.total_uncompressed = total
        except Exception:
            self.archive.close()
            raise

    def read(self, name: str) -> bytes:
        safe_relative(name)
        key = self.prefix + name
        require(key in self.entries and not self.entries[key].is_dir(), f"Missing file: {key}")
        with self.archive.open(self.entries[key]) as stream:
            data = stream.read(MAX_MEMBER + 1)
        require(len(data) <= MAX_MEMBER and len(data) == self.entries[key].file_size,
                f"Invalid expanded member length: {key}")
        self.read_records[key] = {"sha256": sha(data), "bytes": len(data)}
        return data

    def describe(self):
        return {"path": str(self.path), "sha256": sha(self.path.read_bytes()),
                "bytes": self.path.stat().st_size, "entry_count": len(self.entries),
                "uncompressed_bytes": self.total_uncompressed, "prefix": self.prefix,
                "checked_members": self.read_records}

    def close(self):
        self.archive.close()


def git(repo: Path, *args: str) -> bytes:
    return subprocess.check_output(["git", "-C", str(repo), *args], stderr=subprocess.PIPE)


def read_local(repo: Path, relative: str) -> bytes:
    safe_relative(relative)
    path = repo / relative
    require(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(repo),
            f"Missing or redirected local file: {relative}")
    return path.read_bytes()


def proof_stamp(repo: Path):
    names = {"Extensions.lean", "lean-toolchain", "lakefile.toml", "lake-manifest.json", "tools/Audit.lean"}
    names.update(p.relative_to(repo).as_posix() for p in (repo / "Extensions").rglob("*.lean"))
    return {name: sha(read_local(repo, name)) for name in sorted(names)}


def parse_audit(text: str, expected_modules: set[str]):
    rows, totals = {}, []
    for line in text.splitlines():
        if not line.strip():
            continue
        if line.startswith("TOTAL "):
            require(re.fullmatch(r"TOTAL [0-9]+", line) is not None, "Malformed audit total")
            totals.append(int(line[6:]))
            continue
        require(line.startswith("AUDIT ") and not totals, "Unexpected or trailing audit output")
        item = json_bytes(line[6:].encode())
        require(isinstance(item, dict) and set(item) == {"module", "name", "statement", "axioms"},
                "Unexpected theorem audit schema")
        name, axioms = item["name"], item["axioms"]
        require(isinstance(name, str) and name.startswith("Extensions.") and name not in rows,
                f"Duplicate/foreign theorem: {name!r}")
        require(isinstance(axioms, list) and all(isinstance(a, str) for a in axioms)
                and len(set(axioms)) == len(axioms) and set(axioms) <= ALLOWED_AXIOMS,
                f"Nonstandard or malformed axioms: {name}")
        require(item["module"] in expected_modules and isinstance(item["statement"], str)
                and item["statement"].strip(), f"Missing statement or wrong module: {name}")
        rows[name] = item
    same(totals, [EXPECTED_TOTAL], "Audit TOTAL")
    require(len(rows) == EXPECTED_TOTAL, "Audit declaration count disagrees with TOTAL")
    same({r["module"] for r in rows.values()}, expected_modules, "Audited modules")
    return rows


def default_replay_log(data: bytes, expected_modules: set[str]) -> str:
    # Lean 4.33.1's LeanChecker.main prints its per-module progress only
    # under -v/--verbose. The pinned CI invocation has neither flag.
    # A silent log is expected, but does not encode the process exit status.
    lines = [s.strip() for s in ANSI.sub("", data.decode("utf-8-sig")).splitlines() if s.strip()]
    if not lines:
        return "silent, as expected without -v; exit status requires hosted job success"
    same(set(lines), {"replaying " + m for m in expected_modules | {"Extensions"}},
         "Verbose default replay modules")
    return "complete verbose module list; exit status requires hosted job success"


def validate(repo: Path, formal_data, numeric_bytes: bytes, report):
    report["checks"] = []
    def passed(name, **detail):
        report["checks"].append({"check": name, "passed": True, **detail})

    head = git(repo, "rev-parse", "HEAD").decode().strip()
    same(head, PUBLISHED_HEAD, "Frozen local publication HEAD")
    inputs = proof_stamp(repo)
    notes = {p.stem: sha(read_local(repo, p.relative_to(repo).as_posix()))
             for p in sorted((repo / "notes").glob("*.tex"))}
    map_paths = {k: f"research/quantum-publication/verification/{k}_claim_map.json" for k in PAPERS}
    audit_path = "research/quantum-publication/verification/root_axiom_audit.txt"
    frozen_paths = set(inputs) | {f"notes/{k}.tex" for k in notes} | set(map_paths.values()) | {
        "research/expected.json", "research/registry.json", audit_path,
        "tools/evidence.py", "tools/lean-ci.sh", ".github/workflows/verify.yml"}
    for name in sorted(frozen_paths):
        same(sha(read_local(repo, name)), sha(git(repo, "show", f"{PUBLISHED_HEAD}:{name}")),
             f"Unchanged local committed file {name}")
    edition_paths = set(inputs) | {f"notes/{k}.tex" for k in PAPERS}
    for name in sorted(edition_paths):
        same(sha(read_local(repo, name)), sha(git(repo, "show", f"{SOURCE_EDITION}:{name}")),
             f"Source-edition file {name}")
    passed("frozen_local_sources", head=head, source_edition=SOURCE_EDITION,
           proof_inputs=len(inputs), source_edition_files=len(edition_paths))

    checked = json_bytes(formal_data["lean-input.json"])
    evidence = json_bytes(formal_data["evidence.json"])
    same(checked["inputs"], inputs, "Hosted proof-input manifest")
    same(evidence["lean"], checked, "Evidence/preparation manifest")
    same(evidence["sources"], notes, "Hosted manuscript source hashes")
    same(evidence["registry"], json_bytes(read_local(repo, "research/registry.json")), "Hosted claim registry")
    passed("hosted_source_hashes", proof_inputs=len(inputs), manuscript_sources=len(notes))

    pin = read_local(repo, "lean-toolchain").decode().strip()
    require(re.fullmatch(r"leanprover/lean4:v\d+\.\d+\.\d+", pin) is not None, "Non-release Lean pin")
    manifest = json_bytes(read_local(repo, "lake-manifest.json"))
    revisions = unique_pairs((p["name"], p["rev"]) for p in manifest["packages"])
    require(all(SHA40.fullmatch(v) for v in revisions.values()), "Unpinned package revision")
    lake = tomllib.loads(read_local(repo, "lakefile.toml").decode())
    require(lake["leanOptions"]["warningAsError"] is True
            and lake["leanOptions"]["autoImplicit"] is False, "Strict compiler options changed")
    same(evidence["toolchain"], pin, "Hosted toolchain")
    same(evidence["revisions"], revisions, "Hosted dependency revisions")
    tool_lines = [s.strip() for s in formal_data["toolchain.txt"].decode("utf-8-sig").splitlines() if s.strip()]
    require(len(tool_lines) == 2 and f"version {pin.split(':v')[1]}," in tool_lines[0],
            "Unexpected toolchain log")
    same(tool_lines[0], checked["version"], "Recorded active Lean version")
    checkout = evidence["base_commit"]
    require(isinstance(checkout, str) and SHA40.fullmatch(checkout), "Invalid hosted checkout SHA")
    same(tool_lines[1], checkout, "Hosted checkout SHA consistency")
    report["hosted_checkout_commit"] = checkout
    report["hosted_checkout_differs_from_publication_head"] = checkout != head
    passed("toolchain_and_dependencies", toolchain=pin, dependency_count=len(revisions))

    expected_modules = {p[:-5].replace("/", ".") for p in inputs if p.startswith("Extensions/") and p.endswith(".lean")}
    audit = parse_audit(formal_data["audit.log"].decode("utf-8-sig"), expected_modules)
    same(evidence["audit"], audit, "Evidence/compiled audit rows")
    same(audit, parse_audit(read_local(repo, audit_path).decode("utf-8-sig"), expected_modules),
         "All compiled theorem types and axioms against the published audit")
    passed("compiled_axiom_audit", exported_theorems=len(audit), modules=len(expected_modules),
           allowed_axioms=sorted(ALLOWED_AXIOMS))

    kernel = [s.strip() for s in ANSI.sub("", formal_data["kernel.log"].decode("utf-8-sig")).splitlines() if s.strip()]
    require(kernel and kernel[-1] == "Fresh replay passed"
            and "replaying Extensions with --fresh" in kernel, "Missing successful fresh-replay markers")
    compile_lines = [s.strip() for s in ANSI.sub("", formal_data["compile.log"].decode("utf-8-sig")).splitlines() if s.strip()]
    require(compile_lines and re.fullmatch(r"Build completed successfully \(\d+ jobs\)\.", compile_lines[-1]),
            "Missing final Lake build-success marker")
    default_log_scope = default_replay_log(formal_data["default-check.log"], expected_modules)
    for name in ("compile.log", "default-check.log", "kernel.log"):
        text = ANSI.sub("", formal_data[name].decode("utf-8-sig"))
        require(re.search(r"(?im)^(?:.*?:\d+:\d+: )?error:", text) is None, f"Error marker in {name}")
    passed("build_and_kernel_log_markers", build_final_line=compile_lines[-1],
           fresh_replay_marker=kernel[-1], default_replay_log=default_log_scope,
           default_replay_exit_status="not established by this validator; require successful hosted job")

    for key in PAPERS:
        local = json_bytes(read_local(repo, map_paths[key]))
        hosted = json_bytes(formal_data[f"claim-maps/{key}.json"])
        same(hosted["paper_key"], key, f"{key} map key")
        same(hosted["manuscript_source"], f"notes/{key}.tex", f"{key} note path")
        same(hosted["manuscript_source_sha256"], notes[key], f"{key} note SHA")
        same(local["manuscript_source_sha256"], notes[key], f"{key} published note SHA")
        same(hosted["proof_inputs"], inputs, f"{key} proof inputs")
        same(hosted["source_base_commit"], checkout, f"{key} hosted checkout")
        # Only the checkout SHA is permitted to differ. No types, axioms,
        # claims, statuses, scopes, note hashes, or proof-input hashes are ignored.
        same({k: v for k, v in hosted.items() if k != "source_base_commit"},
             {k: v for k, v in local.items() if k != "source_base_commit"},
             f"{key} exact published claim map (apart from checkout SHA)")
        declarations = [d for c in hosted["claims"] for d in c["compiled_declarations"]]
        for declaration in declarations:
            require(declaration["name"] in audit, f"Unaudited paper declaration: {declaration['name']}")
            same(declaration, audit[declaration["name"]], f"{key} compiled theorem {declaration['name']}")
        passed("exact_paper_claim_map", paper=key, claims=len(hosted["claims"]),
               compiled_declarations=len(declarations), note_sha256=notes[key],
               published_map_recorded_base=local["source_base_commit"])

    expected_bytes = read_local(repo, "research/expected.json")
    expected_numbers = json_bytes(expected_bytes)
    for label, data in (("numerical-evidence.zip", numeric_bytes), ("lean-evidence.zip", formal_data["numbers.json"])):
        same(sha(data), sha(expected_bytes), f"{label} exact numbers.json SHA")
        same(json_bytes(data), expected_numbers, f"{label} numbers.json data")
    same(evidence["diagnostics_sha256"], sha(expected_bytes), "Evidence numerical digest")
    passed("exact_numerical_replay", cases=len(expected_numbers), numbers_sha256=sha(expected_bytes))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=WORK / "public_repo")
    parser.add_argument("--lean-zip", type=Path, default=WORK / "hosted_verification/lean-evidence.zip")
    parser.add_argument("--numerical-zip", type=Path, default=WORK / "hosted_verification/numerical-evidence.zip")
    parser.add_argument("--output", type=Path, default=WORK / "hosted_verification/validation.json")
    args = parser.parse_args()
    repo, lean_path, numeric_path, output = (p.resolve() for p in (args.repo, args.lean_zip, args.numerical_zip, args.output))
    missing = [str(p) for p in (lean_path, numeric_path) if not p.is_file()]
    if missing:
        print("Awaiting artifact(s): " + ", ".join(missing) + ". No result JSON was written.", file=sys.stderr)
        return 3
    require(not output.is_relative_to(repo) and output not in (lean_path, numeric_path),
            "Result must be outside the repository and must not overwrite an artifact")
    report = {"schema": 1, "artifact_validation": "failed", "started_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
              "publication_head": PUBLISHED_HEAD, "source_edition": SOURCE_EDITION,
              "reported_github_run": RUN_ID, "reported_formal_job": JOB_ID,
              "github_job_conclusion": "not queried by this validator", "comparisons_ran": False,
              "qualification": "Read-only content comparison of downloaded artifacts, not a new Lean replay or GitHub attestation. The workflow uploads formal artifacts even after failure; the overall GitHub job conclusion must be checked separately. PDF rebuild/layout checks are outside this validator."}
    archives = []
    try:
        formal = SafeArchive(lean_path, FORMAL_REQUIRED); archives.append(formal)
        numerical = SafeArchive(numeric_path, ("numbers.json",)); archives.append(numerical)
        formal_data = {name: formal.read(name) for name in FORMAL_REQUIRED}
        numeric_bytes = numerical.read("numbers.json")
        # Do not publish even a partial result until both artifacts have been
        # safely opened and their complete expected comparison inputs read.
        report["comparisons_ran"] = True
        validate(repo, formal_data, numeric_bytes, report)
        report["artifact_validation"] = "passed"
    except (ValueError, OSError, UnicodeError, zipfile.BadZipFile, RuntimeError,
            KeyError, TypeError, RecursionError, subprocess.CalledProcessError) as exc:
        report["error"] = f"{type(exc).__name__}: {exc}"
        print(report["error"], file=sys.stderr)
    finally:
        report["artifacts"] = [a.describe() for a in archives]
        for archive in archives:
            archive.close()
    if not report["comparisons_ran"]:
        print("Expected artifact inputs were not safely available; no result JSON was written.", file=sys.stderr)
        return 2
    report["finished_utc"] = dt.datetime.now(dt.timezone.utc).isoformat()
    output.parent.mkdir(parents=True, exist_ok=True)
    temporary = output.with_name(output.name + ".tmp")
    temporary.write_text(json.dumps(report, ensure_ascii=False, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    temporary.replace(output)
    print(f"Artifact comparisons {report['artifact_validation']}; result: {output}")
    print("The overall GitHub job conclusion is not asserted by this validator.")
    return 0 if report["artifact_validation"] == "passed" else 1


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (InvalidEvidence, OSError, subprocess.CalledProcessError) as error:
        print(f"Preflight failure: {error}. No result JSON was written.", file=sys.stderr)
        raise SystemExit(2)
