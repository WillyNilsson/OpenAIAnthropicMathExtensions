#!/usr/bin/env python3
"""Read-only authentication of a retained four-laboratory hosted proof artifact.

Reads captured GitHub API metadata, an unchanged artifact ZIP, retained files,
and exact Git objects. Writes only a new derived report. No compiler is run,
no local successful replay is required, and no input is rewritten/extracted.

The observation JSON has the existing collector's shape:
  {"run": {...}, "jobs": {"jobs": [...]}, "artifacts": {"artifacts": [...]}}

An optional --second-bundle JSON independently describes another hosted run:
  {"observation": "/abs/observation.json", "artifact_zip": "/abs/archive.zip",
   "retained_root": "/abs/extracted", "source_commit": "...",
   "source_tree": "...", "checkout_commit": "...", "checkout_tree": "...",
   "run_id": 1, "job_id": 2, "artifact_id": 3}
It is authenticated from scratch before comparison. Paths are absolute, or
relative to the bundle file. The primary packet/repository apply to both runs.
"""

from __future__ import annotations

import argparse
import ast
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
from urllib.parse import urlparse
import zipfile


ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def relative_path(value):
    require(isinstance(value, str) and value and "\\" not in value,
            f"Invalid relative path: {value!r}")
    path = PurePosixPath(value)
    require(not path.is_absolute() and ".." not in path.parts and str(path) == value,
            f"Unsafe or noncanonical relative path: {value!r}")
    return path


def full_oid(value):
    require(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}", value),
            f"An exact full Git object ID is required: {value!r}")
    return value


def sha256_value(value):
    require(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value),
            f"Invalid SHA-256: {value!r}")
    return value


class FrozenGit:
    def __init__(self, root):
        self.root = Path(root).resolve()
        self.cache = {}
        self.trees = {}

    def git(self, *args, data=None):
        return subprocess.check_output(["git", *args], cwd=self.root, input=data)

    def commit(self, oid, tree):
        full_oid(oid)
        full_oid(tree)
        require(self.git("rev-parse", "--verify", oid + "^{commit}").decode().strip() == oid,
                f"Wrong Git commit object: {oid}")
        require(self.git("rev-parse", oid + "^{tree}").decode().strip() == tree,
                f"Tree mismatch for {oid}")

    def paths(self, commit):
        if commit not in self.trees:
            self.trees[commit] = set(self.git("ls-tree", "-r", "--name-only", commit).decode().splitlines())
        return self.trees[commit]

    def read(self, commit, path):
        relative_path(path)
        full_oid(commit)
        key = commit, path
        if key not in self.cache:
            self.cache[key] = self.git("show", commit + ":" + path)
        return self.cache[key]

    def blob(self, data):
        return self.git("hash-object", "--stdin", data=data).decode().strip()

    def closure(self, commit, packet, audit):
        roots = [packet + "/Extensions", "research/four-lab-label-lower/Extensions",
                 "research/four-lab-labelsize/Extensions", "research/four-lab-converse/Extensions",
                 "research/four-lab-converse/vendor/Extensions",
                 "research/four-lab-formalization/Extensions",
                 "research/observation-thresholds/Extensions", "Extensions"]
        roots = list(dict.fromkeys(roots))
        found, visiting, external = {}, set(), set()

        def visit(name):
            if name in found:
                return
            require(name not in visiting, f"Import cycle: {name}")
            visiting.add(name)
            candidates = [r + "/" + name + ".lean" for r in roots
                          if r + "/" + name + ".lean" in self.paths(commit)]
            require(candidates, f"Missing frozen project source: {name}")
            data = self.read(commit, candidates[0])
            require(all(self.read(commit, p) == data for p in candidates),
                    f"Divergent frozen module aliases: {name}")
            for line in data.decode().splitlines():
                if not line.startswith("import "):
                    continue
                for imported in line.split()[1:]:
                    if imported.startswith("Extensions."):
                        visit(imported.removeprefix("Extensions."))
                    elif imported == "Mathlib" or imported.startswith("Mathlib."):
                        external.add(imported)
            found[name] = candidates[0]
            visiting.remove(name)

        visit(audit)
        return found, sorted(external)


class RetainedArtifact:
    def __init__(self, archive, retained_root, max_bytes):
        self.archive = Path(archive).resolve()
        self.retained = Path(retained_root).resolve()
        self.archive_hash = file_sha(self.archive)
        self.archive_size = self.archive.stat().st_size
        self.zip = zipfile.ZipFile(self.archive)
        self.files = {}
        total = 0
        for item in self.zip.infolist():
            if item.is_dir():
                relative_path(item.filename.rstrip("/"))
                continue
            relative_path(item.filename)
            require(item.filename not in self.files, f"Duplicate ZIP member: {item.filename}")
            require(not (item.flag_bits & 1), f"Encrypted ZIP member: {item.filename}")
            require(not stat.S_ISLNK(item.external_attr >> 16), f"Symlink ZIP member: {item.filename}")
            total += item.file_size
            require(total <= max_bytes, "Artifact exceeds the configured uncompressed-size limit")
            data = self.zip.read(item)
            target = self.retained / item.filename
            require(target.is_file() and not target.is_symlink() and
                    target.resolve().is_relative_to(self.retained),
                    f"Missing/nonregular retained artifact member: {item.filename}")
            require(target.read_bytes() == data, f"Retained ZIP bytes differ: {item.filename}")
            self.files[item.filename] = {"path": item.filename, "sha256": digest(data), "bytes": len(data)}
        actual = {str(p.relative_to(self.retained)) for p in self.retained.rglob("*") if p.is_file()}
        require(actual == set(self.files), "Retained directory differs from the exact artifact member set")

    def read(self, path):
        require(path in self.files, f"Missing artifact member: {path}")
        data = self.zip.read(path)
        require(digest(data) == self.files[path]["sha256"], f"Artifact changed while reading: {path}")
        return data

    def json(self, path):
        return json.loads(self.read(path))

    def guard(self):
        require(file_sha(self.archive) == self.archive_hash and
                self.archive.stat().st_size == self.archive_size, "Artifact ZIP changed during binding")
        for name, row in self.files.items():
            require(file_sha(self.retained / name) == row["sha256"], f"Retained member changed: {name}")


def frozen_constants(data):
    values = {}
    for node in ast.parse(data.decode()).body:
        if isinstance(node, ast.Assign):
            for target in node.targets:
                if isinstance(target, ast.Name) and target.id in {
                        "AUDIT", "LEAN_VERSION", "LEAN_COMMIT", "MATHLIB_COMMIT", "ALLOWED_AXIOMS"}:
                    values[target.id] = ast.literal_eval(node.value)
    require(set(values) == {"AUDIT", "LEAN_VERSION", "LEAN_COMMIT", "MATHLIB_COMMIT", "ALLOWED_AXIOMS"},
            "Missing frozen verifier constants")
    require(values["ALLOWED_AXIOMS"] == ALLOWED_AXIOMS, "Frozen checker changed the axiom allowlist")
    return values


def unique_record(records, field, value, what):
    matches = [r for r in records if r.get(field) == value]
    require(len(matches) == 1, f"Expected one {what} with {field}={value}")
    return matches[0]


def validate_run(git, packet, cfg, max_bytes):
    source, checked = cfg["source_commit"], cfg["checkout_commit"]
    git.commit(source, cfg["source_tree"])
    git.commit(checked, cfg["checkout_tree"])
    obs_path = Path(cfg["observation"]).resolve()
    obs_bytes = obs_path.read_bytes()
    obs = json.loads(obs_bytes)
    store = RetainedArtifact(cfg["artifact_zip"], cfg["retained_root"], max_bytes)
    stem = packet.rsplit("/", 1)[-1]
    main_dir = cfg.get("main_dir", stem + "-verified")
    raw_dir = cfg.get("raw_dir", stem + "-raw-audit")
    relative_path(main_dir)
    relative_path(raw_dir)
    hm_bytes = store.read(main_dir + "/verification.json")
    hr_bytes = store.read(raw_dir + "/verification.json")
    hm, hr = json.loads(hm_bytes), json.loads(hr_bytes)
    require(hm["schema"] == stem + "-verification-v1" and
            hr["schema"] == stem + "-raw-axiom-audit-v1", "Wrong receipt schema")
    require(hm["result"] == hr["result"] == "passed", "Both hosted verification receipts must have passed")
    require(hm["checkout_base"] == hr["proof_source_commit"] == checked,
            "Hosted checkout/raw proof commit mismatch")
    require(hr["main_checkout_base"] == checked, "Raw audit records a different main checkout")
    require(hr["main_result_before"] == hr["main_result_after"] == "passed",
            "Hosted raw audit did not follow a completed successful main replay")
    require(hr["main_receipt_sha256_before"] == hr["main_receipt_sha256_after"] == digest(hm_bytes),
            "Raw audit was not bound to the exact retained main receipt")
    require(hr["python_optimize"] == 0, "Raw audit disabled Python assertions")

    constants = frozen_constants(git.read(source, packet + "/verify.py"))
    audit = constants["AUDIT"]
    modules, mathlib_roots = git.closure(source, packet, audit)
    require(git.closure(checked, packet, audit) == (modules, mathlib_roots),
            "Source/checked-commit import closures differ")
    inputs = hm["inputs"]
    by_path = {r["path"]: r for r in inputs}
    require(len(by_path) == len(inputs), "Duplicate main input paths")
    scientific = [r for r in inputs if "module" in r]
    expected_scientific = {"Extensions." + n: p for n, p in modules.items()}
    require(len(scientific) == len(modules) and
            {r["module"]: r["path"] for r in scientific} == expected_scientific,
            "Recorded scientific inputs differ from the frozen import closure")
    config_paths = {"lean-toolchain", "lake-manifest.json", "lakefile.toml",
                    packet + "/verify.py", packet + "/UPSTREAM.json"}
    configs = [r for r in inputs if "module" not in r]
    require({r["path"] for r in configs} == config_paths and len(configs) == len(config_paths),
            "Missing/extra main configuration inputs")
    supplemental = hr["supplemental_inputs"]
    workflow = ".github/workflows/" + stem + ".yml"
    supplemental_paths = {packet + "/verification-extra/RawAxiomAudit.lean",
                          packet + "/verification-extra/run_raw_audit.py", workflow}
    require(len(supplemental) == 3 and {r["path"] for r in supplemental} == supplemental_paths,
            "Missing/extra supplemental checker inputs")
    for row in inputs + supplemental:
        data = git.read(source, row["path"])
        require(git.read(checked, row["path"]) == data, f"Changed checked source input: {row['path']}")
        require(digest(data) == row["sha256"] and git.blob(data) == row["git_blob"],
                f"Frozen source digest/blob mismatch: {row['path']}")
    require(hr["proof_inputs"] == scientific and hr["main_configuration_inputs"] == configs,
            "Raw audit did not guard the exact main inputs")
    require(hr["raw_audit_sha256"] == next(r["sha256"] for r in supplemental
            if r["path"].endswith("/RawAxiomAudit.lean")), "Raw scanner digest mismatch")
    require(hr["runner_sha256"] == next(r["sha256"] for r in supplemental
            if r["path"].endswith("/run_raw_audit.py")), "Raw runner digest mismatch")

    upstream = json.loads(git.read(source, packet + "/UPSTREAM.json"))
    pins = upstream["sources"]
    require(hm["upstream_sources"] == pins, "Receipt provenance differs from the frozen manifest")
    require(len({r['module'] for r in pins}) == len({r['path'] for r in pins}) == len(pins),
            "Duplicate provenance names or paths")
    inherited = {n: p for n, p in expected_scientific.items() if not p.startswith(packet + "/Extensions/")}
    require(inherited == {r["module"]: r["path"] for r in pins}, "Inherited closure/pin mismatch")
    require(hm["inherited_pin_check"] == {
        "inherited_source_count": len(inherited), "unique_pin_count": len(pins),
        "exact_module_and_path_match": True, "modules": sorted(inherited)}, "Invalid recorded pin check")
    for row in pins:
        original = git.read(row["source_commit"], row["source_path"])
        require(original == git.read(source, row["path"]) and
                digest(original) == row["sha256"] and git.blob(original) == row["git_blob"],
                f"Invalid exact upstream provenance: {row['module']}")
    require(hm["mathlib_roots"] == mathlib_roots, "Mathlib import-root mismatch")
    manifest = json.loads(git.read(source, "lake-manifest.json"))
    locked = manifest["packages"]
    require(len(hm["dependencies"]) == len(locked), "Dependency count mismatch")
    for actual, expected in zip(hm["dependencies"], locked):
        require(actual["name"] == expected["name"] and
                actual["expected"] == actual["actual"] == expected["rev"] and
                actual["tracked_sources_clean"] is True, f"Unpinned dependency: {expected['name']}")
        require(type(actual["compiled_import_directory_present"]) is bool,
                f"Invalid compiled dependency-directory observation: {expected['name']}")
    present = [r for r in hm["dependencies"] if r["compiled_import_directory_present"]]
    require(len(hm["lean_path"]) == len(present) + 1 and
            PurePosixPath(hm["lean_path"][0]).is_absolute(), "Unexpected Lean search path")
    for path, dep in zip(hm["lean_path"][1:], present):
        require(PurePosixPath(path).is_absolute() and
                PurePosixPath(path).parts[-5:] == (dep["name"], ".lake", "build", "lib", "lean"),
                f"Foreign/unexpected compiled import path: {path}")
    require(any(r["name"] == "mathlib" for r in present), "Mathlib compiled import directory is absent")
    require(next(p["rev"] for p in locked if p["name"] == "mathlib") == constants["MATHLIB_COMMIT"],
            "Mathlib differs from the frozen checker's lock")
    require(git.read(source, "lean-toolchain").decode().strip() ==
            "leanprover/lean4:v" + constants["LEAN_VERSION"], "Lean toolchain pin mismatch")
    require("version " + constants["LEAN_VERSION"] in hm["toolchain"] and
            constants["LEAN_COMMIT"][:12] in hm["toolchain"], "Recorded Lean executable version mismatch")
    require(hr["toolchain"] == hm["toolchain"] and hr["dependencies"] == hm["dependencies"] and
            hr["lean_path"] == hm["lean_path"], "Main/raw execution inputs differ")
    require(store.read(main_dir + "/toolchain.txt") == (hm["toolchain"] + "\n").encode(),
            "Retained toolchain text mismatch")
    require(hm["lean_num_threads"] == 1, "Unexpected main replay thread configuration")

    stages = hm["stages"]
    require([s["name"] for s in stages] == [*modules, "fresh-kernel"], "Wrong/missing/duplicate build stages")
    build = PurePosixPath(hm["lean_path"][0]).parent
    expected_logs = set()
    for s in stages:
        require(s["exit_code"] == 0 and isinstance(s["seconds"], (int, float)) and s["seconds"] >= 0,
                f"Unsuccessful stage: {s['name']}")
        require(s["log"] == s["name"] + ".log", "Unexpected stage log name")
        member = main_dir + "/" + s["log"]
        expected_logs.add(member)
        require(digest(store.read(member)) == s["log_sha256"], f"Stage log digest mismatch: {s['name']}")
        if s["name"] == "fresh-kernel":
            expected_command = ["leanchecker", "--fresh", "-v", "Extensions." + audit]
        else:
            name = s["name"]
            expected_command = ["lean", "-DautoImplicit=false", "-DwarningAsError=true", "-R",
                                str(build / "source"), "-o", str(build / "lean/Extensions" / (name + ".olean")),
                                str(build / "source/Extensions" / (name + ".lean"))]
        require(s["command"] == expected_command, f"Unexpected strict/replay command: {s['name']}")
    require("replaying Extensions." + audit + " with --fresh" in
            store.read(main_dir + "/fresh-kernel.log").decode(), "Missing actual fresh-replay marker")
    audit_lines = store.read(main_dir + "/" + audit + ".log").decode().splitlines()
    theorem_rows = [json.loads(line[6:]) for line in audit_lines if line.startswith("AUDIT ")]
    totals = [int(line[6:]) for line in audit_lines if re.fullmatch(r"TOTAL \d+", line)]
    inspected = [int(line[10:]) for line in audit_lines if re.fullmatch(r"INSPECTED \d+", line)]
    expected_audited = {"Extensions." + n for n in modules if n != audit}
    audit_modules = [line[7:] for line in audit_lines if line.startswith("MODULE ")]
    require(len(audit_modules) == len(expected_audited) and set(audit_modules) == expected_audited,
            "Main audit's actual module rows differ from the closure")
    require(totals == [len(theorem_rows)] and theorem_rows and
            len({r['name'] for r in theorem_rows}) == len(theorem_rows), "Theorem audit count/name mismatch")
    require(inspected == [hm["inspected_declarations"]] and inspected[0] >= len(theorem_rows),
            "Inspected declaration count mismatch")
    require(all(set(r["axioms"]) <= ALLOWED_AXIOMS and r["module"] in expected_audited
                and isinstance(r["statement"], str) and r["statement"] for r in theorem_rows),
            "Invalid theorem record or disallowed theorem axiom")
    theorem_bytes = store.read(main_dir + "/theorems.json")
    require(json.loads(theorem_bytes) == theorem_rows and hm["exported_theorems"] == len(theorem_rows)
            and hm["theorems_sha256"] == digest(theorem_bytes), "Retained theorem audit differs from actual log")

    raw_log = raw_dir + "/RawAxiomAudit.log"
    expected_logs.add(raw_log)
    require(hr["exit_code"] == 0 and digest(store.read(raw_log)) == hr["log_sha256"], "Raw audit log mismatch")
    raw_command = hr["command"]
    require(len(raw_command) == 8 and raw_command[:4] ==
            ["lean", "-DautoImplicit=false", "-DwarningAsError=true", "-R"],
            "Raw audit was not compiled with the strict command")
    raw_source = PurePosixPath(raw_command[4])
    require(raw_source.is_absolute() and raw_source.name == "source" and raw_command[5:] ==
            ["-o", str(raw_source.parent / "RawAxiomAudit.olean"), str(raw_source / "RawAxiomAudit.lean")],
            "Raw audit command does not use its isolated source snapshot/output")
    raw_lines = store.read(raw_log).decode().splitlines()
    roots = [json.loads(s[10:]) for s in raw_lines if s.startswith("RAW_ROOTS ")]
    summaries = [json.loads(s[12:]) for s in raw_lines if s.startswith("RAW_SUMMARY ")]
    require(len(summaries) == 1 and summaries[0] == hr["summary"], "Raw summary differs from actual execution log")
    summary = summaries[0]
    require(len(roots) == len(modules) and {r['module'] for r in roots} == set(expected_scientific) ==
            set(summary["modules"]) and len(summary["modules"]) == len(modules), "Raw root closure mismatch")
    names = {name for row in roots for name in row["names"]}
    require(summary["root_declarations"] == len(names) > 0 and
            summary["reachable_declarations"] >= len(names), "Invalid raw traversal count")
    require(set(summary["reachable_axioms"]) <= ALLOWED_AXIOMS and
            raw_lines.count("RAW_AXIOM_AUDIT_PASSED") == 1, "Raw audit did not complete successfully")
    require({p for p in store.files if p.endswith(".log")} == expected_logs,
            "Unbound extra or missing retained log")
    require(store.read(main_dir + "/SUCCESS.txt") ==
            b"Strict source rebuild, environment axiom audit and full-closure fresh kernel replay passed.\n",
            "Main success marker mismatch")
    require(store.read(raw_dir + "/SUCCESS.txt") ==
            b"Supplemental direct-ConstantInfo axiom audit passed against the hash-bound compiled proof inputs.\n"
            b"The main verifier receipt separately determines the strict rebuild and fresh replay result.\n",
            "Raw success marker mismatch")
    require(set(store.files) == expected_logs | {main_dir + "/verification.json", main_dir + "/theorems.json",
            main_dir + "/toolchain.txt", main_dir + "/SUCCESS.txt", raw_dir + "/verification.json",
            raw_dir + "/SUCCESS.txt"}, "Unexpected retained artifact contents")
    for row in hr["compiled_inputs"]:
        sha256_value(row["sha256"])
    compiled = [r["path"] for r in hr["compiled_inputs"]]
    require(len(compiled) == len(set(compiled)) and all(
        str(build / "lean/Extensions" / (name + ".olean")) in compiled for name in modules),
        "Raw receipt lacks a guarded compiled object for a project module")
    require(all(PurePosixPath(path).parent == build / "lean/Extensions" and
                any(PurePosixPath(path).name.startswith(name + ".olean") for name in modules)
                for path in compiled), "Unexpected guarded compiled project input")
    sha256_value(hr["raw_audit_olean_sha256"])
    sha256_value(hr["lean_executable"]["sha256"])

    run = obs["run"]
    require(run["id"] == cfg["run_id"] and run["head_sha"] == source and
            run["status"] == "completed" and run["conclusion"] == "success", "Wrong or unsuccessful workflow run")
    require(run["path"] == workflow, "Run belongs to a different workflow")
    url = urlparse(run["html_url"])
    require(url.scheme == "https" and url.netloc == "github.com" and
            url.path == "/" + upstream["repository"] + "/actions/runs/" + str(run["id"]),
            "Wrong workflow repository/URL")
    job = unique_record(obs["jobs"]["jobs"], "id", cfg["job_id"], "job")
    require(job["run_id"] == run["id"] and job["status"] == "completed" and job["conclusion"] == "success",
            "Wrong or unsuccessful hosted job")
    require(job["steps"] and all(s["status"] == "completed" and s["conclusion"] == "success" for s in job["steps"]),
            "A hosted job step did not succeed")
    artifact = unique_record(obs["artifacts"]["artifacts"], "id", cfg["artifact_id"], "artifact")
    require(artifact["name"] == stem + "-verification" and artifact["expired"] is False and
            artifact["workflow_run"]["id"] == run["id"] and artifact["workflow_run"]["head_sha"] == source,
            "Artifact run/source identity mismatch")
    require(artifact["digest"] == "sha256:" + store.archive_hash and
            artifact["size_in_bytes"] == store.archive_size, "Artifact ZIP differs from GitHub digest/size")
    require(hm["trust_boundary"]["independently_implemented_verifier"] is False and
            hm["trust_boundary"]["compiled_cache_authenticated_from_source"] is False and
            hr["trust_boundary"]["independently_implemented_kernel"] is False and
            hr["trust_boundary"]["compiled_dependency_cache_authenticated_from_source"] is False,
            "Unexpected unsupported trust claim in runner receipts")
    store.guard()
    require(obs_path.read_bytes() == obs_bytes, "Observation metadata changed during binding")
    report = {
        "result": "passed", "proof_source_commit": source, "proof_source_tree": cfg["source_tree"],
        "hosted_checkout_commit": checked, "hosted_checkout_tree": cfg["checkout_tree"],
        "full_tree_identity": cfg["source_tree"] == cfg["checkout_tree"],
        "all_proof_and_checker_inputs_identical": True,
        "run_id": run["id"], "run_attempt": run.get("run_attempt", 1), "job_id": job["id"],
        "artifact_id": artifact["id"], "run_url": run["html_url"],
        "observation_sha256": digest(obs_bytes), "artifact_zip_sha256": store.archive_hash,
        "artifact_zip_bytes": store.archive_size, "artifact_files_retained_verbatim": len(store.files),
        "strict_rebuild_modules": len(modules), "main_input_count": len(inputs),
        "supplemental_input_count": len(supplemental), "upstream_pin_count": len(pins),
        "dependency_count": len(locked), "mathlib_root_count": len(mathlib_roots),
        "strict_rebuild_seconds": round(sum(s["seconds"] for s in stages[:-1]), 3),
        "fresh_replay_seconds": stages[-1]["seconds"], "raw_audit_seconds": hr["seconds"],
        "public_theorem_records": len(theorem_rows), "inspected_declarations": inspected[0],
        "theorems_sha256": digest(theorem_bytes), "raw_summary": summary,
        "main_receipt_sha256": digest(hm_bytes), "raw_receipt_sha256": digest(hr_bytes),
        "stage_and_raw_logs_all_authenticated": True,
        "retained_files": [store.files[n] for n in sorted(store.files)],
    }
    comparison = {"inputs": inputs, "pins": pins, "dependencies": hm["dependencies"],
                  "supplemental": supplemental, "inherited_pin_check": hm["inherited_pin_check"],
                  "toolchain": hm["toolchain"], "main_trust_boundary": hm["trust_boundary"],
                  "raw_trust_boundary": hr["trust_boundary"], "theorem_bytes": theorem_bytes,
                  "raw_summary": summary}
    store.zip.close()
    return report, comparison


def main():
    binder_sha_before = file_sha(Path(__file__).resolve())
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--repo-root", type=Path, required=True)
    parser.add_argument("--packet", default="research/four-lab-exact-fidelity")
    for flag in ["source-commit", "source-tree", "checkout-commit", "checkout-tree"]:
        parser.add_argument("--" + flag, required=True)
    for flag in ["observation", "artifact-zip", "retained-root", "output"]:
        parser.add_argument("--" + flag, type=Path, required=True)
    for flag in ["run-id", "job-id", "artifact-id"]:
        parser.add_argument("--" + flag, type=int, required=True)
    parser.add_argument("--second-bundle", type=Path)
    parser.add_argument("--require-full-tree-identity", action="store_true")
    parser.add_argument("--max-uncompressed-mib", type=int, default=512)
    args = parser.parse_args()
    require(sys.flags.optimize == 0, "Run without Python -O or PYTHONOPTIMIZE")
    relative_path(args.packet)
    require(args.max_uncompressed_mib > 0, "Positive artifact-size limit required")
    require(not args.output.exists(), "Derived report output must be new; inputs are never overwritten")
    cfg = vars(args)
    if args.require_full_tree_identity:
        require(args.source_tree == args.checkout_tree, "Full source/checkout tree identity was required")
    git = FrozenGit(args.repo_root)
    primary, comparable = validate_run(git, args.packet, cfg, args.max_uncompressed_mib * 1024**2)
    second_report = {"provided": False, "performed": False}
    if args.second_bundle:
        bundle_path = args.second_bundle.resolve()
        bundle_bytes = bundle_path.read_bytes()
        bundle = json.loads(bundle_bytes)
        for key in ["observation", "artifact_zip", "retained_root"]:
            value = Path(bundle[key])
            bundle[key] = value if value.is_absolute() else bundle_path.parent / value
        second, second_comparable = validate_run(git, args.packet, bundle, args.max_uncompressed_mib * 1024**2)
        require((primary["run_id"], primary["run_attempt"], primary["job_id"]) !=
                (second["run_id"], second["run_attempt"], second["job_id"]),
                "The proposed second-run comparison is the same hosted execution")
        require(comparable == second_comparable, "Separately authenticated runs differ in proof/audit inputs or results")
        require(bundle_path.read_bytes() == bundle_bytes, "Second-run bundle changed during binding")
        second_report = {"provided": True, "performed": True,
                         "bundle_sha256": digest(bundle_bytes), "distinct_hosted_execution": True,
                         "all_proof_inputs_and_theorem_bytes_identical": True,
                         "raw_summary_identical": True, "authenticated_second_run": second}
    report = {
        "schema": "four-lab-hosted-evidence-binding-v2",
        "checked_utc": datetime.now(timezone.utc).isoformat(timespec="seconds").replace("+00:00", "Z"),
        **primary,
        "packet": args.packet,
        "binder_sha256": binder_sha_before,
        "local_verification": {"status": "not_assessed_by_this_hosted_collector", "required_for_this_hosted_binding": False,
                               "successful_local_evidence_claimed": False},
        "second_run_comparison": second_report,
        "trust_boundary": {
            "metadata_source": "Captured GitHub API observation supplied by the research coordinator; no network request by this binder.",
            "frozen_git_inputs_authenticated": True,
            "retained_artifact_bytes_authenticated": True,
            "external_compiled_cache_authenticated_from_source": False,
            "independently_implemented_kernel": False,
            "compiled_project_objects_retained_in_artifact": False,
            "compiled_object_hash_guard_evidence": "Recorded by the authenticated raw-runner receipt; objects themselves are not in this log artifact.",
            "scope": "Successful hosted strict source compilation, declaration audit, fresh Lean replay, and raw-body audit according to the authenticated runner receipts and logs. Local success is not inferred.",
        },
    }
    require(file_sha(Path(__file__).resolve()) == binder_sha_before,
            "Evidence binder source changed during execution")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("x") as stream:
        json.dump(report, stream, indent=2, ensure_ascii=False)
        stream.write("\n")
    print(json.dumps({k: report[k] for k in ["result", "proof_source_commit", "hosted_checkout_commit",
                                           "strict_rebuild_modules", "public_theorem_records",
                                           "artifact_files_retained_verbatim", "local_verification"]}, indent=2))
    print("Derived report:", args.output.resolve())


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        print("Evidence binding failed:", error, file=sys.stderr)
        raise SystemExit(1)
