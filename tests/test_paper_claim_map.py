"""Refusal tests use synthetic receipts, never evidence of a mathematical proof."""
import copy
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
import zipfile

from tools import paper_claim_map as tool


def encoded(value):
    return (json.dumps(value, sort_keys=True) + "\n").encode()


ROW = {"module": "Extensions.Sample", "name": "Extensions.Sample.implication",
       "statement": "∀ (P : Prop), P → P", "axioms": ["propext"]}
REGISTRY = {"schema": 1,
            "claims": {"sample": {"kind": "lean", "title": "An implication",
                                  "scope": "The premise P is explicit.", "formal": [ROW["name"]]},
                       "application": {"kind": "written", "title": "Written application",
                                       "scope": "Requires interpretation outside Lean.", "uses": ["sample"]}},
            "papers": {"sample": {"title": "Sample research", "claims": ["sample", "application"]}}}


class MemorySnapshot(tool.Snapshot):
    """Immutable Git reads replaced by fixture bytes only for validation tests."""
    def __init__(self, blobs):
        self.blobs = blobs
        self.paths = set(blobs)
        self.commit = "2" * 40
        self.url = "https://github.com/example/research"

    def read(self, path):
        tool.safe_path(path)
        tool.require(path in self.blobs, f"Missing fixture: {path}")
        return self.blobs[path]


def fixture():
    blobs = {"Extensions.lean": b"import Extensions.Sample\n",
             "Extensions/Sample.lean": b"-- synthetic test source\n",
             "lean-toolchain": b"leanprover/lean4:v4.33.1\n",
             "lakefile.toml": b"# synthetic\n", "lake-manifest.json": b"{}\n",
             "tools/Audit.lean": b"-- synthetic\n", "notes/sample.tex": b"Synthetic note\n",
             "papers/sample.pdf": b"%PDF synthetic test fixture\n",
             "papers/sample.tex": b"Synthetic assembled note\n", "papers/sample.json": b"{}\n",
             "papers/sample.bib": b"Synthetic bibliography\n", "research/upstream.json": b"{}\n"}
    inputs = {p: tool.digest(v) for p, v in blobs.items()
              if p.startswith("Extensions") or p in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "tools/Audit.lean")}
    audit = {ROW["name"]: ROW}
    evidence = {"base_commit": "1" * 40, "lean": {"inputs": inputs, "version": "synthetic"},
                "registry": REGISTRY, "audit": audit, "sources": {"sample": tool.digest(blobs["notes/sample.tex"])},
                "toolchain": "leanprover/lean4:v4.33.1", "revisions": {}}
    paper = {key: tool.digest(blobs[path]) for key, path in {
        "pdf_sha256": "papers/sample.pdf", "assembled_tex_sha256": "papers/sample.tex",
        "metadata_sha256": "papers/sample.json", "bibliography_sha256": "papers/sample.bib",
        "note_sha256": "notes/sample.tex"}.items()}
    paper.update({"modules": {"Extensions/Sample.lean": inputs["Extensions/Sample.lean"]}, "diagnostics": {}})
    blobs["papers/manifest.json"] = encoded({"papers": {"sample": paper}})
    blobs["research/registry.json"] = encoded(REGISTRY)
    members = {"build/audit.log": b"AUDIT " + json.dumps(ROW).encode() + b"\nTOTAL 1\n",
               "build/evidence.json": encoded(evidence), "build/lean-input.json": encoded(evidence["lean"])}
    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, "w") as z:
        for path, data in members.items():
            z.writestr(path, data)
    blobs[tool.DEFAULT_ARCHIVE] = buffer.getvalue()
    receipt = {"archive_sha256": tool.digest(buffer.getvalue()),
               "archive_entries": {p: tool.digest(v) for p, v in members.items()},
               "source_unchanged": True, "strict_source_build": True,
               "stock_default_kernel_check": True, "whole_import_fresh_kernel_replay": True,
               "logs": {s: {"exit_code": 0} for s in ("compile", "default-check", "fresh-kernel", "audit", "index", "release-check")},
               "verified_source_commit": evidence["base_commit"], "source_sha256": inputs,
               "named_declarations": 1, "local_modules": 1,
               "release_manifest_sha256": tool.digest(blobs["papers/manifest.json"])}
    blobs[tool.DEFAULT_RECEIPT] = encoded(receipt)
    return MemorySnapshot(blobs)


class BindingTests(unittest.TestCase):
    def test_explicit_hypothesis_and_written_scope_survive(self):
        result = tool.export(fixture(), ["sample"])
        paper = result["papers"][0]
        declaration = paper["claims"][0]["declarations"][0]
        self.assertEqual(declaration["statement"], "∀ (P : Prop), P → P")
        self.assertEqual(declaration["manuscript_parity"], "not inferred by this export")
        self.assertEqual(paper["unformalized_claim_ids"], ["application"])
        self.assertNotEqual(result["submission_commit"], result["original_replayed_commit"])
        self.assertNotIn("verified", declaration)

    def test_changed_proof_bytes_refused(self):
        snap = fixture()
        snap.blobs["Extensions/Sample.lean"] += b"-- changed\n"
        with self.assertRaisesRegex(ValueError, "Source digest mismatch"):
            tool.export(snap, ["sample"])

    def test_unrecorded_module_refused(self):
        snap = fixture()
        snap.blobs["Extensions/Extra.lean"] = b"-- new\n"
        snap.paths.add("Extensions/Extra.lean")
        with self.assertRaisesRegex(ValueError, "Incomplete proof input"):
            tool.export(snap, ["sample"])

    def test_changed_pdf_refused(self):
        snap = fixture()
        snap.blobs["papers/sample.pdf"] += b"different paper"
        with self.assertRaisesRegex(ValueError, "Source digest mismatch"):
            tool.export(snap, ["sample"])

    def test_changed_archive_refused(self):
        snap = fixture()
        snap.blobs[tool.DEFAULT_ARCHIVE] += b"extra"
        with self.assertRaisesRegex(ValueError, "Archive digest mismatch"):
            tool.export(snap, ["sample"])

    def test_changed_registry_refused(self):
        snap = fixture()
        registry = copy.deepcopy(REGISTRY)
        registry["claims"]["sample"]["scope"] = "Overstated scope"
        snap.blobs["research/registry.json"] = encoded(registry)
        with self.assertRaisesRegex(ValueError, "Registry differs"):
            tool.export(snap, ["sample"])

    def test_bare_venue_names_are_not_fuzzy_matched(self):
        snap = fixture()
        papers = tool.export(snap, ["sample"])["papers"]
        with tempfile.TemporaryDirectory() as temp:
            p = Path(temp) / "venue.json"
            p.write_bytes(encoded({"id": "example", "title": "Sample research", "source_repo_url": snap.url, "claims": [
                {"lean_declaration": "implication"}], "verification_jobs": []}))
            comparison = tool.venue_comparison(p, papers, snap)
        self.assertEqual(comparison["exact_matches"], [])
        self.assertEqual(comparison["bare_or_missing_names"], ["implication"])

    def test_same_title_foreign_repository_is_refused(self):
        snap = fixture()
        papers = tool.export(snap, ["sample"])["papers"]
        with tempfile.TemporaryDirectory() as temp:
            p = Path(temp) / "venue.json"
            p.write_bytes(encoded({"id": "example", "title": "Sample research",
                                  "source_repo_url": "https://github.com/example/other"}))
            with self.assertRaisesRegex(ValueError, "repository differs"):
                tool.venue_comparison(p, papers, snap)

    def test_foreign_paper_job_is_refused(self):
        snap = fixture()
        papers = tool.export(snap, ["sample"])["papers"]
        with tempfile.TemporaryDirectory() as temp:
            p = Path(temp) / "venue.json"
            p.write_bytes(encoded({"id": "example", "title": "Sample research", "source_repo_url": snap.url,
                                  "verification_jobs": [{"repo_url": snap.url, "paper_id": "another",
                                                         "commit_sha": snap.commit, "status": "verified"}]}))
            with self.assertRaisesRegex(ValueError, "identity mismatch"):
                tool.venue_comparison(p, papers, snap)

    def test_queued_job_does_not_become_reported_verified(self):
        snap = fixture()
        papers = tool.export(snap, ["sample"])["papers"]
        with tempfile.TemporaryDirectory() as temp:
            p = Path(temp) / "venue.json"
            p.write_bytes(encoded({"id": "example", "title": "Sample research", "source_repo_url": snap.url,
                                  "verification_jobs": [{"repo_url": snap.url, "paper_id": "example",
                                                         "commit_sha": snap.commit, "status": "queued"}]}))
            result = tool.venue_comparison(p, papers, snap)
        self.assertTrue(result["pinned_commit_has_recorded_job"])
        self.assertFalse(result["pinned_commit_has_reported_verified_job"])
        self.assertEqual(result["recorded_jobs"][0]["status"], "queued")


class AuditTests(unittest.TestCase):
    def parse(self, rows):
        return tool.parse_audit(("".join("AUDIT " + json.dumps(r) + "\n" for r in rows)
                                 + f"TOTAL {len(rows)}\n").encode())

    def test_nonstandard_axiom_refused(self):
        with self.assertRaisesRegex(ValueError, "Unapproved"):
            self.parse([{**ROW, "axioms": ["sorryAx"]}])

    def test_bare_declaration_refused(self):
        with self.assertRaisesRegex(ValueError, "fully qualified"):
            self.parse([{**ROW, "name": "implication"}])

    def test_duplicate_declaration_refused(self):
        with self.assertRaisesRegex(ValueError, "Duplicate audited"):
            self.parse([ROW, ROW])

    def test_missing_mapping_refused(self):
        registry = copy.deepcopy(REGISTRY)
        registry["claims"]["sample"]["formal"] = ["Extensions.Sample.different"]
        with self.assertRaisesRegex(ValueError, "Missing or unregistered"):
            tool.validate_registry(registry, self.parse([ROW]))

    def test_duplicate_json_key_refused(self):
        with self.assertRaisesRegex(ValueError, "Duplicate JSON"):
            tool.read_json('{"scope": "a", "scope": "b"}')

    def test_cyclic_claim_dependency_refused(self):
        registry = copy.deepcopy(REGISTRY)
        registry["claims"]["application"]["uses"] = ["application"]
        with self.assertRaisesRegex(ValueError, "cyclic"):
            tool.validate_registry(registry, self.parse([ROW]))


class ImmutableGitTests(unittest.TestCase):
    def test_reads_pinned_objects_despite_worktree_edits(self):
        with tempfile.TemporaryDirectory() as temp:
            def git(*args):
                return subprocess.check_output(["git", "-C", temp, *args], stderr=subprocess.DEVNULL).decode().strip()
            git("init")
            git("remote", "add", "origin", "https://github.com/example/research.git")
            path = Path(temp) / "source.txt"
            path.write_text("original")
            git("add", "source.txt")
            git("-c", "user.name=Test", "-c", "user.email=test@example.invalid", "commit", "-m", "test fixture")
            sha = git("rev-parse", "HEAD")
            path.write_text("uncommitted edit")
            snap = tool.Snapshot(temp, sha, "https://github.com/example/research")
            self.assertEqual(snap.read("source.txt"), b"original")
            with self.assertRaisesRegex(ValueError, "full 40-character"):
                tool.Snapshot(temp, "HEAD", "https://github.com/example/research")
            with self.assertRaisesRegex(ValueError, "differs from Git origin"):
                tool.Snapshot(temp, sha, "https://github.com/example/unrelated")

    def test_git_replacement_refs_cannot_change_pinned_bytes(self):
        with tempfile.TemporaryDirectory() as temp:
            def git(*args):
                return subprocess.check_output(["git", "-C", temp, *args], stderr=subprocess.DEVNULL).decode().strip()
            git("init")
            git("remote", "add", "origin", "https://github.com/example/research.git")
            path = Path(temp) / "source.txt"
            path.write_text("original")
            git("add", "source.txt")
            git("-c", "user.name=Test", "-c", "user.email=test@example.invalid", "commit", "-m", "original fixture")
            sha = git("rev-parse", "HEAD")
            path.write_text("replacement")
            git("add", "source.txt")
            git("-c", "user.name=Test", "-c", "user.email=test@example.invalid", "commit", "-m", "replacement fixture")
            replacement = git("rev-parse", "HEAD")
            git("replace", sha, replacement)
            self.assertEqual(git("show", f"{sha}:source.txt"), "replacement")
            snap = tool.Snapshot(temp, sha, "https://github.com/example/research")
            self.assertEqual(snap.read("source.txt"), b"original")


if __name__ == "__main__":
    unittest.main()
