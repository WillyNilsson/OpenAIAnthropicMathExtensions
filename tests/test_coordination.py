"""Failure-focused tests for the coordination gate; no scientific proof is simulated."""
import copy
from datetime import datetime, timedelta, timezone
import json
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest

from tools import coordination as c


class CoordinationTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.registry = {"schema": 1, "papers": {"example": {"issue": 1, "short": "Example",
            "title": "Example paper", "claims": ["component", "main"]}}, "claims": {
            "component": {"kind": "lean", "scope": "A finite component only.", "formal": ["Extensions.Example.component"]},
            "main": {"kind": "partial", "scope": "The physical conversion is still a written argument."}}}
        self.catalog = {"schema": 1, "papers": {"example": {"id": "OAME-001", "legacy": True,
            "question": "Which actual conversions are possible?", "central_claims": ["main"],
            "novelty": "comparison-in-progress"}}}
        self.policy = {"schema": 1, "repository": "https://github.com/example/research",
            "legacy_branches": ["research/old-name"], "immutable_paths": ["archive/"]}
        self.plan = {"schema": 1, "tasks": [{"id": "physical-conversion", "priority": 1,
            "status": "available", "claims": ["main"], "target": "Prove the actual physical conversion theorem.",
            "result_claims": ["main"],
            "missing": "The finite bound is not yet a physical protocol.",
            "acceptance": "Compile the exact protocol statement and audit its dependencies.",
            "scope_limit": "A scalar surrogate does not establish a physical protocol.", "depends_on": []}]}
        self.pubs = {"schema": 1, "editions": [{"edition_id": "venue:001@v1", "source_commit": "a" * 40,
            "source_repository": "https://github.com/example/frozen", "url": "https://example.org/paper/1",
            "manuscript_sha256": {"paper.pdf": "b" * 64}}]}
        for path, obj in (("research/registry.json", self.registry), ("research/catalog.json", self.catalog),
                          ("research/coordination.json", self.policy), ("research/formalization.json", self.plan),
                          ("research/publications.json", self.pubs)):
            self.write(path, obj)
        for path in ["notes/example.tex", "Extensions/Example.lean"] + [f"papers/example.{x}" for x in ("tex", "pdf", "json", "bib")]:
            p = self.root / path
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text("Fixture only.\n")
        (self.root / "docs").mkdir()
        (self.root / "research/tasks").mkdir()

    def write(self, name, obj):
        c.write_json(self.root / name, obj)

    def task(self, key="2026-12-14-example", path="Extensions/NewProof.lean", status="active"):
        return {"schema": 1, "id": key, "branch": "formalize/2026-12-14-example", "base_commit": "a" * 40,
            "owner": "ChatGPT: test owner", "purpose": "Formalize the actual missing physical step.", "status": status,
            "papers": ["example"], "claims": ["main"], "paths": [path],
            "acceptance": ["Compile the exact statement and its required dependencies."],
            "created_utc": "2026-12-13T23:00:00Z", "updated_utc": "2026-12-13T23:00:00Z", "depends_on": []}

    def commit(self):
        def run(*args):
            return subprocess.check_output(["git", *args], cwd=self.root, text=True, stderr=subprocess.DEVNULL).strip()
        if not (self.root / ".git").exists():
            run("init", "-q")
        run("add", ".")
        run("-c", "user.name=Coordination Test", "-c", "user.email=test@example.invalid", "commit", "-qm", "fixture")
        return run("rev-parse", "HEAD")

    def assert_rejected(self, message):
        with self.assertRaisesRegex(ValueError, message):
            c.check(self.root)

    def test_valid_existing_portfolio(self):
        self.write("research/tasks/2026-12-14-example.json", self.task())
        result = c.check(self.root, branch="formalize/2026-12-14-example")
        self.assertEqual(len(result[1]["papers"]), 1)

    def test_duplicate_json_keys(self):
        p = self.root / "duplicate.json"
        p.write_text('{"status":"written","status":"lean"}')
        with self.assertRaisesRegex(ValueError, "Duplicate JSON"):
            c.read_json(p)

    def test_unsafe_and_noncanonical_paths(self):
        for path in (".", "../paper", "/etc/passwd", "a/../b", "a/./b", "a//b", "a\\b", "a*", "a\nb"):
            with self.subTest(path=path), self.assertRaises(ValueError):
                c.valid_path(path)

    def test_directory_overlap_is_segment_aware(self):
        self.assertTrue(c.overlaps("Extensions/", "Extensions/New.lean"))
        self.assertFalse(c.overlaps("notes/graph.tex", "notes/graphical.tex"))

    def test_stable_ids_cannot_be_reassigned(self):
        self.catalog["papers"]["example"]["id"] = "OAME-002"
        self.write("research/catalog.json", self.catalog)
        self.assert_rejected("Stable paper ID")

    def test_unknown_paper_in_catalog(self):
        self.catalog["papers"]["extra"] = copy.deepcopy(self.catalog["papers"]["example"])
        self.write("research/catalog.json", self.catalog)
        self.assert_rejected("Catalog and registry")

    def test_central_claim_cannot_be_foreign(self):
        self.catalog["papers"]["example"]["central_claims"] = ["foreign"]
        self.write("research/catalog.json", self.catalog)
        self.assert_rejected("Central claims")

    def test_new_paper_requires_real_admission(self):
        self.catalog["papers"]["example"]["legacy"] = False
        self.write("research/catalog.json", self.catalog)
        self.assert_rejected("Paths must be nonempty")

    def test_symlinked_manuscript_rejected(self):
        source = self.root / "notes/example.tex"
        source.unlink()
        source.symlink_to(self.root / "papers/example.tex")
        self.assert_rejected("symlinked source")

    def test_unplanned_central_gap_rejected(self):
        self.plan["tasks"][0]["result_claims"] = ["component"]
        self.write("research/formalization.json", self.plan)
        self.assert_rejected("no formalization plan")

    def test_completed_component_does_not_hide_unplanned_central_gap(self):
        self.plan["tasks"][0].update(status="completed", result_claims=["component"],
            closed_claims=["component"], evidence=["A completed component audit."])
        self.write("research/formalization.json", self.plan)
        self.assert_rejected("no formalization plan")

    def test_active_plan_requires_reservation(self):
        self.plan["tasks"][0]["status"] = "active"
        self.write("research/formalization.json", self.plan)
        self.assert_rejected("no live reservation")

    def test_component_count_cannot_complete_written_claim(self):
        self.plan["tasks"][0].update(status="completed", closed_claims=["main"], evidence=["A claimed build"])
        self.write("research/formalization.json", self.plan)
        self.assert_rejected("unformalized claim")

    def test_unrelated_formal_component_cannot_close_a_target(self):
        self.plan["tasks"][0].update(status="completed", closed_claims=["component"], evidence=["A claimed build"])
        self.write("research/formalization.json", self.plan)
        self.assert_rejected("intended results")

    def test_target_must_name_its_intended_result(self):
        del self.plan["tasks"][0]["result_claims"]
        self.write("research/formalization.json", self.plan)
        self.assert_rejected("intended result claims")

    def test_dependency_cycles_rejected(self):
        other = copy.deepcopy(self.plan["tasks"][0])
        other["id"] = "second-target"
        other["depends_on"] = ["physical-conversion"]
        self.plan["tasks"][0]["depends_on"] = ["second-target"]
        self.plan["tasks"].append(other)
        self.write("research/formalization.json", self.plan)
        self.assert_rejected("dependency cycle")

    def test_active_path_collision_rejected(self):
        self.write("research/tasks/2026-12-14-example.json", self.task())
        self.write("research/tasks/2026-12-14-second.json", self.task("2026-12-14-second", "Extensions/"))
        self.assert_rejected("Active path collision")

    def test_completed_work_does_not_lock_a_path(self):
        old = self.task(status="completed")
        (self.root / "handoff.md").write_text("Completed task, actual evidence is linked below.")
        old.update(handoff="handoff.md", evidence=["Exact source and completed audit in the handoff."])
        self.write("research/tasks/2026-12-14-example.json", old)
        self.write("research/tasks/2026-12-14-second.json", self.task("2026-12-14-second"))
        c.check(self.root)

    def test_ready_work_requires_handoff(self):
        self.write("research/tasks/2026-12-14-example.json", self.task(status="ready"))
        self.assert_rejected("Paths must be nonempty")

    def test_branch_convention_and_legacy(self):
        c.check(self.root, branch="research/old-name")
        with self.assertRaisesRegex(ValueError, "Branch naming"):
            c.check(self.root, branch="my-stuff")

    def test_new_branch_requires_its_own_reservation(self):
        with self.assertRaisesRegex(ValueError, "no task reservation"):
            c.check(self.root, branch="formalize/2026-12-14-example")
        self.write("research/tasks/2026-12-14-example.json", self.task())
        c.check(self.root, branch="formalize/2026-12-14-example")

    def test_publication_duplicates_rejected(self):
        self.pubs["editions"].append(copy.deepcopy(self.pubs["editions"][0]))
        self.write("research/publications.json", self.pubs)
        self.assert_rejected("Duplicate publication")

    def test_published_edition_is_immutable(self):
        base = self.commit()
        self.pubs["editions"][0]["source_commit"] = "c" * 40
        self.write("research/publications.json", self.pubs)
        with self.assertRaisesRegex(ValueError, "Published edition changed"):
            c.check(self.root, base=base)

    def test_publication_append_allowed(self):
        base = self.commit()
        edition = copy.deepcopy(self.pubs["editions"][0])
        edition["edition_id"] = "venue:001@v2"
        self.pubs["editions"].append(edition)
        self.write("research/publications.json", self.pubs)
        c.check(self.root, base=base)

    def test_historical_source_cannot_be_rewritten(self):
        (self.root / "archive").mkdir()
        (self.root / "archive/evidence.json").write_text('{"observed":"original"}\n')
        base = self.commit()
        (self.root / "archive/evidence.json").write_text('{"observed":"altered"}\n')
        with self.assertRaisesRegex(ValueError, "Historical evidence changed"):
            c.check(self.root, base=base)

    def test_quoted_unicode_history_paths_are_protected(self):
        (self.root / "archive").mkdir()
        path = self.root / 'archive/\u00e5-"source".json'
        path.write_text('original\n')
        base = self.commit()
        path.write_text('altered\n')
        with self.assertRaisesRegex(ValueError, "Historical evidence changed"):
            c.check(self.root, base=base)

    def test_symlinked_output_and_parent_are_rejected(self):
        target = self.root / "outside.txt"
        target.write_text("Preserve this content")
        (self.root / "docs/PORTFOLIO.md").symlink_to(target)
        with self.assertRaisesRegex(ValueError, "symlinked output"):
            c.destination(self.root, "docs/PORTFOLIO.md")
        (self.root / "aliased").symlink_to(self.root / "research/tasks", target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "symlinked output"):
            c.destination(self.root, "aliased/new.json")
        self.assertEqual(target.read_text(), "Preserve this content")

    def test_main_completion_retires_matching_old_reservations(self):
        active = self.task()
        done = dict(active, status="completed")
        rows = [{"ref": "origin/formalize/2026-12-14-example", "task": active},
                {"ref": "origin/main", "task": done}]
        remaining, retired = c.resolve_reservations(rows)
        self.assertEqual(remaining, [])
        self.assertEqual(retired[0]["id"], active["id"])

    def test_main_completion_does_not_retire_a_different_identity(self):
        active = self.task()
        done = dict(active, status="completed", owner="A different owner entirely")
        rows = [{"ref": "origin/formalize/2026-12-14-example", "task": active},
                {"ref": "origin/main", "task": done}]
        remaining, retired = c.resolve_reservations(rows)
        self.assertEqual(len(remaining), 1)
        self.assertEqual(retired, [])

    def test_old_main_completion_does_not_retire_newer_active_work(self):
        active = self.task()
        done = dict(active, status="completed")
        active["updated_utc"] = "2026-12-14T01:00:00Z"
        rows = [{"ref": "origin/formalize/2026-12-14-example", "task": active},
                {"ref": "origin/main", "task": done}]
        remaining, retired = c.resolve_reservations(rows)
        self.assertEqual(len(remaining), 1)
        self.assertEqual(retired, [])

    def test_utc_requires_date_and_time(self):
        for value in ("2026-12-14Z", "2026-12-14T01:00:00", "2026-12-14T01:00:00+01:00"):
            with self.subTest(value=value), self.assertRaises(ValueError):
                c.utc(value)
        self.assertIsNotNone(c.utc("2026-12-14T01:00:00Z").tzinfo)

    def test_publication_observations_are_append_only(self):
        row = {"observation_id": "obs-one", "edition_id": "venue:001@v1",
            "observed_utc": "2026-12-14T01:00:00Z", "source_url": "https://example.org/replay",
            "summary": "The completed replay was observed on this source."}
        self.pubs["observations"] = [row]
        self.write("research/publications.json", self.pubs)
        base = self.commit()
        self.pubs["observations"] = []
        self.write("research/publications.json", self.pubs)
        with self.assertRaisesRegex(ValueError, "observation changed or removed"):
            c.check(self.root, base=base)

    def test_nonlegacy_paper_cannot_bypass_admission_by_changing_flag(self):
        self.catalog["papers"]["example"]["legacy"] = False
        self.write("research/catalog.json", self.catalog)
        base = self.commit()
        self.catalog["papers"]["example"]["legacy"] = True
        self.write("research/catalog.json", self.catalog)
        with self.assertRaisesRegex(ValueError, "cannot become legacy"):
            c.check(self.root, base=base)

    def test_protection_cannot_be_removed_with_history_edit(self):
        base = self.commit()
        self.policy["immutable_paths"] = []
        self.write("research/coordination.json", self.policy)
        with self.assertRaisesRegex(ValueError, "protections cannot be removed"):
            c.check(self.root, base=base)

    def test_new_branch_cannot_be_added_as_legacy(self):
        base = self.commit()
        self.policy["legacy_branches"].append("random-new-branch")
        self.write("research/coordination.json", self.policy)
        with self.assertRaisesRegex(ValueError, "not be grandfathered"):
            c.check(self.root, base=base)

    def test_obvious_proof_placeholder_rejected(self):
        (self.root / "Extensions/Example.lean").write_text("theorem bad : False := by sorry\n")
        self.assert_rejected("Prohibited proof")

    def test_claim_scope_survives_dashboard_generation(self):
        docs = c.dashboards(*c.check(self.root))
        self.assertIn("`main`: partial", docs["docs/PORTFOLIO.md"])
        self.assertIn("physical conversion is still a written argument", docs["docs/FORMALIZATION.md"])
        self.assertIn("not percentages", docs["docs/PORTFOLIO.md"])

    def test_reservation_requires_fresh_fetched_preflight(self):
        self.commit()
        args = SimpleNamespace(id="2026-12-14-new", branch="formalize/2026-12-14-new",
            owner="ChatGPT: test owner", purpose="A bounded task with a verifiable outcome.",
            paper=["example"], claim=["main"], path=["Extensions/New.lean"],
            acceptance=["Compile and audit the exact intended statement."])
        with self.assertRaisesRegex(ValueError, "preflight --fetch"):
            c.new_task(args, self.root)
        old = (datetime.now(timezone.utc) - timedelta(hours=1)).isoformat().replace("+00:00", "Z")
        self.write(".git/research-preflight.json", {"captured_utc": old, "fetched": True,
            "head": c.git(self.root, "rev-parse", "HEAD").stdout.strip(), "remote_reservations": []})
        with self.assertRaisesRegex(ValueError, "Preflight is stale"):
            c.new_task(args, self.root)
        self.assertFalse((self.root / "research/tasks/2026-12-14-new.json").exists())


if __name__ == "__main__":
    unittest.main()
