"""Failure-focused tests for the coordination gate; no scientific proof is simulated."""
import copy
from datetime import datetime, timedelta, timezone
import json
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest import mock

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

    def test_retired_coordination_gates_are_off_by_default(self):
        # Retired on 19 December 2026: overlapping task scopes, branch names and missing reservations pass.
        self.assertFalse(c.ENFORCE_COORDINATION)
        self.write("research/tasks/2026-12-14-example.json", self.task())
        self.write("research/tasks/2026-12-14-second.json", self.task("2026-12-14-second", "Extensions/"))
        c.check(self.root)
        c.check(self.root, branch="my-stuff")
        c.check(self.root, branch="research/2026-12-19-anything")

    @mock.patch.object(c, "ENFORCE_COORDINATION", True)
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

    @mock.patch.object(c, "ENFORCE_COORDINATION", True)
    def test_branch_convention_and_legacy(self):
        c.check(self.root, branch="research/old-name")
        with self.assertRaisesRegex(ValueError, "Branch naming"):
            c.check(self.root, branch="my-stuff")

    @mock.patch.object(c, "ENFORCE_COORDINATION", True)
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
        for change in ({"id": "2026-12-14-other"}, {"owner": "A different owner entirely"},
                       {"branch": "formalize/2026-12-14-other"}, {"base_commit": "b" * 40},
                       {"papers": ["other"]}):
            with self.subTest(change=change):
                active = self.task()
                done = dict(active, status="completed", **change)
                rows = [{"ref": "origin/formalize/2026-12-14-example", "task": active},
                        {"ref": "origin/main", "task": done}]
                remaining, retired = c.resolve_reservations(rows)
                self.assertEqual(remaining, rows[:1])
                self.assertEqual(retired, [])

    def test_expanded_main_scope_retires_all_older_copies(self):
        active = self.task()
        active["paths"].append("docs/formalization/Example.md")
        done = dict(active, status="completed", paths=[*active["paths"],
                    "docs/formalization/ExampleEvidence.json", "docs/formalization/ExampleReplay.json"])
        rows = [{"ref": f"origin/research/copy-{i}", "task": copy.deepcopy(active)} for i in range(3)]
        rows.append({"ref": "origin/main", "task": done})
        before = copy.deepcopy(rows)
        remaining, retired = c.resolve_reservations(rows)
        self.assertEqual(remaining, [])
        self.assertEqual({r["ref"] for r in retired}, {r["ref"] for r in rows[:3]})
        self.assertEqual(rows, before)

    def test_completed_directory_scopes_cover_original_descendants(self):
        active = self.task()
        active["paths"].append("docs/formalization/Example.md")
        done = dict(active, status="completed", paths=["docs/formalization/", "Extensions/"])
        remaining, retired = c.resolve_reservations([
            {"ref": "origin/research/copy", "task": active}, {"ref": "origin/main", "task": done}])
        self.assertEqual(remaining, [])
        self.assertEqual(len(retired), 1)

    def test_narrowed_disjoint_and_prefix_scopes_stay_active(self):
        cases = [(["Extensions"], ["Extensions/NewProof.lean"]),
                 (["Extensions/NewProof.lean", "docs/formalization/Example.md"], ["Extensions/NewProof.lean"]),
                 (["Extensions/NewProof.lean"], ["Extensions/OtherProof.lean"]),
                 (["Extensions/Foobar/Proof.lean"], ["Extensions/Foo"])]
        for original, completed in cases:
            with self.subTest(original=original, completed=completed):
                active = dict(self.task(), paths=original)
                done = dict(active, status="completed", paths=completed)
                row = {"ref": "origin/research/copy", "task": active}
                remaining, retired = c.resolve_reservations([row, {"ref": "origin/main", "task": done}])
                self.assertEqual(remaining, [row])
                self.assertEqual(retired, [])

    def test_retirement_includes_implicit_summary_scope(self):
        active = self.task()
        active["brief"] = active["id"]
        summary = "research/briefs/" + active["id"] + ".json"
        for explicit in (True, False):
            with self.subTest(explicit=explicit):
                done = dict(active, status="completed", paths=[*active["paths"], *([summary] if explicit else [])])
                del done["brief"]
                row = {"ref": "origin/research/copy", "task": active}
                remaining, retired = c.resolve_reservations([row, {"ref": "origin/main", "task": done}])
                self.assertEqual(remaining, [] if explicit else [row])
                self.assertEqual(len(retired), int(explicit))

    def test_only_unambiguous_terminal_main_retires_copies(self):
        active = self.task()
        done = dict(active, status="completed")
        row = {"ref": "origin/research/copy", "task": active}
        cases = [[{"ref": "origin/research/finished", "task": done}],
                 [{"ref": "origin/main", "task": dict(active, status="ready")}],
                 [{"ref": "origin/main", "task": done}, {"ref": "origin/main", "task": dict(done)}],
                 [{"ref": "origin/main", "task": done}, {"ref": "origin/main", "task": active}]]
        for canonical in cases:
            with self.subTest(canonical=canonical):
                remaining, retired = c.resolve_reservations([row, *canonical])
                self.assertIn(row, remaining)
                self.assertEqual(retired, [])

    def test_malformed_completed_scope_cannot_release_a_reservation(self):
        active = self.task()
        for change in ({"paths": ["../Extensions"]}, {"paths": []},
                       {"paths": {"Extensions": True}}, {"branch": None}, {"updated_utc": "yesterday"}):
            with self.subTest(change=change):
                done = dict(active, status="completed", **change)
                row = {"ref": "origin/research/copy", "task": active}
                remaining, retired = c.resolve_reservations([row, {"ref": "origin/main", "task": done}])
                self.assertEqual(remaining, [row])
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

    def brief(self, key="2026-12-14-example", kind="ongoing"):
        return {"schema": 1, "id": key, "task": key, "title": "A reusable physical construction",
            "owner": "ChatGPT: test owner", "question": "Which actual conversions are possible?",
            "summary": "The finite construction is being checked against the actual physical definitions.",
            "result_kind": kind, "reusable": ["A construction with explicit support handling."],
            "needs": ["Connect the finite construction to the complete operational statement."],
            "limits": "The full adaptive operational theorem remains a separate obligation.",
            "evidence": "The exact source and current evidence are linked for inspection.",
            "build_scope": "This project only; separate dependency builds retain their own receipts.",
            "source_commit": "a" * 40, "branch": "formalize/2026-12-14-example",
            "updated_utc": "2026-12-13T23:00:00Z",
            "sources": ["https://github.com/example/research/tree/" + "a" * 40], "connections": []}

    def test_new_task_requires_its_own_summary(self):
        self.policy.update(briefs_required=True, legacy_brief_tasks=[])
        self.write("research/coordination.json", self.policy)
        self.write("research/tasks/2026-12-14-example.json", self.task())
        self.assert_rejected("own research brief")
        task = self.task(); task["brief"] = task["id"]
        self.write("research/tasks/2026-12-14-example.json", task)
        self.write("research/briefs/2026-12-14-example.json", self.brief())
        c.check(self.root)

    def test_completed_task_cannot_keep_starting_summary(self):
        self.policy.update(briefs_required=True, legacy_brief_tasks=[])
        self.write("research/coordination.json", self.policy)
        (self.root / "handoff.md").write_text("Actual result, limitations and evidence are recorded.")
        task = self.task(status="completed")
        task.update(brief=task["id"], handoff="handoff.md", evidence=["A completed source and proof audit."])
        self.write("research/tasks/2026-12-14-example.json", task)
        self.write("research/briefs/2026-12-14-example.json", self.brief())
        self.assert_rejected("before handoff")
        brief = self.brief(kind="inconclusive")
        self.write("research/briefs/2026-12-14-example.json", brief)
        c.check(self.root)
        task["updated_utc"] = "2026-12-14T01:00:00Z"
        self.write("research/tasks/2026-12-14-example.json", task)
        self.assert_rejected("predates the task handoff")

    def test_research_summary_requires_pinned_source(self):
        self.write("research/tasks/2026-12-14-example.json", self.task())
        brief = self.brief(); brief["sources"] = ["https://github.com/example/research/tree/main"]
        self.write("research/briefs/2026-12-14-example.json", brief)
        self.assert_rejected("pin its commit")

    def test_hash_in_mutable_or_foreign_url_does_not_pin_a_source(self):
        commit = "a" * 40
        for url in ("https://github.com/example/research/tree/main?ref=" + commit,
                    "https://example.org/blob/" + commit + "/proof.lean",
                    "https://github.com/example/research/tree/main/" + commit,
                    "https://user@github.com/example/research/tree/" + commit):
            with self.subTest(url=url):
                self.assertFalse(c.pinned_source_url(url, commit))
        self.assertTrue(c.pinned_source_url("https://github.com/example/research/blob/" + commit + "/proof.lean", commit))

    def test_suggested_connection_needs_target_and_evidence_label(self):
        self.write("research/tasks/2026-12-14-example.json", self.task())
        brief = self.brief()
        brief["connections"] = [{"with": "missing-work", "status": "proved-reuse", "idea": "A proposed application of the finite construction."}]
        self.write("research/briefs/2026-12-14-example.json", brief)
        self.assert_rejected("no target")
        other = self.brief(); other.update(id="other-work"); other.pop("task")
        self.write("research/briefs/other-work.json", other)
        brief["connections"][0].update({"with": "other-work", "status": "obvious"})
        self.write("research/briefs/2026-12-14-example.json", brief)
        self.assert_rejected("evidence for a suggested connection")
        brief["connections"][0]["status"] = "hypothesis"
        self.write("research/briefs/2026-12-14-example.json", brief)
        data = c.check(self.root)
        docs = c.dashboards(*data, briefs=c.validate_briefs(self.root, data[3], self.policy))
        self.assertIn("Connection (hypothesis)", docs["docs/RESEARCH_RADAR.md"])
        self.assertIn("full adaptive operational theorem", docs["docs/RESEARCH_RADAR.md"])

    def test_research_summary_cannot_become_a_long_paper(self):
        self.write("research/tasks/2026-12-14-example.json", self.task())
        brief = self.brief(); brief["summary"] = "word " * 181
        self.write("research/briefs/2026-12-14-example.json", brief)
        self.assert_rejected("Keep the research brief short")

    def test_research_summary_cannot_point_to_an_unrelated_task(self):
        brief = self.brief()
        self.write("research/briefs/2026-12-14-example.json", brief)
        self.assert_rejected("unknown task")

    def test_reservation_creates_starting_summary(self):
        self.policy.update(briefs_required=True, legacy_brief_tasks=[])
        self.write("research/coordination.json", self.policy)
        head = self.commit()
        self.write(".git/research-preflight.json", {"captured_utc": c.timestamp(), "fetched": True,
            "head": head, "remote_reservations": []})
        args = SimpleNamespace(id="2026-12-14-new", branch="formalize/2026-12-14-new",
            owner="ChatGPT: test owner", purpose="A bounded task with a verifiable outcome.",
            paper=["example"], claim=["main"], path=["Extensions/New.lean"],
            acceptance=["Compile and audit the exact intended statement."])
        path = c.new_task(args, self.root)
        self.assertEqual(c.read_json(path)["brief"], args.id)
        self.assertEqual(c.read_json(self.root / "research/briefs/2026-12-14-new.json")["result_kind"], "ongoing")
        c.check(self.root)

    def test_summary_requirement_cannot_be_disabled_or_grandfathered_away(self):
        self.policy.update(briefs_required=True, legacy_brief_tasks=[])
        self.write("research/coordination.json", self.policy)
        base = self.commit()
        self.policy["briefs_required"] = False
        self.write("research/coordination.json", self.policy)
        with self.assertRaisesRegex(ValueError, "cannot be disabled"):
            c.check(self.root, base=base)
        self.policy.update(briefs_required=True, legacy_brief_tasks=["2026-12-14-example"])
        self.write("research/coordination.json", self.policy)
        self.write("research/tasks/2026-12-14-example.json", self.task())
        with self.assertRaisesRegex(ValueError, "cannot bypass research summaries"):
            c.check(self.root, base=base)

    def prepare_brief_creation(self):
        self.policy.update(briefs_required=True, legacy_brief_tasks=[])
        self.write("research/coordination.json", self.policy)
        head = self.commit()
        self.write(".git/research-preflight.json", {"captured_utc": c.timestamp(), "fetched": True,
            "head": head, "remote_reservations": []})
        return SimpleNamespace(id="2026-12-14-new", branch="formalize/2026-12-14-new",
            owner="ChatGPT: test owner", purpose="A bounded task with a verifiable outcome.",
            paper=["example"], claim=["main"], path=["Extensions/New.lean"],
            acceptance=["Compile and audit the exact intended statement."])

    @mock.patch.object(c, "ENFORCE_COORDINATION", True)
    def test_own_summary_is_an_implicit_reserved_path(self):
        self.policy.update(briefs_required=True, legacy_brief_tasks=[])
        self.write("research/coordination.json", self.policy)
        first = self.task(); first["brief"] = first["id"]
        second = self.task("2026-12-14-second", "research/briefs/2026-12-14-example.json")
        second["brief"] = second["id"]
        for task in (first, second):
            self.write("research/tasks/" + task["id"] + ".json", task)
            self.write("research/briefs/" + task["id"] + ".json", self.brief(task["id"]))
        self.assert_rejected("Active path collision")
        self.assertEqual(c.read_json(self.root / "research/tasks/2026-12-14-example.json"), first)
        self.assertEqual(first["paths"], ["Extensions/NewProof.lean"])

    def test_new_reservation_respects_existing_implicit_summary_scope(self):
        args = self.prepare_brief_creation()
        existing = self.task(); existing["brief"] = existing["id"]
        self.write("research/tasks/2026-12-14-example.json", existing)
        self.write("research/briefs/2026-12-14-example.json", self.brief())
        args.path = ["research/briefs/2026-12-14-example.json"]
        with self.assertRaisesRegex(ValueError, "Active local scope overlaps"):
            c.new_task(args, self.root)
        self.assertFalse((self.root / "research/tasks/2026-12-14-new.json").exists())
        self.assertFalse((self.root / "research/briefs/2026-12-14-new.json").exists())
        self.assertEqual(c.read_json(self.root / "research/briefs/2026-12-14-example.json"), self.brief())

    def test_prospective_summary_is_checked_against_local_reservations(self):
        args = self.prepare_brief_creation()
        existing = self.task(path="research/briefs"); existing["brief"] = existing["id"]
        self.write("research/tasks/2026-12-14-example.json", existing)
        self.write("research/briefs/2026-12-14-example.json", self.brief())
        with self.assertRaisesRegex(ValueError, "Active local scope overlaps"):
            c.new_task(args, self.root)
        self.assertFalse((self.root / "research/tasks/2026-12-14-new.json").exists())
        self.assertFalse((self.root / "research/briefs/2026-12-14-new.json").exists())

    def test_summary_scopes_are_checked_for_remote_and_prospective_tasks(self):
        args = self.prepare_brief_creation()
        receipt_path = self.root / ".git/research-preflight.json"
        observed = c.read_json(receipt_path)
        for prospective in (False, True):
            with self.subTest(prospective=prospective):
                remote = self.task(path="research/briefs" if prospective else "Extensions/Remote.lean")
                remote["brief"] = remote["id"]
                observed["remote_reservations"] = [{"ref": "origin/formalize/2026-12-14-example",
                                                    "task": remote}]
                self.write(".git/research-preflight.json", observed)
                args.path = ["Extensions/New.lean"] if prospective else ["research/briefs/2026-12-14-example.json"]
                with self.assertRaisesRegex(ValueError, "Remote scope overlaps"):
                    c.new_task(args, self.root)
                self.assertFalse((self.root / "research/tasks/2026-12-14-new.json").exists())
                self.assertFalse((self.root / "research/briefs/2026-12-14-new.json").exists())

    def test_partial_initial_task_write_cleans_its_owned_record(self):
        args = self.prepare_brief_creation()
        task_path = self.root / "research/tasks/2026-12-14-new.json"
        original_open = Path.open
        class FailingWriter:
            def __init__(self, handle): self.handle = handle
            def __enter__(self): self.handle.__enter__(); return self
            def write(self, text):
                self.handle.write("{"); self.handle.flush()
                raise OSError("Simulated interrupted initial task write")
            def __exit__(self, *exc): return self.handle.__exit__(*exc)
        def intercepted(path, *a, **kw):
            handle = original_open(path, *a, **kw)
            return FailingWriter(handle) if path == task_path and a[0] == "x" else handle
        with mock.patch.object(Path, "open", intercepted):
            with self.assertRaisesRegex(OSError, "interrupted initial task write"):
                c.new_task(args, self.root)
        self.assertFalse(task_path.exists())
        self.assertFalse((self.root / "research/briefs/2026-12-14-new.json").exists())

    def test_concurrent_initial_task_is_preserved_when_exclusive_open_fails(self):
        args = self.prepare_brief_creation()
        task_path = self.root / "research/tasks/2026-12-14-new.json"
        original_open = Path.open
        def intercepted(path, *a, **kw):
            if path == task_path and a[0] == "x":
                with original_open(path, "w", encoding="utf-8") as handle:
                    handle.write("Preserve the other writer's task record.")
            return original_open(path, *a, **kw)
        with mock.patch.object(Path, "open", intercepted):
            with self.assertRaises(FileExistsError):
                c.new_task(args, self.root)
        self.assertEqual(task_path.read_text(), "Preserve the other writer's task record.")
        self.assertFalse((self.root / "research/briefs/2026-12-14-new.json").exists())

    def test_failed_brief_write_cleans_only_its_owned_partial_file(self):
        args = self.prepare_brief_creation()
        brief_path = self.root / "research/briefs/2026-12-14-new.json"
        original_open = Path.open
        class FailingWriter:
            def __init__(self, handle): self.handle = handle
            def __enter__(self): self.handle.__enter__(); return self
            def write(self, text):
                self.handle.write("{"); self.handle.flush()
                raise OSError("Simulated interrupted brief write")
            def __exit__(self, *exc): return self.handle.__exit__(*exc)
        def intercepted(path, *a, **kw):
            handle = original_open(path, *a, **kw)
            return FailingWriter(handle) if path == brief_path and a[0] == "x" else handle
        with mock.patch.object(Path, "open", intercepted):
            with self.assertRaisesRegex(OSError, "interrupted brief write"):
                c.new_task(args, self.root)
        self.assertFalse(brief_path.exists())
        self.assertFalse((self.root / "research/tasks/2026-12-14-new.json").exists())

    def test_concurrent_brief_is_preserved_when_exclusive_open_fails(self):
        args = self.prepare_brief_creation()
        brief_path = self.root / "research/briefs/2026-12-14-new.json"
        original_open = Path.open
        def intercepted(path, *a, **kw):
            if path == brief_path and a[0] == "x":
                with original_open(path, "w", encoding="utf-8") as handle:
                    handle.write("Preserve the other writer's file.")
            return original_open(path, *a, **kw)
        with mock.patch.object(Path, "open", intercepted):
            with self.assertRaises(FileExistsError):
                c.new_task(args, self.root)
        self.assertEqual(brief_path.read_text(), "Preserve the other writer's file.")
        self.assertFalse((self.root / "research/tasks/2026-12-14-new.json").exists())


if __name__ == "__main__":
    unittest.main()
