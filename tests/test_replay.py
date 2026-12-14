"""Fail before publication if the external checker would see a different project."""
from pathlib import Path
import unittest
from unittest.mock import patch
from tools import evidence as e
import verify


class Replay(unittest.TestCase):
    def test_sandbox_entry_points(self):
        plan = e.readj(e.ROOT/"certxiv.json")
        self.assertEqual(plan, {"checks": [{"run":"verify.py","timeout_seconds":180}]})
        self.assertEqual((e.ROOT/"verify.py").resolve(), Path(verify.__file__).resolve())
        e.pins()
        for suite in ("primes", "logarithms"):
            base = e.ROOT/"bridges"/suite
            for name in ("lean-toolchain", "lakefile.toml"):
                self.assertFalse((base/name).exists())
                self.assertTrue((base/(name+".in")).is_file())

    def test_stale_results_rejected(self):
        numbers = e.readj(e.ROOT/"research/expected.json")
        numbers["tree"]["target"] = "modified"
        with self.assertRaisesRegex(ValueError, "differs"):
            verify.verify(numbers)

    def test_tables_checked_even_with_matching_numbers(self):
        numbers = e.readj(e.ROOT/"research/expected.json")
        with patch.object(verify,"replace_table",return_value="stale"), patch("builtins.print"):
            with self.assertRaisesRegex(ValueError,"table"):
                verify.verify(numbers)

    def test_written_paper_does_not_invent_numerical_evidence(self):
        numbers = e.readj(e.ROOT/"research/expected.json")
        book = e.readj(e.ROOT/"research/registry.json")
        book["papers"]["written-only"] = {"issue": 99, "title": "Written proof", "checks": []}
        with patch.object(verify.json, "loads", return_value=book), patch("builtins.print"):
            verify.verify(numbers)

    def test_every_advertised_diagnostic_is_required(self):
        numbers = e.readj(e.ROOT/"research/expected.json")
        book = e.readj(e.ROOT/"research/registry.json")
        book["papers"]["tree"]["checks"].append("missing-diagnostic")
        with patch.object(verify.json, "loads", return_value=book), patch("builtins.print"):
            with self.assertRaisesRegex(ValueError, "Mismatch between papers and diagnostics"):
                verify.verify(numbers)
