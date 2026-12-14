import unittest
import tempfile
from pathlib import Path
from unittest.mock import patch
from tools import submission as sub
from tools import papers
from tools.evidence import ROOT, readj, sha


class SubmissionFiles(unittest.TestCase):
    def test_exact_release(self):
        manifest = readj(ROOT/"papers/manifest.json")
        self.assertEqual(manifest["schema"], 2)
        book = readj(ROOT/"research/registry.json")
        for key, entry in book["papers"].items():
            record = manifest["papers"][key]
            tex = ROOT/"papers"/(key+".tex")
            d = sub.track(key,entry,tex,False)
            self.assertEqual(record["assembled_tex_sha256"],sha(tex))
            self.assertEqual(record["pdf_sha256"],sha(tex.with_suffix(".pdf")))
            for k,v in d.items():
                self.assertEqual(record[k],v)
            data = readj(tex.with_suffix(".json"))
            self.assertEqual(data["authors"], ["Willy Nilsson"])
            self.assertEqual("Claude Fable 5.2" in data["ai_provenance"]["models"],
                             bool(entry.get("claude_contribution")))
            self.assertTrue({"terms_accepted","parent_email","birth_month","birth_year",
                             "private_review","api_key"}.isdisjoint(data))
            self.assertEqual(papers.copy_assets(entry, ROOT/"papers", False),
                             record.get("assets", {}))

    def test_published_figure_mismatch_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root/"research/figure.pdf"
            source.parent.mkdir()
            source.write_bytes(b"first scientific figure")
            target = root/"papers"
            item = {"assets": {"figures/test.pdf": "research/figure.pdf"}}
            with patch.object(papers, "ROOT", root):
                record = papers.copy_assets(item, target)
                self.assertEqual(record["figures/test.pdf"]["sha256"], sha(source))
                (target/"figures/test.pdf").write_bytes(b"different scientific figure")
                with self.assertRaisesRegex(ValueError, "Stale manuscript asset"):
                    papers.copy_assets(item, target, False)
                with self.assertRaisesRegex(ValueError, "Unexpected manuscript asset"):
                    papers.copy_assets({"assets": {"../outside.pdf": "research/figure.pdf"}}, target)

    def test_mismatched_citations(self):
        article = (ROOT/"papers/ports.tex").read_text(encoding="utf-8")
        bib = (ROOT/"papers/ports.bib").read_text(encoding="utf-8")
        for value in (bib+bib,bib.replace("rado,","unrelated,"),
                      bib.replace("2211.02525","2211.00001"),
                      bib.replace("10.1287/moor.8.4.538","10.1287/moor.8.4.540"),""):
            with self.assertRaises(ValueError):
                sub.references(article,value)

    def test_title_only_false_positive(self):
        from tools.references import evaluate
        bib = "@misc{note,\n  title = {Research article}\n}\n"
        data = {"citation_summary":{"lookup_failed":0},"passed":True,"unparsed_lines":[],
                "citations":[{"cite_key":"note","status":"verified",
                              "doi":"10.1234/other","resolved_title":"Unrelated","similarity":.92}]}
        self.assertIn("note (inferred match)",evaluate(bib,data)["needs_attention"])
        data["citations"][0]["status"]="unresolved"
        self.assertEqual(evaluate(bib,data)["unindexed_sources"],["note"])
        bib = "@article{note,\n  doi = {10.1234/test}\n}\n"
        self.assertEqual(evaluate(bib,data)["unresolved_identifiers"],["note"])
        data["citations"][0]["status"]="verified"
        self.assertIn("note (identifier changed)",evaluate(bib,data)["needs_attention"])
        data["citations"][0]["doi"]="10.1234/TEST"
        data["citations"][0]["resolved_title"]="Research article"
        self.assertEqual(evaluate(bib,data)["matched"],["note"])
