import unittest
from tools import submission as sub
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
            self.assertIn("Claude Fable 5.2",data["ai_provenance"]["models"])
            self.assertTrue({"terms_accepted","parent_email","birth_month","birth_year",
                             "private_review","api_key"}.isdisjoint(data))

    def test_mismatched_citations(self):
        article = (ROOT/"papers/ports.tex").read_text(encoding="utf-8")
        bib = (ROOT/"papers/ports.bib").read_text(encoding="utf-8")
        for value in (bib+bib,bib.replace("rado,","unrelated,"),
                      bib.replace("2211.02525","2211.00001"),
                      bib.replace("10.1287/moor.8.4.538","10.1287/moor.8.4.540"),""):
            with self.assertRaises(ValueError):
                sub.references(article,value)
