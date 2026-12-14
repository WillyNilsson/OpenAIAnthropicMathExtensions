import json
import unittest
from copy import deepcopy
from tools import evidence as e
from tools.diagnostics import replace_table
from tools.papers import safe
from diagnostics.relay import exhaustive
from diagnostics.tree import price


class Records(unittest.TestCase):
    def setUp(self):
        self.row = {"module":"Extensions.Example", "name":"Extensions.demo",
                    "statement":"∀ n : Nat, n = n", "axioms":[]}
        self.kernel = "replaying Extensions with --fresh\nFresh replay passed\n"
        self.book = {"schema":1, "papers":{"example":{"issue":1, "title":"Test", "area":"Arithmetic",
            "short":"Test", "subtitle":"Example", "claims":["demo", "b"], "checks":["tiny"]}},
            "claims":{"demo":{"title":"A", "kind":"lean", "scope":"integers",
                              "formal":["Extensions.demo"]},
                      "b":{"title":"B", "kind":"partial", "scope":"more", "uses":["demo"]}}}

    def parse(self, item=None, total=1, kernel=None, modules=None):
        return e.parse_audit("AUDIT " + json.dumps(item or self.row) + f"\nTOTAL {total}\n",
                             self.kernel if kernel is None else kernel, modules or {"Extensions.Example"})

    def test_log_denials(self):
        self.assertIn("Extensions.demo", self.parse())
        for kw in [{"total":2}, {"kernel":""}, {"kernel":"Fresh replay passed"},
                   {"modules":{"Extensions.Example","Extensions.Lost"}},
                   {"item":{**self.row,"statement":""}},
                   {"item":{**self.row,"axioms":["sorryAx"]}}]:
            with self.subTest(kw=kw), self.assertRaises(ValueError):
                self.parse(**kw)
        with self.assertRaises(ValueError):
            json.loads('{"a":1,"a":2}', object_pairs_hook=e.unique)

    def test_invalid_claims(self):
        def run(book):
            e.validate(book,self.parse(),["example"],["tiny"])
        run(self.book)
        for key, patch in [
                ("b",{"uses":["b"]}), ("b",{"uses":["missing"]}),
                ("b",{"kind":"lean"}), ("b",{"uses":[]}),
                ("b",{"kind":"lean","formal":["Extensions.demo"],"uses":[]}),
                ("demo",{"formal":["Extensions.wrong"]}),
                ("demo",{"scope":""}), ("demo",{"kind":"written"})]:
            b = deepcopy(self.book)
            b["claims"][key].update(patch)
            with self.subTest(patch=patch), self.assertRaises(ValueError):
                run(b)

    def test_lean_pins(self):
        e.pins()
        self.assertTrue(e.modules())

    def test_upstream_receipts(self):
        examples = e.readj(e.ROOT/"research/upstream.json")
        for key, item in examples.items():
            with self.subTest(key=key):
                e.verify_linked(key,item)
                wrong = deepcopy(item)
                wrong["audit"] += "unexpected"
                with self.assertRaises(ValueError):
                    e.verify_linked(key,wrong)
                other = deepcopy(item)
                other["inputs"][next(iter(other["inputs"]))] = "0"*64
                self.assertFalse(e.verify_linked(key,other))

    def test_typesetting_guards(self):
        self.assertEqual(safe(r"50%_#"),r"50\%\_\#")
        with self.assertRaises(ValueError):
            replace_table("no markers", "tree", {})

    def test_small_known_examples(self):
        self.assertEqual(price(8)["independent"], 15)
        self.assertEqual(price(8)["equal"], 14)
        self.assertEqual(exhaustive(2, 6)["positive_graph_k_p_triples"],2575)
        self.assertEqual(exhaustive(2, 6, forbid_leaf=True)["positive_graph_k_p_triples"],1695)

    def test_paper_maps_preserve_parent_scope_and_exact_types(self):
        data = {"registry": self.book, "audit": self.parse(), "base_commit": "a" * 40,
                "sources": {"example": "b" * 64}, "lean": {"inputs": {"Extensions/Example.lean": "c" * 64}},
                "toolchain": "test pinned toolchain", "revisions": {}, "linked": {}}
        mapping = e.paper_maps(data)["example"]
        claims = {c["id"]: c for c in mapping["claims"]}
        self.assertEqual(claims["b"]["kind"], "partial")
        self.assertEqual(claims["b"]["compiled_declarations"], [])
        self.assertEqual(claims["demo"]["compiled_declarations"][0]["statement"], self.row["statement"])
        self.assertEqual(claims["demo"]["compiled_declarations"][0]["name"], "Extensions.demo")

    def test_paper_maps_include_dependencies_without_foreign_claims(self):
        book = deepcopy(self.book)
        book["papers"]["example"]["claims"] = ["b"]
        book["claims"]["foreign"] = {"kind": "written", "scope": "Another paper only", "title": "Foreign"}
        data = {"registry": book, "audit": self.parse(), "base_commit": "a" * 40,
                "sources": {"example": "b" * 64}, "lean": {"inputs": {}},
                "toolchain": "test", "revisions": {}, "linked": {}}
        claims = {c["id"]: c for c in e.paper_maps(data)["example"]["claims"]}
        self.assertEqual(set(claims), {"demo", "b"})
        self.assertFalse(claims["demo"]["direct_paper_claim"])
        self.assertTrue(claims["b"]["direct_paper_claim"])
