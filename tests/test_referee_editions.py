import datetime as dt
import hashlib
import unittest
import json
import tempfile
from copy import deepcopy
from pathlib import Path
from unittest import mock
from tools import editions as e
from tools import referee as r

NOW = r.EXPIRES - dt.timedelta(days=1)
ENV = dict(GITHUB_REPOSITORY=r.REPO, GITHUB_REF='refs/heads/main',
           GITHUB_EVENT_NAME='workflow_dispatch', GITHUB_RUN_ATTEMPT='1',
           GITHUB_ACTOR='WillyNilsson', GITHUB_TRIGGERING_ACTOR='WillyNilsson',
           GITHUB_SHA='a'*40, GITHUB_RUN_ID='115', MATH_KEY='sk-'+'ant-'+'0'*43)
# These complete proof packets exceed the deliberately fixed review limits.
# Keep each rejection explicit; never truncate the manuscripts or proofs to fit.
OVERSIZED_COMPLETE_PAPERS = {"bell-formation", "repetition"}


class PublicSourceBounds(unittest.TestCase):
    def test_complete_index_boundary_preserves_hash_and_other_file_limits(self):
        self.assertEqual(e.MAX_PROOF_INDEX_BYTES, 2_000_000)
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            files = {
                "research/registry.json": json.dumps({"papers": {"boundary": {
                    "title": "Boundary", "claims": ["boundary"], "checks": []}}}),
                "research/expected.json": "{}",
                "research/upstream.json": "{}",
                "research/review-context.json": json.dumps({"schema": 1,
                    "as_of": "2026-12-14", "reading": {"boundary": {"status": "Test source."}},
                    "research": {"status": {"heading": "Test", "statement": "Fixture only.",
                        "limits": "No review claim.", "sources": [
                            {"url": "https://arxiv.org/abs/1112.5271"}]}}}),
                "notes/boundary.tex": "Boundary source.",
                "papers/boundary.bib": "@misc{boundary, title = {Boundary}}",
            }
            for name, text in files.items():
                path = root/name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8")
            digest = lambda path: hashlib.sha256((root/path).read_bytes()).hexdigest()
            manifest = {"inputs": {name: digest(name) for name in files
                                   if name.startswith("research/")},
                        "papers": {"boundary": {"note_sha256": digest("notes/boundary.tex"),
                            "modules": {}, "diagnostics": {},
                            "bibliography_sha256": digest("papers/boundary.bib")}}}
            index = root/"docs/theorems.md"
            index.parent.mkdir()
            marker = b'<a id="claim-boundary"></a>\nLast claim preserved.\n'
            raw = b"x"*(e.MAX_PROOF_INDEX_BYTES-len(marker)) + marker
            self.assertGreater(len(raw), 1_500_000)

            def save_index(content, expected=None):
                index.write_bytes(content)
                manifest["inputs"]["docs/theorems.md"] = (
                    hashlib.sha256(content).hexdigest() if expected is None else expected)
                (root/"papers/manifest.json").write_text(json.dumps(manifest), encoding="utf-8")

            with mock.patch.object(e, "ROOT", root):
                save_index(raw)
                name, request = e.packet_list("boundary")[0]
                self.assertEqual(name, "boundary")
                self.assertEqual(json.loads(request["messages"][0]["content"])["claims"],
                                 ["Last claim preserved."])
                save_index(raw, "0"*64)
                with self.assertRaisesRegex(ValueError, "Source release has changed"):
                    e.packet_list("boundary")
                save_index(raw+b"x")
                with self.assertRaisesRegex(ValueError, "File size limit"):
                    e.packet_list("boundary")
                save_index(raw)
                registry = root/"research/registry.json"
                registry.write_bytes(registry.read_bytes().ljust(500_001, b" "))
                manifest["inputs"]["research/registry.json"] = digest("research/registry.json")
                (root/"papers/manifest.json").write_text(json.dumps(manifest), encoding="utf-8")
                with self.assertRaisesRegex(ValueError, "File size limit"):
                    e.packet_list("boundary")

    def test_source_paths_still_reject_symlinks_and_escape(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)/"public"
            root.mkdir()
            source = root/"source.txt"
            source.write_text("Public source.", encoding="utf-8")
            link = root/"link.txt"
            link.symlink_to(source)
            outside = Path(directory)/"outside.txt"
            outside.write_text("Outside source.", encoding="utf-8")
            with mock.patch.object(e, "ROOT", root):
                for path in (link, outside, root/".."/"outside.txt"):
                    with self.subTest(path=path), self.assertRaisesRegex(
                            ValueError, "Public source file required"):
                        e.checked_text(path, limit=e.MAX_PROOF_INDEX_BYTES)

    def test_hyphenated_diagnostic_and_path_rejection(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            book = {"papers": {"boundary": {
                "title": "Boundary", "claims": ["boundary"], "checks": ["finite-check"]}}}
            files = {
                "research/registry.json": json.dumps(book),
                "research/expected.json": json.dumps({"finite-check": {"exact": True}}),
                "research/upstream.json": "{}",
                "research/review-context.json": json.dumps({"schema": 1,
                    "as_of": "2026-12-14", "reading": {"boundary": {"status": "Test source."}},
                    "research": {"status": {"heading": "Test", "statement": "Fixture only.",
                        "limits": "No review claim.", "sources": [
                            {"url": "https://arxiv.org/abs/1112.5271"}]}}}),
                "docs/theorems.md": '<a id="claim-boundary"></a>\nBoundary claim.\n',
                "notes/boundary.tex": "Boundary source.",
                "papers/boundary.bib": "@misc{boundary, title = {Boundary}}",
                "diagnostics/finite-check.py": "def check():\n    return {'exact': True}\n",
            }
            for name, text in files.items():
                path = root/name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8")
            digest = lambda path: hashlib.sha256((root/path).read_bytes()).hexdigest()
            manifest = {"inputs": {name: digest(name) for name in files
                                   if name.startswith(("research/", "docs/"))},
                        "papers": {"boundary": {"note_sha256": digest("notes/boundary.tex"),
                            "modules": {}, "diagnostics": {
                                "finite-check": digest("diagnostics/finite-check.py")},
                            "bibliography_sha256": digest("papers/boundary.bib")}}}

            def save_manifest():
                (root/"papers/manifest.json").write_text(json.dumps(manifest), encoding="utf-8")

            save_manifest()
            with mock.patch.object(e, "ROOT", root):
                request = e.packet_list("boundary")[0][1]
                body = json.loads(request["messages"][0]["content"])
                self.assertEqual(body["checked_examples"]["finite-check"], {
                    "observed": {"exact": True}, "source": files["diagnostics/finite-check.py"]})
                # Each changed registry remains hash-pinned; the diagnostic
                # validator, rather than a stale-release hash, must reject it.
                for bad in ("../tree", "/tmp/tree", "tree/other", "tree.py", "tree\n",
                            "--tree", "", "a"*42, "trée"):
                    book["papers"]["boundary"]["checks"] = [bad]
                    (root/"research/registry.json").write_text(json.dumps(book), encoding="utf-8")
                    manifest["inputs"]["research/registry.json"] = digest("research/registry.json")
                    save_manifest()
                    with self.subTest(diagnostic=bad), self.assertRaisesRegex(
                            ValueError, "^Unexpected diagnostic$"):
                        e.packet_list("boundary")


class Editions(unittest.TestCase):
    def setUp(self):
        self.refs = {e.slot(i):name+"c"*32 for i,name in enumerate(e.ORIGINAL_COMMITS,1)}
        self.packets=e.packet_list("tree-and-entropy")
        self.sent=[]
    def read(self,env):
        return dict(self.refs)
    def write(self,env,tag):
        ref=e.PREFIX+tag
        self.assertNotIn(ref,self.refs)
        self.refs[ref]=env["GITHUB_SHA"]
    def open(self):
        return e.open_round(ENV,NOW,self.read,self.write)
    def close(self,receipt,amount):
        e.settle(dict(ENV,EDITION_RECEIPT=receipt,ACCOUNTED=str(amount)),NOW,self.read,self.write)
    def reply(self,host,path,headers,data):
        self.assertEqual((host,path),('api.anthropic.com','/v1/messages'))
        self.assertNotIn("Authorization",headers)
        self.assertNotIn(ENV["MATH_KEY"],str(data))
        self.assertNotIn("tools",data)
        self.sent.append(data["messages"])
        return dict(model=r.MODEL,content=[{"type":"text","text":"Untrusted"}],
                    usage={"input_tokens":10000,"output_tokens":5000},stop_reason="end_turn")
    def test_roundtrip(self):
        receipt=self.open()
        results=[]
        called=e.perform(dict(ENV,EDITION_RECEIPT=receipt),self.packets,results.append,lambda:NOW,self.reply)
        self.assertEqual(called,760000)
        self.assertEqual(results[1]['estimated_micro_usd'],280000)
        self.assertNotIn("Untrusted",str(self.sent[1]))
        self.close(receipt,called)
        self.assertEqual(e.previous(self.refs),(1,760000))
        self.assertTrue(self.open().startswith("2:760000:"))
        with self.assertRaises(ValueError):
            self.close(receipt,called)
    def test_fail_closed(self):
        with self.assertRaises(ValueError):
            e.perform(ENV,self.packets,self.fail,lambda:NOW,self.fail)
        receipt=self.open()
        with self.assertRaises(ValueError):
            self.open()
        for bad in (0,-1,e.POOL+1,"bad"):
            with self.assertRaises(ValueError):
                self.close(receipt,bad)
        with self.assertRaises(ValueError):
            e.perform(dict(ENV,EDITION_RECEIPT=receipt),self.packets,self.fail,lambda:r.EXPIRES,self.fail)
        with self.assertRaises(ValueError):
            e.perform(dict(ENV,EDITION_RECEIPT=receipt,GITHUB_RUN_ATTEMPT="2"),
                      self.packets,self.fail,lambda:NOW,self.fail)
        with self.assertRaises(ValueError):
            e.perform(dict(ENV,EDITION_RECEIPT=receipt,GITHUB_RUN_ID="900"),
                      self.packets,self.fail,lambda:NOW,self.fail)
        self.close(receipt,e.POOL)
        with self.assertRaises(ValueError):
            self.open()
    def test_only_one_call_fits(self):
        self.close(self.open(),e.POOL-e.MAX_HOLD)
        receipt=self.open()
        amount=e.perform(dict(ENV,EDITION_RECEIPT=receipt),self.packets,lambda _:None,lambda:NOW,self.reply)
        self.assertEqual(len(self.sent),1)
        self.close(receipt,amount)
        with self.assertRaises(ValueError):
            self.open()
    def test_bad_baseline_and_no_injection(self):
        self.assertEqual(e.HISTORIC+e.POOL,99_000_000)
        self.assertEqual(e.MAX_HOLD,11_120_000)
        self.assertGreaterEqual(e.HISTORIC,r.RESERVE+sum(v for _,v in e.PRIOR)+5*e.BUFFER)
        for spec in ("../.env","tree-and-tree","bogus","tree;ls","$var"):
            with self.assertRaises(ValueError):
                e.packet_list(spec)
        self.refs[e.slot(2)]='0'*40
        with self.assertRaises(ValueError):
            self.open()

    def test_receipt_requires_complete_stream(self):
        def event(typ,**data):
            return b"data: "+json.dumps(dict(type=typ,**data)).encode()+b"\n"
        transcript = [
            event("message_start",message=dict(model=r.MODEL,content=[],usage=dict(
                input_tokens=11000,output_tokens=1,cache_creation_input_tokens=0))),
            event("content_block_start",index=0,content_block=dict(type="thinking")),
            event("content_block_delta",index=0,delta=dict(type="thinking_delta",thinking="private")),
            event("content_block_stop",index=0),
            event("content_block_start",index=1,content_block=dict(type="text",text="A")),
            event("content_block_delta",index=1,delta=dict(type="text_delta",text="B")),
            event("content_block_stop",index=1),
            event("message_delta",delta={},usage=dict(output_tokens=44000)),
            event("message_delta",delta=dict(stop_reason="end_turn"),usage=dict(output_tokens=45000)),
            event("message_stop")]
        answer=e.read_message(transcript)
        self.assertEqual(answer["content"],[{"type":"text","text":"AB"}])
        self.assertNotIn("private",str(answer))
        self.assertEqual(answer["usage"]["input_tokens"],11000)
        self.assertEqual(answer["usage"]["output_tokens"],45000)
        for incomplete in (transcript[:-1],transcript[:7]+transcript[-1:],
                           transcript[:-1]+[event("error"),transcript[-1]]):
            with self.assertRaises(ValueError):
                e.read_message(incomplete)

    def test_high_effort_cap(self):
        self.assertEqual(e.REVIEW_OUTPUT,65536)
        self.assertEqual(e.MAX_COST,11_010_048)
        self.assertGreaterEqual(e.MAX_HOLD,e.MAX_COST+e.BUFFER)
        payload=self.packets[0][1]
        self.assertEqual(payload["output_config"],{"effort":"high"})
        self.assertTrue(payload["stream"])
        env=dict(ENV,EDITION_RECEIPT=self.open())
        for unsafe in (dict(payload,max_tokens=65537),dict(payload,stream=False),
                       dict(payload,tools=["any"]),dict(payload,output_config={"effort":"low"})):
            with self.assertRaises(ValueError):
                e.perform(env,[("tree",unsafe)],self.fail,lambda:NOW,self.fail)

    def test_material_packing_boundary(self):
        self.assertEqual(e.MAX_MATERIAL_BYTES,544_000)
        self.assertEqual(e.MAX_REQUEST_BYTES,600_000)
        self.assertLess(e.MAX_REQUEST_BYTES,r.WINDOW)
        payload=deepcopy(self.packets[0][1])
        payload["messages"][0]["content"]="a"*e.MAX_MATERIAL_BYTES
        e.check_packet_bounds(payload)
        payload["messages"][0]["content"]+="a"
        with self.assertRaisesRegex(ValueError,"public material limit"):
            e.check_packet_bounds(payload)
        # Count UTF-8 bytes, not Unicode code points.
        payload["messages"][0]["content"]="é"*(e.MAX_MATERIAL_BYTES//2+1)
        self.assertLess(len(payload["messages"][0]["content"]),e.MAX_MATERIAL_BYTES)
        with self.assertRaisesRegex(ValueError,"public material limit"):
            e.check_packet_bounds(payload)

    def test_serialized_packing_boundary_and_unicode(self):
        payload=deepcopy(self.packets[0][1])
        padding=e.MAX_REQUEST_BYTES-len(json.dumps(payload).encode())
        payload["system"]+="a"*padding
        self.assertEqual(len(json.dumps(payload).encode()),e.MAX_REQUEST_BYTES)
        e.check_packet_bounds(payload)
        payload["system"]+="a"
        with self.assertRaisesRegex(ValueError,"Serialized request"):
            e.check_packet_bounds(payload)
        payload=deepcopy(self.packets[0][1])
        payload["messages"][0]["content"]="é"*(e.MAX_MATERIAL_BYTES//2)
        self.assertEqual(len(payload["messages"][0]["content"].encode()),e.MAX_MATERIAL_BYTES)
        # ASCII escaping on the actual Fable wire can exceed the second bound
        # even when the raw UTF-8 material fits exactly.
        with self.assertRaisesRegex(ValueError,"Serialized request"):
            e.check_packet_bounds(payload)

    def test_oversized_later_packet_stops_before_transport(self):
        env=dict(ENV,EDITION_RECEIPT=self.open())
        for field in ("material","request"):
            with self.subTest(field=field):
                packets=deepcopy(self.packets)
                bad=packets[-1][1]
                if field=="material":
                    bad["messages"][0]["content"]="a"*(e.MAX_MATERIAL_BYTES+1)
                else:
                    bad["system"]="a"*e.MAX_REQUEST_BYTES
                transport=mock.Mock(side_effect=AssertionError("Unexpected transport"))
                save=mock.Mock()
                with self.assertRaises(ValueError):
                    e.perform(env,packets,save,lambda:NOW,transport)
                transport.assert_not_called()
                save.assert_not_called()

    def test_oversized_material_stops_before_reservation(self):
        with mock.patch.object(e,"MAX_MATERIAL_BYTES",1), \
             mock.patch.object(e,"open_round") as reserve, \
             mock.patch.object(e,"perform") as perform, \
             mock.patch.object(e,"output"), \
             mock.patch("sys.argv",["editions","--stage","reserve","--papers","tree"]):
            with self.assertRaisesRegex(ValueError,"public material limit"):
                e.main()
            reserve.assert_not_called()
            perform.assert_not_called()

    def test_oversized_complete_paper_stops_before_reservation_and_transport(self):
        specs = [*sorted(OVERSIZED_COMPLETE_PAPERS),
                 *("tree-and-" + name for name in sorted(OVERSIZED_COMPLETE_PAPERS)),
                 "all"]
        for stage in ("reserve", "review"):
            for spec in specs:
                with self.subTest(stage=stage, papers=spec), \
                     mock.patch.object(e, "open_round") as reserve, \
                     mock.patch.object(e, "perform") as perform, \
                     mock.patch.object(e.http.client, "HTTPSConnection") as network, \
                     mock.patch.object(e, "output") as output, \
                     mock.patch("sys.argv", ["editions", "--stage", stage, "--papers", spec]):
                    with self.assertRaisesRegex(ValueError, "^Packet exceeds public material limit$"):
                        e.main()
                    reserve.assert_not_called()
                    perform.assert_not_called()
                    network.assert_not_called()
                    output.assert_not_called()

    def complete_packet_for_assertions(self, name):
        """Inspect rejected material in tests while still invoking the real guard."""
        if name not in OVERSIZED_COMPLETE_PAPERS:
            returned_name, request = e.packet_list(name)[0]
            self.assertEqual(returned_name, name)
            e.check_packet_bounds(request)
            return request
        captured = []
        original_bounds = e.check_packet_bounds

        def capture_and_check(request):
            captured.append(request)
            original_bounds(request)

        with mock.patch.object(e, "check_packet_bounds", side_effect=capture_and_check):
            with self.assertRaisesRegex(ValueError, "^Packet exceeds public material limit$"):
                e.packet_list(name)
        self.assertEqual(len(captured), 1)
        self.assertGreater(len(captured[0]["messages"][0]["content"].encode("utf-8")),
                           e.MAX_MATERIAL_BYTES)
        return captured[0]

    def test_complete_sources_preserved_with_explicit_oversized_rejection(self):
        manifest=json.loads((e.ROOT/"papers/manifest.json").read_text(encoding="utf-8"))
        index=(e.ROOT/"docs/theorems.md").read_text(encoding="utf-8")
        self.assertLessEqual(OVERSIZED_COMPLETE_PAPERS, set(manifest["papers"]))
        for name in manifest["papers"]:
            with self.subTest(paper=name):
                request = self.complete_packet_for_assertions(name)
                body=json.loads(request["messages"][0]["content"])
                self.assertEqual(body["source"],(e.ROOT/"notes"/(name+".tex")).read_text(encoding="utf-8"))
                sources=body["portable_lean_sources"]
                expected=set(manifest["papers"][name]["modules"])
                if name=="advantage":
                    expected.add("Extensions/Duo.lean")
                self.assertEqual(set(sources),expected)
                for path,source in sources.items():
                    self.assertEqual(source,(e.ROOT/path).read_text(encoding="utf-8"))
                for fragment in body["claims"]:
                    for alias,full in reversed(list(body.get("claim_abbreviations",{}).items())):
                        fragment=fragment.replace(alias,full)
                    self.assertIn(fragment,index)
        with self.assertRaisesRegex(ValueError, "^Packet exceeds public material limit$"):
            e.packet_list("all")

    def test_numpy_excerpts(self):
        src=(e.ROOT/"tools/test_assistance.py").read_text(encoding="utf-8")
        graph=e.numpy_checks(src,"graph")
        other=e.numpy_checks(src,"assistance")
        for text in (graph,other):
            self.assertIn("def check(",text)
            self.assertIn("import numpy as np",text)
            self.assertNotIn("def main(",text)
        self.assertIn("def filtered_tie_check(",graph)
        self.assertIn("def qubit_basis(",graph)
        self.assertIn("def rank_envelope(",other)
        self.assertNotIn("def rank_envelope(",graph)

    def test_lossless_proof_index(self):
        for topic in ("graph","assistance"):
            record=json.loads(e.packet_list(topic)[0][1]["messages"][0]["content"])
            index=(e.ROOT/"docs/theorems.md").read_text(encoding="utf-8")
            self.assertTrue(record["claims"])
            for fragment in record["claims"]:
                for k,v in record["claim_abbreviations"].items():
                    fragment=fragment.replace(k,v)
                self.assertIn(fragment,index)
        with self.assertRaises(ValueError):
            e.compact_claims(["Conflicting Ex. abbreviation"])

    def test_claim_aliases_survive_sorted_json_and_reject_collisions(self):
        records=[f"Extensions.Module{i}.theorem [DecidableEq α]\n"
                 f"(../Extensions/Module{i}.lean)" for i in range(12)]
        records.append("Extensions.rootConstant\n"
                       "Axioms used — Classical.choice, Quot.sound, propext")
        claims,legend=e.compact_claims(records,extra_aliases=True)
        self.assertIn("N10.",legend)
        self.assertEqual(legend["DEq"],"DecidableEq")
        packed=json.loads(json.dumps({"claims":claims,"legend":legend},sort_keys=True))
        entries=list(packed["legend"].items())
        for order in (entries,list(reversed(entries))):
            recovered=[]
            for fragment in packed["claims"]:
                for alias,full in order:
                    fragment=fragment.replace(alias,full)
                recovered.append(fragment)
            self.assertEqual(recovered,records)
        for collision in ("N0.","DEq"):
            with self.subTest(alias=collision), self.assertRaisesRegex(ValueError,"Claim alias conflicts"):
                e.compact_claims([records[0]+" "+collision],extra_aliases=True)

    def test_scoped_premises(self):
        manifest=json.loads((e.ROOT/"papers/manifest.json").read_text(encoding="utf-8"))
        for key in manifest["papers"]:
            req = self.complete_packet_for_assertions(key)
            body = json.loads(req["messages"][0]["content"])
            self.assertIn("Do not reject",req["system"])
            self.assertIn("precise unsupported step",req["system"])
            self.assertNotIn("tools",req)
            self.assertIn("status",body["research_context"]["records"])
            self.assertIn("title = {",body["bibliography"])
            self.assertEqual("upstream_ledger" in body,key in {"arrays","entropy","laws","fields"})
            if key=="arrays":
                sources = body["upstream_ledger"]["application_sources"]
                self.assertIn("schoenfeldBoundStrict_iff_riemannHypothesis.mpr",
                              sources["bridges/primes/CertifiedAlphabet.lean"])
                self.assertIn("rho",body["research_context"]["records"])
            if key=="entropy":
                records = body["research_context"]["records"]
                self.assertIn("schanuel",records)
                self.assertIn("algebraicIndependent_logarithms",records["logarithms"]["statement"])
                self.assertIn("LogApplication.capacityVariance",body["upstream_ledger"]["checks"])
                self.assertIn("LogApplication.matrix",body["upstream_ledger"]["checks"])
            if key in {"laws","fields"}:
                self.assertTrue(any(x.endswith(".algebraicIndependent_logarithms")
                                    for x in body["upstream_ledger"]["checks"]))
            if key=="rectangles":
                self.assertIn("excludes",body["research_context"]["records"]["arithmetic"]["limits"])

    def test_unpinned_context_is_rejected(self):
        db = json.loads((e.ROOT/"research/review-context.json").read_text(encoding="utf-8"))
        for url in ["https://github.com/x/y/blob/main/unpinned", "https://arxiv.org/abs/test?key=1",
                    "file:///tmp/body","https://example.net/test"]:
            changed = deepcopy(db)
            changed["research"]["status"]["sources"][0]["url"] = url
            with self.assertRaises(ValueError):
                e.review_context(changed,"tree")
