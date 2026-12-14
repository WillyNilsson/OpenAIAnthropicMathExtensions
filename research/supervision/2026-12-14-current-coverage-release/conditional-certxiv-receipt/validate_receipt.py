#!/usr/bin/env python3
"""Validate already downloaded public edition evidence; performs no network action."""
import collections
import datetime
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent

def load(name):
    return json.loads((HERE / name).read_text())

def sha(data):
    return hashlib.sha256(data).hexdigest()

def dump(name, value):
    (HERE / name).write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")

paper = load("paper-record.json")
edition = load("edition-evidence.json")
scan = load("job-ead8ef9bc02f-report.json")
replay = load("job-168113a27555.json")
prepared = json.loads((HERE.parent / "venue-policy-review/certxiv-preview-payload.json").read_text())
source = prepared["manuscript_text"].encode()
assert source.endswith(b"\n") and not source.endswith(b"\n\n")
archived_text = source[:-1]
assert sha(archived_text) == edition["manuscript_sha256"]
assert sha((HERE / "article.pdf").read_bytes()) == edition["pdf_sha256"] == "9e6ae3964747453577d7764332361e8ff0c9141287cd5098bc2300b8ed8d4e12"
fields = ["title", "authors", "abstract", "source_repo_url", "license_url"]
assert all(paper[field] == prepared[field] for field in fields)
assert paper["ai_provenance"]["author_orcid"] == prepared["author_orcid"]
assert scan["commit_sha"] == "48c7d9b547d6457355599e21167b38c0153d98e4"
expected = {claim["key"]: claim for claim in prepared["claim_mappings"]}
assert len(paper["claims"]) == len(expected) == 19
checks = []
for claim in paper["claims"]:
    original = expected[claim["claim_key"]]
    evidence = claim["evidence"]
    passage = evidence["passage"]
    comparisons = {
        "statement": claim["statement"] == original["statement"],
        "declaration": claim["lean_declaration"] == original["declaration"],
        "quote": passage["quote"] == original["quote"],
        "dependencies": [d["key"] for d in evidence["dependencies"]] == original["dependencies"],
        "assumptions": evidence.get("assumptions", []) == original["assumptions"],
        "background": [d["key"] for d in evidence.get("background", [])] == original["background"],
        "falsifier": evidence.get("invalidated_by") == original["invalidated_by"],
        "utf8_byte_range": archived_text[passage["start_byte"]:passage["end_byte"]] == original["quote"].encode(),
        "source_digest": evidence["manuscript_sha256"] == edition["manuscript_sha256"]
    }
    assert all(comparisons.values()), (claim["claim_key"], comparisons)
    checks.append({"key": claim["claim_key"], "all_prepared_fields_and_offsets_match": True,
                   "passage_status": evidence["passage_status"], "verified": claim["verified"],
                   "evidence_scope": claim["evidence_scope"]})

receipt = {
    "receipt_created_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "public_snapshot_times": [item["retrieved_at_utc"] for item in load("fetch-receipt.json")],
    "paper_id": paper["id"], "version": edition["version"],
    "version_url": "https://certxiv.org" + edition["version_url"],
    "first_published_at": edition["published_at"],
    "published_title_authors_abstract_repository_license_match_prepared": True,
    "public_orcid_matches": True,
    "pdf": {"bytes": (HERE / "article.pdf").stat().st_size, "sha256": edition["pdf_sha256"],
            "byte_identical_to_reviewed_pdf": True},
    "manuscript": {"reviewed_sha256": sha(source), "reviewed_bytes": len(source),
                   "archived_sha256": edition["manuscript_sha256"], "archived_normalized_bytes": len(archived_text),
                   "digest_matches_reviewed_tex_with_only_final_LF_removed": True,
                   "source_identity_basis": "Public edition digest and all nineteen exact quoted UTF-8 ranges; full archived TeX was not separately downloaded."},
    "source_scan": {"job_id": "job-ead8ef9bc02f", "status": scan["status"],
                    "commit_sha": scan["commit_sha"], "matches_reviewed_main": True,
                    "files_hashed_by_venue": scan["inspection"]["file_count"],
                    "lean_files_observed_by_venue": scan["inspection"]["lean_file_count"],
                    "merkle_root": scan["merkle_root"],
                    "source_merkle_independently_recomputed": False,
                    "source_scan_is_kernel_replay": False},
    "existing_kernel_replay": {key: replay.get(key) for key in
        ["job_id", "runner_kind", "status", "terminal", "commit_sha", "earned_tcb", "created_at", "started_at", "finished_at", "status_url", "poll_after_seconds"]},
    "current_tcb": paper["tcb_grade"], "declared_tcb": paper["declared_tcb"],
    "declared_tier_unmet": paper["declared_tier_unmet"],
    "standing_declaration_checks": len(edition["declaration_checks"]),
    "claim_mappings": checks,
    "reference_records": paper["audit_report"]["citation_summary"],
    "reference_record_count_includes_rendered_bibliography_duplicates": True,
    "ai_review_status": paper["latest_review"]["status"],
    "editorial_notices": edition["notices"],
    "parser_section_labels": dict(collections.Counter(c["evidence"]["passage"]["section"] for c in paper["claims"])),
    "correction_needed": False,
    "conclusion": "The archived PDF, manuscript digest and nineteen claim mappings match the reviewed package. Preserve TCB-3 and unverified author-mapping status until the already queued venue replay supplies a result.",
    "public_api_scope_only": True, "account_or_browser_access": False,
    "private_revision_token_accessed_or_recorded": False,
    "new_replay_or_submission_requested": False,
    "documented_replay_capability": {
        "source": "https://certxiv.org/api/openapi.json",
        "job_status_route": "/api/v1/jobs/{job_id}",
        "scanned": "Source text scan only; no Lean build or kernel check and no earned tier.",
        "queued": "An existing replay is waiting to run; this snapshot contains no result or pinned build commit for it yet.",
        "proof_execution": "The public scan log says Lean build and kernel checks run separately on a single-use GitHub Actions machine.",
        "follow_up": "Read the existing public job respecting its returned poll_after_seconds. Do not request a second replay while this job is queued or running."
    }
}
dump("receipt.json", receipt)
files = sorted(path for path in HERE.iterdir() if path.is_file() and path.name != "MANIFEST.json")
dump("MANIFEST.json", {"format": 1, "public_only": True, "paper_id": paper["id"], "version": 1,
                       "files": [{"path": p.name, "bytes": p.stat().st_size, "sha256": sha(p.read_bytes())} for p in files]})
print(json.dumps({"pdf_exact": True, "tex_final_newline_normalization_only": True,
                  "claim_mappings_match": len(checks), "source_commit": scan["commit_sha"],
                  "existing_replay_status": replay["status"], "correction_needed": False,
                  "manifest_sha256": sha((HERE / "MANIFEST.json").read_bytes())}, indent=2))
