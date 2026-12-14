#!/usr/bin/env python3
"""Assemble public-only local review receipts; no remote action."""
import datetime
import hashlib
import json
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent / "conditional-current"
CACHE = HERE.parent / "policy-source-cache"

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def dump(name, data):
    (HERE / name).write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")

def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args], text=True).strip()

def starts_with_module_header(text):
    # A later `module` tactic is not the source-file module header.
    index = 0
    while index < len(text):
        if text[index].isspace():
            index += 1
        elif text.startswith("--", index):
            newline = text.find("\n", index)
            index = len(text) if newline == -1 else newline + 1
        elif text.startswith("/-", index):
            index += 2
            depth = 1
            while index < len(text) and depth:
                if text.startswith("/-", index):
                    depth += 1
                    index += 2
                elif text.startswith("-/", index):
                    depth -= 1
                    index += 2
                else:
                    index += 1
        else:
            return bool(re.match(r"module(?:\s|$)", text[index:]))
    return False

def main():
    head = git("rev-parse", "HEAD")
    assert head == "48c7d9b547d6457355599e21167b38c0153d98e4"
    assert not git("status", "--porcelain"), "Read-only source checkout changed"
    now = datetime.datetime.now(datetime.timezone.utc).isoformat()
    payload = json.loads((HERE / "certxiv-preview-payload.json").read_text())
    tex = payload["manuscript_text"]
    bib = payload["bibtex_text"]
    bib_keys = re.findall(r"@\w+\{([^,]+),", bib)
    rendered_keys = re.findall(r"\\bibitem\[\\citeproctext\]\{ref-([^}]+)\}", tex)
    body = tex.split(r"\section*{References}", 1)[0]
    counts = {
        key: body.count("{[}" + str(index) + "{]}")
        for index, key in enumerate(rendered_keys, 1)
    }
    assert len(bib_keys) == len(rendered_keys) == 12
    assert set(bib_keys) == set(rendered_keys)
    assert all(counts.values()), counts
    dump("bibliography-consistency.json", {
        "checked_at_utc": now,
        "source_commit": head,
        "paper_tex_sha256": hashlib.sha256(tex.encode()).hexdigest(),
        "bibliography_sha256": hashlib.sha256(bib.encode()).hexdigest(),
        "bibtex_entry_count": 12,
        "rendered_entry_count": 12,
        "key_sets_match_after_rendered_ref_prefix": True,
        "numbered_body_citation_occurrences": counts,
        "all_12_references_cited_in_body": True,
        "unresolved_registry_sources_retrieved": [
            {
                "cite_key": "OpenAIAreaLaw2026",
                "url": "https://github.com/openai/math/blob/main/preprints/A-two-dimensional-area-law-from-a-global-spectral-gap-September-24-2026/build/sections/04-conditional.tex",
                "git_blob_sha": "69f2a3de66754e5e54b6bfcdb24ca85ebe84fba3",
                "resolution": "Referenced public source file successfully retrieved; no bibliographic registry match claimed."
            },
            {
                "cite_key": "CompanionNetwork2026",
                "url": "https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/612f037c56b35f3f3ff63a318060444acd8fb944/notes/assistance.tex",
                "git_blob_sha": "fdd90ba64932be64003aa348968c4b33bbe22177",
                "resolution": "Exact pinned public source file successfully retrieved; no bibliographic registry match claimed."
            }
        ],
        "title_search_caveat": {
            "affected_duplicate_key": "ref-VanErvenEtAl2015",
            "correct_primary_urls": [
                "https://jmlr.org/papers/v16/vanerven15a.html",
                "https://arxiv.org/abs/1507.02592"
            ],
            "finding": "The original BibTeX entry resolved correctly through its arXiv identifier. The duplicate rendered entry received a loose title-only match; this is not adopted as the bibliography's identifier."
        },
        "manuscript_or_bibliography_modified": False
    })

    raw_audit = json.loads((CACHE / "conditional-reference-audit-response.json").read_text())
    audit = json.loads((HERE / "reference-audit-receipt.json").read_text())
    audit.update({
        "reference_check_passed": raw_audit["passed"],
        "unique_bibliographic_works": 12,
        "duplicate_rendered_bibliography_records": 12,
        "findings_by_rule": {
            rule: sum(f["rule"] == rule for f in raw_audit["findings"])
            for rule in sorted({f["rule"] for f in raw_audit["findings"]})
        },
        "returned_grade_not_adopted_as_publication_evidence": True,
        "caveat_receipt": "bibliography-consistency.json"
    })
    dump("reference-audit-receipt.json", audit)

    tracked = git("ls-files", "*.lean").splitlines()
    file_stats = []
    for path in tracked:
        text = (ROOT / path).read_text()
        file_stats.append({
            "path": path,
            "physical_lines": len(text.splitlines()),
            "module_header_detected": starts_with_module_header(text)
        })
    root_licenses = [path for path in git("ls-files").splitlines()
                     if "/" not in path and re.match(r"(?i)^(LICENSE|LICENCE|COPYING|UNLICENSE|OFL)(\.|$)", path)]
    public_policy_sources = []
    for item in json.loads((CACHE / "fetch-index.json").read_text()):
        if "sha256" in item:
            public_policy_sources.append(item)
    for name, url in [
        ("certxiv-openapi.json", "https://certxiv.org/api/openapi.json"),
        ("PalomarPolicy-CONTRIBUTING.md", "https://github.com/PalomarRegistry/PalomarPolicy/blob/948d98a183daabdf3936c9524d3900ebe896d790/CONTRIBUTING.md"),
        ("PalomarPolicy-specification.md", "https://github.com/PalomarRegistry/PalomarPolicy/blob/948d98a183daabdf3936c9524d3900ebe896d790/docs/specification.md"),
        ("PalomarSubmission-toolchains.json", "https://github.com/PalomarRegistry/PalomarSubmission/blob/e54accd4d2753bddebc7a485cad6f6ca73ec6df5/toolchains.json")
    ]:
        public_policy_sources.append({"key": name, "url": url, "sha256": sha(CACHE / name)})

    policy = {
        "checked_date": "2026-12-14",
        "receipt_created_at_utc": now,
        "public_sources": public_policy_sources,
        "certxiv": {
            "legal_last_updated": "2026-12-10",
            "publication_type": "journal article",
            "publication_elsewhere": "Nonexclusive; expressly allowed by section 4.8, subject to the other venue's own policies and rights.",
            "reader_license_choices": ["CC BY 4.0", "CC BY-SA 4.0", "CC BY-NC-SA 4.0", "CC BY-NC-ND 4.0", "certXiv perpetual non-exclusive license to distribute 1.0", "CC0 1.0"],
            "intended_article_license": "CC-BY-4.0",
            "later_versions_keep_reader_license": True,
            "article_license_does_not_relicense_repository": True,
            "author_metadata_descriptive_details": "CC0 1.0 under the author agreement",
            "preview_authentication": {"authorConnection": ["author"]},
            "submit_authentication_alternatives": [{"authorSession": []}, {"authorConnection": ["author"]}],
            "public_mcp_tool_count": 15,
            "public_mcp_author_preview_tool": False,
            "anonymous_preview_browser_approval_route_documented": False,
            "rest_preview_resolves_pdf_to": "resolved_pdf_base64",
            "rest_preview_returns_submission_id_or_approval_url": False,
            "author_mcp_private_draft_then_human_approval": True,
            "new_article_proof_commit_field": False,
            "pdf_commit_pins_attachment_only": True,
            "maximum_author_claim_mappings": 64,
            "maximum_exact_quote_utf8_bytes": 1024,
            "maximum_uploaded_pdf_size_as_documented": "25 MB",
            "author_mapping_is_not_venue_verification": True
        },
        "palomar": {
            "policy_head": "948d98a183daabdf3936c9524d3900ebe896d790",
            "policy_head_commit_date": "2026-12-10T21:52:24Z",
            "pipeline_head": "e54accd4d2753bddebc7a485cad6f6ca73ec6df5",
            "pipeline_head_commit_date": "2026-12-05T22:27:38Z",
            "both_heads_unchanged_from_previous_review": True,
            "minimum_lean_version": "v4.35.0-rc2",
            "mathlib_toolchain_must_exactly_match_resolved_canonical_revision": True,
            "regular_lean_files_require_module": True,
            "lakefile_lean_module_exception": True,
            "regular_lean_physical_line_limit": 10000,
            "source_scan_includes_unused_generated_local_and_substantive_source": True,
            "challenge_physical_line_limit": 1000,
            "challenge_byte_limit": 102400,
            "challenge_transitive_sources": ["Lean core", "Authenticated canonical Mathlib and exact manifest dependencies", "Authenticated canonical Tau Ceti and exact manifest dependencies", "Authenticated canonical CSLib and exact manifest dependencies"],
            "own_project_sources_allowed_in_challenge_import_closure": False,
            "solution_can_use_broader_pinned_public_git_dependencies": True,
            "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
            "all_git_dependencies_full_commit_sha_public_github_url": True,
            "root_license_complete_text_required": True,
            "root_license_must_match_project_license_spdx": True,
            "cc_by_4_accepted_as_project_license": True,
            "no_derivatives_license_rejected_as_project_license": True,
            "formalization_schema_version": "0.4",
            "project_authors_and_maintainers_human_only": True,
            "workflow": "PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml@e54accd4d2753bddebc7a485cad6f6ca73ec6df5",
            "workflow_inputs": {"pipeline_commit": "e54accd4d2753bddebc7a485cad6f6ca73ec6df5", "mode": "full", "execution_profile": "palomar-standard-v1"},
            "full_workflow_must_pass_before_intake": True,
            "independent_check_requirement": "con-ron, with con-leche fallback; NanoDa advisory",
            "existing_lean_kernel_replay_satisfies_palomar_gate": False,
            "source_registration_history_preserved": True
        },
        "conditional_observation": {
            "source_commit": head,
            "lean_toolchain": (ROOT / "formal/lean-toolchain").read_text().strip(),
            "regular_committed_lean_files": len(file_stats),
            "module_headers_detected": sum(item["module_header_detected"] for item in file_stats),
            "max_physical_lines": max(item["physical_lines"] for item in file_stats),
            "oversized_lean_files": [item for item in file_stats if item["physical_lines"] > 10000],
            "root_license_files": root_licenses,
            "scientific_source_modified": False,
            "no_new_local_lean_replay": True,
            "certxiv_preparation_ready": True,
            "palomar_preparation_ready": False,
            "palomar_remaining_work": ["Lean and canonical Mathlib migration with module visibility", "Independent readable Challenge and matching Solution/Comparator", "Complete correct root project license while preserving upstream licenses", "Accurate formalization.yaml with human authors and truthful automated provenance", "Successful pinned full Palomar workflow for exact submitted commit"]
        },
        "compatibility_inference": "No conflict identified between certXiv article publication and Palomar formalization registration under the checked policies. This is not a guarantee of acceptance or of compatibility with other journals.",
        "authenticated_actions_or_submissions_performed": False
    }
    dump("policy-readiness.json", policy)
    checks = json.loads((HERE / "metadata-validation.json").read_text())
    dump("review-receipt.json", {
        "date": "2026-12-14",
        "completed_at_utc": now,
        "review_type": "Bounded independent AI metadata and venue-readiness review",
        "source_commit": head,
        "attachment_commit": checks["reviewed_attachment_commit"],
        "principal_declarations": 61,
        "principal_claim_groups": 19,
        "author_passage_mappings": checks["selected_author_mappings"],
        "supplementary_mapped_declaration": "EntropyFluctuation.TensorSubsystems.ambient_information_covariance",
        "source_hash_binding_checks": "All 126 historical formal source hashes match current main",
        "schema_and_quote_validation": "passed",
        "bibliography_consistency": "12 entries, all present and cited in reviewed TeX",
        "official_bibliography_audit": {"verified": 10, "unresolved": 2, "ghost_or_mismatch": 0, "lookup_failed": 0},
        "metadata_refinements": ["Mapped reconstruction and m+1 covariance theorem to their exact general declarations", "Separated physical helper-count corollary from canonical reconstruction", "Mapped ambient covariance transport explicitly", "Recorded sufficient minimum-cut penalty", "Kept article license separate from repository license"],
        "manuscript_or_scientific_source_changes": False,
        "historical_receipts_or_editions_modified": False,
        "new_local_proof_replay": False,
        "remote_mutations": False,
        "account_or_credential_operations": False,
        "preview_or_submission_performed": False,
        "public_reference_audit_performed": True,
        "public_result_page_requested": False,
        "private_repository_or_account_metadata_included": False,
        "limits": ["AI review, not independent human review", "No venue acceptance or verification grade preassigned", "No new Palomar compatibility build performed", "Publication status is as of this preparation receipt"]
    })
    files = [path for path in HERE.iterdir() if path.is_file() and path.name != "MANIFEST.json"]
    manifest = {
        "format": 1,
        "scope": "Public-source policy/readiness packet; raw policy downloads and private account information excluded",
        "source_commit": head,
        "files": [{"path": path.name, "bytes": path.stat().st_size, "sha256": sha(path)}
                  for path in sorted(files)]
    }
    dump("MANIFEST.json", manifest)
    print(json.dumps({
        "source_checkout_clean": True,
        "files": len(files),
        "mappings": checks["selected_author_mappings"],
        "references": len(bib_keys),
        "lean_files": len(file_stats),
        "module_headers": policy["conditional_observation"]["module_headers_detected"],
        "max_lean_lines": policy["conditional_observation"]["max_physical_lines"],
        "manifest_sha256": sha(HERE / "MANIFEST.json")
    }, indent=2))

if __name__ == "__main__":
    main()
