#!/usr/bin/env python3
"""Run certXiv's public reference check on the reviewed public manuscript.

This endpoint does not submit a paper. No account credentials are used and
no public result page is requested. Raw responses remain in the local cache.
"""
import argparse
import datetime
import hashlib
import json
import urllib.request
from pathlib import Path

import jsonschema

HERE = Path(__file__).resolve().parent
CACHE = HERE.parent / "policy-source-cache"

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--bibliography-only", action="store_true")
    options = parser.parse_args()
    payload = json.loads((HERE / "certxiv-preview-payload.json").read_text())
    request = {key: payload[key] for key in (
        "title", "abstract", "bibtex_text", "manuscript_text",
        "requested_tcb", "source_repo_url"
    )}
    request["share"] = False
    stem = "conditional-reference-audit"
    receipt_name = "reference-audit-receipt.json"
    if options.bibliography_only:
        request = {
            "title": payload["title"],
            "manuscript_text": payload["bibtex_text"],
            "bibtex_text": payload["bibtex_text"],
            "requested_tcb": "TCB-3",
            "share": False,
        }
        stem = "conditional-bibliography-only-audit"
        receipt_name = "bibliography-audit-receipt.json"
    spec = json.loads((CACHE / "certxiv-openapi.json").read_text())
    jsonschema.Draft202012Validator(
        spec["components"]["schemas"]["AuditRequest"]
    ).validate(request)
    body = json.dumps(request).encode()
    req = urllib.request.Request(
        "https://certxiv.org/api/v1/audit", data=body, method="POST",
        headers={"Content-Type": "application/json", "Accept": "application/json"}
    )
    checked_at = datetime.datetime.now(datetime.timezone.utc).isoformat()
    with urllib.request.urlopen(req, timeout=55) as response:
        raw = response.read()
        status = response.status
    (CACHE / (stem + "-response.json")).write_bytes(raw)
    result = json.loads(raw)
    receipt = {
        "endpoint": req.full_url,
        "checked_at_utc": checked_at,
        "http_status": status,
        "authentication": "none",
        "share": False,
        "public_result_page_requested": False,
        "submission_performed": False,
        "request_sha256": hashlib.sha256(body).hexdigest(),
        "response_sha256": hashlib.sha256(raw).hexdigest(),
        "checked_text_sha256": hashlib.sha256(request["manuscript_text"].encode()).hexdigest(),
        "bibliography_sha256": hashlib.sha256(request["bibtex_text"].encode()).hexdigest(),
        "citation_summary": result.get("citation_summary"),
        "citations": result.get("citations"),
        "bibliography_only": options.bibliography_only,
        "reference_check_passed": result.get("passed"),
        "top_level_response_fields": sorted(result),
        "scope": "Reference metadata checks only; no proof replay, publication or earned TCB grade."
    }
    (HERE / receipt_name).write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({key: value for key, value in receipt.items() if key != "citations"}, indent=2))

if __name__ == "__main__":
    main()
