"""Index this read-only supervisor review; never modify the scientific checkout."""
from __future__ import annotations

import datetime
import hashlib
import json
import pathlib
import subprocess

ROOT = pathlib.Path(__file__).resolve().parent
SOURCE = ROOT / "source"
HEAD = "08f9402f9e7ddcdc691978c0353fa164b61276c7"
REPO = "WillyNilsson/OpenAIAnthropicMathExtensions"


def git(*args: str) -> str:
    return subprocess.check_output(["git", *args], cwd=SOURCE, text=True).strip()


def digest(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_json(name: str, data: object) -> None:
    (ROOT / name).write_text(json.dumps(data, indent=2) + "\n")


paths = [
    "research/observation-thresholds/observation.tex",
    "research/observation-thresholds/Extensions/ObservationComparison.lean",
    "research/four-lab-formalization/Extensions/ObservationFourLabBlindness.lean",
    "research/four-lab-formalization/Extensions/ObservationFourLabThreshold.lean",
    "research/four-lab-formalization/Extensions/ObservationCodedDecoder.lean",
    "research/four-lab-formalization/Extensions/ObservationCodedFidelity.lean",
    "research/four-lab-converse/Extensions/ObservationFourLabConverse.lean",
    "research/four-lab-converse/Extensions/ObservationCodeExistence.lean",
    "research/four-lab-converse/Extensions/ObservationPPTBound.lean",
    "research/four-lab-converse/Extensions/ObservationCodedCover.lean",
    "research/four-lab-converse/Extensions/ObservationLabeledCover.lean",
    "research/four-lab-converse/Extensions/ObservationLocalOperations.lean",
    "research/four-lab-converse/Extensions/ObservationFiniteLOCC.lean",
    "research/four-lab-converse/Extensions/ObservationMeasuredLOCC.lean",
    "research/four-lab-converse/Extensions/ObservationOperationalDecoder.lean",
    "research/four-lab-converse/Extensions/ObservationResetProtocol.lean",
    "research/four-lab-converse/Extensions/ObservationConverseAudit.lean",
    "research/four-lab-converse/HANDOFF.md",
    "research/four-lab-converse/CLAIM_MAP.md",
    "research/four-lab-converse/NEXT_TARGET.md",
    "research/four-lab-converse/UPSTREAM.json",
    "research/four-lab-converse/verify.py",
    "research/four-lab-converse/reviews/measured-instrument-repair.md",
    "research/four-lab-converse/verification-extra/RawAxiomAudit.lean",
    "research/four-lab-converse/verification-extra/run_raw_audit.py",
    "research/four-lab-converse/verification/source-binding.json",
    "research/four-lab-converse/verification/manuscript-source.json",
    ".github/workflows/four-lab-converse.yml",
    ".github/workflows/verify.yml",
]
source_index = [
    {
        "path": path,
        "commit": HEAD,
        "git_blob": git("rev-parse", f"{HEAD}:{path}"),
        "sha256": digest(SOURCE / path),
        "url": f"https://github.com/{REPO}/blob/{HEAD}/{path}",
    }
    for path in paths
]
evidence = json.loads((ROOT / "source-evidence-check.json").read_text())
live = json.loads((ROOT / "final-live-observations.json").read_text())
assert evidence["result"] == "passed" and not evidence["errors"]
assert git("rev-parse", "HEAD") == HEAD
assert git("status", "--porcelain") == ""
assert all(r["conclusion"] == "success" for r in live["workflow_runs"])

result = {
    "schema": "supervisor-four-lab-release-assessment-v1",
    "created_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "final_live_observation_at_utc": live["observed_at_utc"],
    "repository": REPO,
    "head": HEAD,
    "proof_source": "76aeb0c4f84e9919bf46b914b50e2b95efa45afe",
    "proof_tree": "e5cc68ad3fb4fc11d5518b79101dac927a323963",
    "decision": "ready_for_scoped_source_integration_with_generated_dashboard_reconciliation",
    "substantiated_proof_defects_found": [],
    "review_kind": "AI-assisted bounded mathematical, source-identity and recorded-evidence review",
    "new_local_lean_replay_performed": False,
    "remote_mutations_performed": False,
    "scientific_source_mutations_performed": False,
    "independent_human_review_claimed": False,
    "venue_acceptance_claimed": False,
    "endpoint": {
        "declaration": "Extensions.ObservationFourLabConverse.exists_fourLab_rational_separation",
        "certificate": "Extensions.ObservationFourLabConverse.RationalFourLabCertificate",
        "parameters": {"n": "natural, n >= 1", "k": "natural, k >= 3", "d": "2^n"},
        "code": "actual binary n by 4*n matrix chosen internally",
        "label_parameter": "R = d^2 + 1",
        "label_cardinality": "product_{j=2}^k (1 + R^j)",
        "certificate_fields": 18,
        "completed": [
            "same actual normalized positive high and low source matrices throughout",
            "common characteristic polynomial and every proper four-laboratory reduction",
            "C-only full joint persistent-Haar equality for every m <= k",
            "all-four independent persistent-Haar averaged matrices differ at k+1",
            "explicit finite high protocol with full-dimension squared Bell fidelity >= 1-d^-2",
            "explicit product reset with exact squared Bell fidelity 1/d",
            "all actual CP/TP/completely-PPT-preserving complex-linear channels have low fidelity <= (1+(81/128)^n)/d+d^-2",
            "full-rank good-code existence and its code-weight estimate discharged internally",
            "exact helper D dimension d^8",
        ],
        "interpretation_boundaries": [
            "persistent frame reused across copies",
            "known-source basis for conversion",
            "full normalized dimension-d Bell target",
            "unconditional output including every outcome",
            "BD versus A(label,C) converse with unequal dimensions and whole C label retained",
            "first nonzero signal is not a fixed-error sample-complexity assertion",
            "smallest parameters need not exhibit a strict numerical fidelity gap from these bounds",
        ],
    },
    "remaining_obligations": [
        {
            "id": "optimized-real-labels",
            "priority": 1,
            "scope": "full manuscript Theorem 67 helper-C upper bound",
            "required": "positive normalized real labels; small negative mass <= delta; signed moments 2..k vanish; next moment nonzero; k <= |L| <= C*k^3*delta^-2",
            "consequence": "delta=d^-2 gives dim C <= C*k^3*d^12",
            "status": "unproved in this packet; NEXT_TARGET is a proposal",
        },
        {
            "id": "exact-attainment-and-optima",
            "scope": "codefidelity and weightedf exact identities",
            "required": "type-one erasure decoder, posterior/rank calculation, exact attainment and weighted optimum equalities",
            "status": "not required for the proved rational endpoint inequalities; not formalized here",
        },
        {
            "id": "continuous-policy-representation",
            "scope": "arbitrary abstract continuous-outcome LOCC policies",
            "required": "joint-history measurable representation beyond nodewise LocalIntegralClosure",
            "status": "not claimed by repaired current definitions; universal PPT converse and finite protocols remain proved",
        },
        {
            "id": "other-manuscript-laws",
            "scope": "general observation law, two-way Gaussian experiment equivalence, weak calibrated readout; lower-moment necessity and sharp label lower bound",
            "status": "not certified by this four-laboratory packet",
        },
    ],
    "integration": {
        "observed_main": "1d9d7a7a5be0313abf459aecad25ad9d71811167",
        "dry_run_method": "git merge-tree --write-tree --name-only --no-messages",
        "conflict_paths": ["docs/PORTFOLIO.md", "docs/RESEARCH_RADAR.md"],
        "resolution": "regenerate from combined task/publication records",
        "preserve_ancestry": [8, 14, 19, 24],
        "upstream_entries_verified": len(evidence["upstream_reuse"]),
        "upstream_alias_divergences": [
            a for x in evidence["upstream_reuse"] for a in x["current_branch_aliases"] if not a["identical"]
        ],
        "historical_receipts": "preserve unchanged; later integration evidence is additive",
        "future_checks": "normal combined coordination and dedicated workflows; new proof/dependency bytes require fresh matching evidence",
    },
    "editions": [
        {k: v for k, v in e.items() if k != "inputs"}
        for e in evidence["editions"]
    ],
    "latest_hosted": evidence["latest_hosted"],
    "raw_body_audit": evidence["raw_body_audit"],
    "source_index": source_index,
    "artifacts": {
        "report": "four-lab-release-assessment.md",
        "evidence_checks": "source-evidence-check.json",
        "live_status": "final-live-observations.json",
        "full_original_pr_metadata": "pull-requests-observed.json",
        "downloaded_hosted_archive": "latest-hosted-16794666518.zip",
        "hosted_files": "latest-hosted/",
        "hosted_job_log": "pr24-latest-hosted-job.log",
        "reproducible_checker": "check_source_evidence.py",
    },
}
write_json("four-lab-release-assessment.json", result)
manifest = {
    "schema": "supervisor-four-lab-review-artifacts-v1",
    "source_checkout_excluded": True,
    "files": [
        {"path": str(p.relative_to(ROOT)), "bytes": p.stat().st_size, "sha256": digest(p)}
        for p in sorted(ROOT.rglob("*"))
        if p.is_file() and "source" not in p.relative_to(ROOT).parts
        and p.name != "review-artifacts.json"
    ],
}
write_json("review-artifacts.json", manifest)
print(json.dumps({
    "assessment": result["decision"],
    "indexed_source_files": len(source_index),
    "artifact_files": len(manifest["files"]),
    "artifact_bytes": sum(x["bytes"] for x in manifest["files"]),
    "source_clean": True,
}, indent=2))
