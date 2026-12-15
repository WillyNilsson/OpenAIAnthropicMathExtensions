#!/usr/bin/env python3
"""Register exact-fidelity claims only from completed source-bound Lean evidence.

This is bookkeeping, not a proof verifier. It never runs Lean or creates a
successful verification receipt. By default it only validates and prints a
summary; --write writes claims.json after every validation has succeeded.
All theorem statements and axiom lists come verbatim from the actual audit.
"""

from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys


PACKET = Path("research/four-lab-exact-fidelity")
AUDIT = "Extensions.ObservationExactFidelityAudit"
NEW_MODULES = frozenset(
    "Extensions." + name
    for name in [
        "ObservationExactDecoder",
        "ObservationExactIntegralDecoder",
        "ObservationExactCoreOptimum",
        "ObservationExactLabelFidelity",
        "ObservationExactFourLab",
        "ObservationErasureAlgebra",
        "ObservationErasureProfile",
    ]
)
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
REPOSITORY_URL = "https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions"


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def sha_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha(path: Path) -> str:
    return sha_bytes(path.read_bytes())


def reject_duplicate_keys(pairs: list[tuple[str, object]]) -> dict:
    result = {}
    for key, value in pairs:
        require(key not in result, f"Duplicate JSON key: {key}")
        result[key] = value
    return result


def parse_json(data: bytes | str):
    return json.loads(data, object_pairs_hook=reject_duplicate_keys)


def read_json(path: Path):
    require(path.is_file(), f"Missing actual evidence file: {path}")
    return parse_json(path.read_bytes())


def repo_relative(path: str) -> str:
    p = PurePosixPath(path)
    require(not p.is_absolute() and ".." not in p.parts, f"Unsafe receipt path: {path}")
    require(bool(p.parts), "Empty receipt path")
    return p.as_posix()


def git(repo: Path, *args: str) -> bytes:
    return subprocess.check_output(["git", *args], cwd=repo, stderr=subprocess.PIPE)


def commit_hash(repo: Path, value: str) -> str:
    require(bool(re.fullmatch(r"[0-9a-f]{40}", value)), "A complete 40-hex source commit is required")
    resolved = git(repo, "rev-parse", "--verify", value + "^{commit}").decode().strip()
    require(resolved == value, f"Commit does not resolve exactly: {value}")
    return resolved


def committed_bytes(repo: Path, source: str, path: str) -> bytes:
    return git(repo, "show", source + ":" + repo_relative(path))


def authenticate_input(repo: Path, source: str, row: dict) -> None:
    path = repo_relative(row["path"])
    data = committed_bytes(repo, source, path)
    require(sha_bytes(data) == row["sha256"], f"Frozen source hash differs: {source}:{path}")
    blob = git(repo, "rev-parse", source + ":" + path).decode().strip()
    require(blob == row["git_blob"], f"Frozen Git blob differs: {source}:{path}")


def keyed_unique(rows: list[dict], key: str, description: str) -> dict[str, dict]:
    result = {row[key]: row for row in rows}
    require(len(result) == len(rows), f"Duplicate {description}")
    return result


def evidence_reference(repo: Path, path: Path) -> dict:
    resolved = path.resolve()
    try:
        label = resolved.relative_to(repo.resolve()).as_posix()
    except ValueError:
        label = str(resolved)
    return {"path": label, "sha256": sha(resolved)}


def endpoint_groups() -> list[dict]:
    groups = [
        {
            "id": "actual-exact-decoder-output",
            "role": "central_scientific_claim",
            "manuscript": ["codedphase", "codefidelity"],
            "scope": "The existing unconditional decoder's actual type-one matrix entries and full-Bell overlap equal the code-weight profile; type zero has overlap one. Arbitrary finite binary H, including singular and empty-index cases. No rank or supplied guessing-success premise.",
            "endpoints": [
                "ObservationExactDecoder.decode_type_one_core_apply",
                "ObservationExactDecoder.bellOverlap_decode_codedCore",
                "ObservationExactDecoder.bellOverlap_decode_preparedState",
            ],
        },
        {
            "id": "unlabelled-attained-exact-optimum",
            "role": "central_scientific_claim",
            "manuscript": ["codefidelity"],
            "scope": "On the literal unlabelled core and the specified BD|AC input grouping, the concrete complete local decoder attains the exact type-dependent value and every CP/TP/completely-PPT-preserving channel obeys that same upper bound. The defined finite-LOCC, finite-depth local-integral-closure, and PPT achievable-value sets have attained maxima.",
            "endpoints": [
                "ObservationExactCoreOptimum.coreMap_exact",
                "ObservationExactCoreOptimum.codedCore_ppt_bound",
                "ObservationExactCoreOptimum.codedCore_finiteLOCC_maximum",
                "ObservationExactCoreOptimum.codedCore_localIntegralClosure_maximum",
                "ObservationExactCoreOptimum.codedCore_ppt_maximum",
            ],
            "related_claim_groups": ["actual-exact-decoder-output", "concrete-integral-membership"],
        },
        {
            "id": "concrete-integral-membership",
            "role": "supporting_operational_infrastructure",
            "manuscript": ["codefidelity", "weightedf"],
            "scope": "The actual finite decoder belongs to the existing local integral closure at depth two via finite counting-measure instruments. This is a concrete channel-membership result, not a representation theorem for every measurable adaptive policy.",
            "endpoints": [
                "ObservationExactIntegralDecoder.leftStep_localIntegralClosure",
                "ObservationExactIntegralDecoder.rightStep_localIntegralClosure",
                "ObservationExactIntegralDecoder.highMap_localIntegralClosure",
            ],
        },
        {
            "id": "complementary-weighted-attained-optima",
            "role": "central_scientific_claim",
            "manuscript": ["weightedf"],
            "scope": "For finite nonnegative normalized labels, the literal complementary sources have attained exact values F_plus=1-b*(1-f_H) and F_minus=f_H+b*(1-f_H), with b=falseMass and f_H=totalWeight/card(Bits I). The generic unnormalized theorem is a homogeneous positive-operator statement. All operational maxima refer to the explicitly defined channel classes.",
            "endpoints": [
                "ObservationExactLabelFidelity.labelled_exact_optimum",
                "ObservationExactLabelFidelity.real_sources_exact_optima",
                "ObservationExactLabelFidelity.ExactBellOptimum.finiteLOCC_maximum",
                "ObservationExactLabelFidelity.ExactBellOptimum.localIntegralClosure_maximum",
                "ObservationExactLabelFidelity.ExactBellOptimum.ppt_maximum",
            ],
            "related_claim_groups": ["actual-exact-decoder-output", "concrete-integral-membership"],
        },
        {
            "id": "finite-erasure-conditional-phase-law",
            "role": "finite_classical_characterization",
            "manuscript": ["codefidelity"],
            "scope": "In the explicitly defined classical experiment with uniform unknown erased bits, phase fibers are uniform on the erased-code image, with probability 1/2^rank(H_S). Zero-phase completion is optimal even against randomized phase guesses; a known phase shifts the posterior, and the same value is the normalized erased-column annihilator count. No full-rank or nonempty-index premise.",
            "endpoints": [
                "ObservationErasureProfile.erasureGuessProbability_eq_rank",
                "ObservationErasureProfile.erasureGuessProbability_le",
                "ObservationErasureProfile.randomized_erasure_guess_le",
                "ObservationErasureProfile.shifted_erasure_guess_probability",
                "ObservationErasureProfile.erasureSuccess_eq_character_count",
            ],
        },
        {
            "id": "half-erasure-and-quantum-value-identity",
            "role": "exact_operational_value_characterization",
            "manuscript": ["codefidelity"],
            "scope": "The literal uniform average over erased subsets equals 2^-|J| times the sum of 2^-rank(H_S), equals totalWeight/card(Bits I), and equals the actual unconditional type-one decoder's Bell overlap. This is an exact scalar-value connection, not an asserted equality of full quantum measurement-outcome distributions with the classical erasure experiment.",
            "endpoints": [
                "ObservationErasureProfile.halfErasureSuccess_eq_rank_average",
                "ObservationErasureProfile.halfErasureSuccess_eq_totalWeight",
                "ObservationErasureProfile.bellOverlap_decode_type_one_eq_halfErasure",
            ],
            "related_claim_groups": ["finite-erasure-conditional-phase-law", "actual-exact-decoder-output", "unlabelled-attained-exact-optimum"],
        },
        {
            "id": "same-quantum-family-with-exact-optima",
            "role": "central_scientific_claim",
            "manuscript": ["allorders", "weightedf", "labelsize"],
            "scope": "For every n>=1 and k>=3, code and labels are selected internally for one literal quantum source pair retaining the full inherited geometry, actual persistent-frame threshold and matching dimension bounds, and now the exact attained high/low optima. The exact values establish a strictly positive quantitative gap already for n=1. The first nonzero averaged signal is not a fixed-error statistical discrimination guarantee.",
            "endpoints": [
                "ObservationExactFourLab.optimized_exact_gap_bounds",
                "ObservationExactFourLab.exists_fourLab_exact_fidelity",
            ],
            "related_claim_groups": ["complementary-weighted-attained-optima", "unlabelled-attained-exact-optimum"],
        },
    ]
    for group in groups:
        group["endpoints"] = ["Extensions." + name for name in group["endpoints"]]
    return groups


def validate_and_build(args) -> tuple[dict, dict]:
    repo = args.repo.resolve()
    source = commit_hash(repo, args.proof_source_commit)
    tree = git(repo, "rev-parse", source + "^{tree}").decode().strip()
    main_dir, raw_dir = args.main_dir.resolve(), args.raw_dir.resolve()
    main_path, raw_path = main_dir / "verification.json", raw_dir / "verification.json"
    main, raw = read_json(main_path), read_json(raw_path)
    require(main["schema"] == "four-lab-exact-fidelity-verification-v1", "Wrong main-verification schema")
    require(raw["schema"] == "four-lab-exact-fidelity-raw-axiom-audit-v1", "Wrong raw-audit schema")
    require(main["result"] == "passed" and main.get("finished_utc"), "Main verification is not completed and passed")
    require(raw["result"] == "passed" and raw.get("finished_utc") and raw.get("exit_code") == 0,
            "Raw audit is not completed and passed")
    require(raw.get("python_optimize") == 0, "Raw audit used optimized Python")
    require(main["toolchain"] == raw["toolchain"], "Main/raw toolchains differ")
    require(main["dependencies"] == raw["dependencies"], "Main/raw dependency records differ")
    for dep in main["dependencies"]:
        require(dep["expected"] == dep["actual"] and dep["tracked_sources_clean"] is True,
                f"Unpinned or dirty dependency: {dep['name']}")

    input_rows = main["inputs"]
    inputs = keyed_unique(input_rows, "path", "main input paths")
    modules = keyed_unique([row for row in input_rows if "module" in row], "module", "project modules")
    require(AUDIT in modules and NEW_MODULES <= modules.keys(), "Missing required audit/new source modules")
    for row in input_rows:
        authenticate_input(repo, source, row)
    upstream_path = (PACKET / "UPSTREAM.json").as_posix()
    require(upstream_path in inputs, "UPSTREAM.json was not a checked input")
    upstream = parse_json(committed_bytes(repo, source, upstream_path))
    pins = keyed_unique(upstream["sources"], "module", "upstream module pins")
    require(set(modules) == set(pins) | set(NEW_MODULES) | {AUDIT}, "Unexpected or missing project-source closure")
    require(not (set(pins) & (set(NEW_MODULES) | {AUDIT})), "New sources incorrectly classified as inherited")
    for name, row in pins.items():
        require(modules[name]["path"] == row["path"] and modules[name]["sha256"] == row["sha256"]
                and modules[name]["git_blob"] == row["git_blob"], f"Inherited source differs from its pin: {name}")
    for name in NEW_MODULES | {AUDIT}:
        expected = (PACKET / "Extensions" / (name.removeprefix("Extensions.") + ".lean")).as_posix()
        require(modules[name]["path"] == expected, f"Unexpected new-module source path: {name}")

    stages = keyed_unique(main["stages"], "name", "strict/replay stages")
    expected_stage_names = {name.removeprefix("Extensions.") for name in modules} | {"fresh-kernel"}
    require(set(stages) == expected_stage_names, "Stage inventory does not equal the complete source closure plus replay")
    for name, stage in stages.items():
        require(stage["exit_code"] == 0, f"Unsuccessful verification stage: {name}")
        require(Path(stage["log"]).name == stage["log"], f"Unexpected stage-log path: {name}")
        log = main_dir / stage["log"]
        require(sha(log) == stage["log_sha256"], f"Changed original stage log: {name}")
        command = stage["command"]
        if name != "fresh-kernel":
            require("-DautoImplicit=false" in command and "-DwarningAsError=true" in command,
                    f"Missing strict compile flags: {name}")
        else:
            require("--fresh" in command and AUDIT in command, "Wrong fresh-replay command")
    fresh_text = (main_dir / stages["fresh-kernel"]["log"]).read_text()
    require(f"replaying {AUDIT} with --fresh" in fresh_text, "Missing actual fresh-replay log marker")

    theorem_path = main_dir / "theorems.json"
    require(sha(theorem_path) == main["theorems_sha256"], "Theorem JSON hash differs from completed receipt")
    rows = read_json(theorem_path)
    names = keyed_unique(rows, "name", "public theorem names")
    require(bool(rows) and len(rows) == main["exported_theorems"], "Wrong public theorem count")
    audit_log = main_dir / stages[AUDIT.removeprefix("Extensions.")]["log"]
    audit_lines = audit_log.read_text().splitlines()
    audited_rows = [parse_json(line[6:]) for line in audit_lines if line.startswith("AUDIT ")]
    require(rows == audited_rows, "Theorem JSON differs from the actual compiled audit rows")
    totals = [int(line[6:]) for line in audit_lines if re.fullmatch(r"TOTAL \d+", line)]
    inspected = [int(line[10:]) for line in audit_lines if re.fullmatch(r"INSPECTED \d+", line)]
    require(totals == [len(rows)] and inspected == [main["inspected_declarations"]], "Audit totals differ from receipt")
    audited_modules = [line[7:] for line in audit_lines if line.startswith("MODULE ")]
    require(len(audited_modules) == len(set(audited_modules))
            and set(audited_modules) == set(modules) - {AUDIT}, "Audit module coverage differs")
    for row in rows:
        require(row["module"] in set(modules) - {AUDIT}, f"Theorem has unknown module: {row['name']}")
        require(isinstance(row["statement"], str) and bool(row["statement"]), "Missing exact compiled statement")
        require(isinstance(row["axioms"], list) and set(row["axioms"]) <= ALLOWED_AXIOMS,
                f"Nonstandard theorem axioms: {row['name']}")

    require(raw["proof_inputs"] == [row for row in input_rows if "module" in row],
            "Raw proof inputs differ from the main build")
    require(raw["main_configuration_inputs"] == [row for row in input_rows if "module" not in row],
            "Raw main-configuration inputs differ")
    raw_source = commit_hash(repo, raw["proof_source_commit"])
    for row in raw["proof_inputs"] + raw["main_configuration_inputs"]:
        authenticate_input(repo, raw_source, row)
    supplements = keyed_unique(raw["supplemental_inputs"], "path", "supplemental source paths")
    expected_supplements = {
        (PACKET / "verification-extra/RawAxiomAudit.lean").as_posix(),
        (PACKET / "verification-extra/run_raw_audit.py").as_posix(),
        ".github/workflows/four-lab-exact-fidelity.yml",
    }
    require(set(supplements) == expected_supplements, "Wrong supplemental source closure")
    for row in supplements.values():
        authenticate_input(repo, source, row)
        authenticate_input(repo, raw_source, row)
    require(raw["raw_audit_sha256"] == supplements[(PACKET / "verification-extra/RawAxiomAudit.lean").as_posix()]["sha256"],
            "Raw scanner digest is inconsistent")
    require(raw["runner_sha256"] == supplements[(PACKET / "verification-extra/run_raw_audit.py").as_posix()]["sha256"],
            "Raw runner digest is inconsistent")

    raw_log = raw_dir / "RawAxiomAudit.log"
    require(sha(raw_log) == raw["log_sha256"], "Changed original raw-audit log")
    raw_lines = raw_log.read_text().splitlines()
    roots = [parse_json(line[len("RAW_ROOTS "):]) for line in raw_lines if line.startswith("RAW_ROOTS ")]
    summaries = [parse_json(line[len("RAW_SUMMARY "):]) for line in raw_lines if line.startswith("RAW_SUMMARY ")]
    require(summaries == [raw["summary"]], "Raw summary differs from original log")
    require(raw_lines.count("RAW_AXIOM_AUDIT_PASSED") == 1, "Missing or duplicate raw success marker")
    root_modules = keyed_unique(roots, "module", "raw root modules")
    summary = raw["summary"]
    require(set(root_modules) == set(modules) == set(summary["modules"]), "Wrong raw module coverage")
    root_names = {name for row in roots for name in row["names"]}
    require(len(root_names) == summary["root_declarations"] > 0, "Wrong distinct raw-root count")
    require(summary["reachable_declarations"] >= len(root_names), "Wrong raw reachable count")
    require(set(summary["reachable_axioms"]) <= ALLOWED_AXIOMS, "Nonstandard raw-reachable axioms")
    require(summary["unsafe_declarations_included"] == 0 and summary["partial_declarations_included"] == 0,
            "Unexpected unsafe/partial declaration in the audited closure")
    for row in rows:
        require(row["name"] in root_modules[row["module"]]["names"],
                f"Public theorem missing from direct raw roots: {row['name']}")

    binding_ref = None
    binding = None
    if args.source_binding:
        binding = read_json(args.source_binding)
        require(binding["result"] == "passed" and binding["proof_source_commit"] == source
                and binding["proof_source_tree"] == tree, "Source-binding record is not passed for this source")
        require(binding["main_receipt_sha256"] == sha(main_path)
                and binding["raw_receipt_sha256"] == sha(raw_path), "Source binding refers to different receipts")
        binding_ref = evidence_reference(repo, args.source_binding)
    if raw["main_result_before"] == raw["main_result_after"] == "passed":
        require(raw["main_receipt_sha256_before"] == raw["main_receipt_sha256_after"] == sha(main_path),
                "Raw audit did not bind this completed main receipt")
    else:
        require(raw["main_result_before"] in {"running", "passed"}
                and raw["main_result_after"] in {"running", "passed"}, "Raw audit saw a failed main run")
        require(binding is not None and binding.get("compiled_project_inputs_unchanged_after_replay") is True,
                "Overlapping raw/main runs require a passed final source binding with compiled-artifact guards")

    previous_path = args.previous_theorems or repo / "research/four-lab-label-lower/verification/local/main/theorems.json"
    previous_path = previous_path.resolve()
    previous = keyed_unique(read_json(previous_path), "name", "previous public theorem names")
    previous_relative = previous_path.relative_to(repo).as_posix()
    require(previous_path.read_bytes() == committed_bytes(repo, source, previous_relative),
            "Prior theorem inventory differs from the one preserved at the frozen source")
    new = [row for row in rows if row["module"] in NEW_MODULES]
    reused = [row for row in rows if row["module"] in pins]
    require(len(new) + len(reused) == len(rows), "Theorem classification is incomplete")
    require({row["module"] for row in new} == set(NEW_MODULES), "A new mathematical module has no audited public theorem")
    for row in reused:
        require(previous.get(row["name"]) == row, f"Inherited theorem row changed or was not previously registered: {row['name']}")

    groups = endpoint_groups()
    new_names = {row["name"] for row in new}
    group_ids = {group["id"] for group in groups}
    for group in groups:
        require(set(group["endpoints"]) <= new_names, f"Missing compiled endpoint in group: {group['id']}")
        require(set(group.get("related_claim_groups", [])) <= group_ids, "Broken scientific-group link")
        group["endpoint_sources"] = [
            {
                "name": name,
                "module": names[name]["module"],
                "source_path": modules[names[name]["module"]]["path"],
                "source_sha256": modules[names[name]["module"]]["sha256"],
                "source_url": f"{REPOSITORY_URL}/blob/{source}/{modules[names[name]['module']]['path']}",
                "compiled_statement_sha256": sha_bytes(names[name]["statement"].encode()),
            }
            for name in group["endpoints"]
        ]

    module_provenance = {}
    for module, row in sorted(modules.items()):
        record = dict(row)
        record["recompiled_at_proof_source_commit"] = source
        record["source_url"] = f"{REPOSITORY_URL}/blob/{source}/{row['path']}"
        record["classification"] = "new_audit" if module == AUDIT else "new_mathematics" if module in NEW_MODULES else "inherited"
        if module in pins:
            record["original_source_pin"] = pins[module]
        module_provenance[module] = record

    data = {
        "schema": "four-lab-exact-fidelity-claim-register-v1",
        "proof_source_commit": source,
        "proof_source_tree": tree,
        "evidence_category": "All project sources strictly rebuilt; exact public theorem types and recursive axioms extracted from the compiled audit; full-closure fresh Lean kernel replay and source-bound supplemental raw-body audit passed in the supplied actual receipts.",
        "registration_scope": "This registrar independently compares source objects, receipts, hashes, original audit/replay logs and theorem inventories. It does not rerun Lean, authenticate a dependency cache from source, or provide an independently implemented proof kernel.",
        "main_evidence": evidence_reference(repo, main_path),
        "raw_evidence": evidence_reference(repo, raw_path),
        "source_binding": binding_ref,
        "complete_combined_theorem_inventory": evidence_reference(repo, theorem_path),
        "compiled_audit_log": evidence_reference(repo, audit_log),
        "raw_audit_log": evidence_reference(repo, raw_log),
        "previous_compiled_theorem_inventory": evidence_reference(repo, previous_path),
        "explicit_definitions_and_signatures": "verification/EXPLICIT_STATEMENTS.md",
        "actual_main_checkout_commit": main["checkout_base"],
        "actual_raw_authenticated_commit": raw_source,
        "actual_raw_authenticated_tree": git(repo, "rev-parse", raw_source + "^{tree}").decode().strip(),
        "all_recorded_main_and_supplemental_inputs_match_proof_source": True,
        "central_claim_groups": groups,
        "new_mathematical_modules": sorted(NEW_MODULES),
        "module_provenance": module_provenance,
        "new_exported_theorem_count": len(new),
        "reused_exported_theorem_count": len(reused),
        "combined_exported_theorem_count": len(rows),
        "new_theorems_per_module": dict(sorted(Counter(row["module"] for row in new).items())),
        "counts_note": "The exact audited public declarations are separated by source provenance. Counts do not measure scientific importance or whole-manuscript completeness. Every reused row is also rebuilt and replayed here, and matches its preserved earlier statement/axiom record.",
        "new_exported_theorems": new,
        "reused_exported_theorems": reused,
        "raw_summary": summary,
        "main_trust_boundary": main["trust_boundary"],
        "raw_trust_boundary": raw["trust_boundary"],
        "scope_limits": [
            "Finite-LOCC and local-integral-closure maxima use the explicitly defined operational classes; unrestricted jointly measurable adaptive-policy representation remains separate.",
            "The normalized high/low wrappers are physical-state fidelity statements. The nonnegative unnormalized weighted theorem is a homogeneous positive-operator identity and bound.",
            "The erasure module proves the explicitly defined classical conditional phase experiment and its scalar-value identity with actual quantum decoding. It does not claim a complete joint measurement-outcome equivalence.",
            "Actual first nonzero averaged signal does not by itself give a fixed-error discrimination or fidelity-estimation copy-complexity theorem.",
            "Same-family dimension bounds do not assert unrestricted quantum helper-dimension optimality.",
            "The pinned compiled dependency cache is not authenticated by rebuilding every dependency source. The separate Lean process uses the same kernel implementation; AI source review is not human peer review or publication approval.",
        ],
        "credit": "ChatGPT performed the formalization and verification under Willy Nilsson's direction and orchestration. Supervisor integration and external publication remain separate.",
    }
    summary_out = {
        "registration_validation": "completed_from_successful_actual_receipts",
        "proof_source_commit": source,
        "strict_project_modules": len(modules),
        "new_mathematical_modules": len(NEW_MODULES),
        "new_public_theorems": len(new),
        "reused_public_theorems": len(reused),
        "claim_groups": len(groups),
        "wrote_register": False,
    }
    return data, summary_out


def main() -> None:
    require(sys.flags.optimize == 0, "Use normal Python without -O or PYTHONOPTIMIZE")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path("/workspace/scratch/82c5879e09ef/observation-exact-fidelity"))
    parser.add_argument("--proof-source-commit", required=True)
    parser.add_argument("--main-dir", type=Path, required=True, help="Retained actual successful main-verification directory")
    parser.add_argument("--raw-dir", type=Path, required=True, help="Retained actual successful raw-audit directory")
    parser.add_argument("--source-binding", type=Path, help="Final passed source binding; required if raw audit overlapped replay")
    parser.add_argument("--previous-theorems", type=Path, help="Previously verified inventory preserved in the source Git tree")
    parser.add_argument("--output", type=Path, help="Default: the packet claims.json; existing output is never overwritten")
    parser.add_argument("--write", action="store_true", help="Write only after every evidence/source check has succeeded")
    args = parser.parse_args()
    data, summary = validate_and_build(args)
    if args.write:
        output = args.output or args.repo / PACKET / "claims.json"
        output.parent.mkdir(parents=True, exist_ok=True)
        # Exclusive creation preserves concurrent work. No output is opened
        # until every success, source, log, inventory, and endpoint gate passed.
        with output.open("x", encoding="utf-8") as stream:
            stream.write(json.dumps(data, indent=2, ensure_ascii=False) + "\n")
        summary["wrote_register"] = True
        summary["output"] = str(output.resolve())
        summary["output_sha256"] = sha(output)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    try:
        main()
    except (RuntimeError, ValueError, KeyError, OSError, subprocess.SubprocessError) as error:
        print(f"Registration refused: {error}", file=sys.stderr)
        raise SystemExit(1)
