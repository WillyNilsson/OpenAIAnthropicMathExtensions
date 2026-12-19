"""Authenticate the downloaded canonical v3 receipts without running Lean."""
import hashlib
import importlib.util
import json
from pathlib import Path

import sys
artifact = Path(sys.argv[1])
head = 'cf1a277b67c791970108a5e9e37e7e857b26b2bb'
allowed = {'Classical.choice', 'Quot.sound', 'propext'}
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
binding = read(Path('research/integration/2026-12-15-pr28-pr29/candidate-source-binding.json'))
frozen = {r['path']: r['sha256'] for r in binding['canonical_proof_inputs']}
main_path = artifact/'repetition-verified/verification.json'
main = read(main_path)
assert main['schema'] == 'repetition-canonical-verification-v3'
assert main['result'] == 'passed' and main['checkout_head'] == head
assert {r['path']: r['sha256'] for r in main['inputs']} == frozen
assert len(main['inputs']) == 217
for row in binding['canonical_proof_inputs'] + binding['helper_inputs']:
    assert sha(Path(row['path'])) == row['sha256'], row['path']
assert main['verifier_sha256'] == sha(Path('research/repetition-formalization/verify.py'))
assert len(main['dependencies']) == 9
assert all(d['expected'] == d['actual'] and d['tracked_sources_clean'] for d in main['dependencies'])
assert [s['name'] for s in main['stages']] == ['compile', 'axioms', 'fresh-kernel']
for stage in main['stages']:
    assert stage['exit_code'] == 0
    assert sha(main_path.parent/stage['log']) == stage['log_sha256']
expected_modules = {p[:-5].replace('/', '.') for p in frozen if p.endswith('.lean') and p.startswith('Extensions')}
assert len(expected_modules) == 213
assert set(main['imported_local_modules']) == expected_modules and main['local_module_coverage_complete']
audit_lines = (main_path.parent/'axioms.txt').read_text().splitlines()
audit_modules = [line[7:] for line in audit_lines if line.startswith('MODULE ')]
assert len(audit_modules) == len(set(audit_modules)) == 213 and set(audit_modules) == expected_modules
rows = [json.loads(line[6:]) for line in audit_lines if line.startswith('AUDIT ')]
assert len(rows) == len({r['name'] for r in rows}) == main['combined_exported_theorems'] == 2998
assert all(set(r['axioms']) <= allowed for r in rows)
book = read(Path('research/registry.json'))
registered = [n for c in book['claims'].values() for n in c.get('formal', [])]
assert len(registered) == len(set(registered)) == 2998
assert set(registered) == {r['name'] for r in rows}
assert main['new_exported_theorems'] == 1251 and main['round3_exported_theorems'] == 498
spec = importlib.util.spec_from_file_location('repetition_seal', 'research/repetition-formalization/seal.py')
seal_tool = importlib.util.module_from_spec(spec)
spec.loader.exec_module(seal_tool)
theorem_path = main_path.parent/'theorems.json'
compiled = seal_tool.theorem_map(read(theorem_path), 'actual compiled packet')
claims_path = Path('research/repetition-formalization/round3/claims.json')
claimed = seal_tool.theorem_map(read(claims_path)['theorems'], 'accepted claims')
assert compiled == claimed and len(compiled) == 1251
assert sha(theorem_path) == main['theorems_sha256']
seal_path = main_path.parent/'seal.json'
seal = read(seal_path)
assert seal['result'] == 'passed' and seal['checkout_head_at_seal'] == head
assert seal['verification_receipt_sha256'] == sha(main_path)
assert seal['verification_script_sha256'] == main['verifier_sha256']
assert seal['seal_script_sha256'] == sha(Path('research/repetition-formalization/seal.py'))
assert seal['claims_sha256'] == sha(claims_path)
assert seal['compiled_theorems_sha256'] == sha(theorem_path) and seal['matched_theorems'] == 1251
assert len(seal['inputs']) == 217
assert all(r['checkout_matches'] and r['compiled_snapshot_matches'] and r['sha256'] == frozen[r['path']] for r in seal['inputs'])
assert seal['success_marker_sha256'] == sha(main_path.parent/'SUCCESS.txt')
raw_path = artifact/'repetition-raw-audit/verification.json'
raw = read(raw_path)
assert raw['result'] == 'passed' and raw['exit_code'] == 0
assert raw['proof_source_commit'] == raw['main_checkout_head'] == head and raw['proof_source_kind'] == 'published'
assert raw['main_receipt_sha256_before'] == raw['main_receipt_sha256_after'] == sha(main_path)
assert raw['main_result_before'] == raw['main_result_after'] == 'passed'
assert {r['path']: r['sha256'] for r in raw['proof_inputs']} == frozen
assert raw['runner_sha256'] == sha(Path('research/repetition-formalization/tools/run_raw_audit.py'))
assert raw['raw_audit_sha256'] == sha(Path('research/repetition-formalization/tools/RawAxiomAudit.lean'))
assert sha(raw_path.parent/'source/RawAxiomAudit.lean') == raw['raw_audit_sha256']
assert sha(raw_path.parent/'RawAxiomAudit.log') == raw['log_sha256']
raw_summaries = [json.loads(line[12:]) for line in (raw_path.parent/'RawAxiomAudit.log').read_text().splitlines() if line.startswith('RAW_SUMMARY ')]
assert raw_summaries == [raw['summary']]
assert set(raw['summary']['modules']) == expected_modules
assert set(raw['summary']['reachable_axioms']) <= allowed
display_path = artifact/'repetition-explicit-display/verification.json'
display = read(display_path)
assert display['result'] == 'passed' and display['exit_code'] == 0
assert display['proof_source_commit'] == display['primary_checkout_head'] == head
assert display['proof_source_kind'] == 'published' and display['primary_receipt_sha256'] == sha(main_path)
assert {r['path']: r['sha256'] for r in display['proof_inputs']} == frozen
assert display['display_runner_sha256'] == sha(Path('research/repetition-formalization/tools/run_explicit_round3.py'))
assert display['display_tool_sha256'] == sha(Path('research/repetition-formalization/tools/ExplicitStatementsRound3.lean'))
assert sha(display_path.parent/'source/ExplicitStatementsRound3.lean') == display['display_tool_sha256']
assert sha(display_path.parent/'source/selection.json') == display['selection_sha256']
for name, key in [('explicit-statements.txt', 'log_sha256'), ('explicit-statements.json', 'explicit_statements_sha256'), ('explicit-definitions.json', 'explicit_definitions_sha256')]:
    assert sha(display_path.parent/name) == display[key]
assert display['theorem_count'] == 14 and display['definition_count'] == 43
summary = {'schema': 1, 'result': 'authenticated_hosted_canonical_pass', 'checked_commit': head,
           'checked_tree': '79da23741028364b7a14cd8f350b9da2b6872422',
           'canonical_inputs_matched': 217, 'helpers_matched': 7, 'imported_scientific_modules': 213,
           'combined_unique_theorem_records': 2998, 'repetition_records_exactly_match_accepted_claims': 1251,
           'round_three_records': 498, 'inspected_project_declarations': main['inspected_project_declarations'],
           'seal_result': 'passed', 'dependency_pins': 9,
           'main_receipt_sha256': sha(main_path), 'seal_sha256': sha(seal_path),
           'raw_receipt_sha256': sha(raw_path), 'raw_summary': raw['summary'],
           'explicit_display_receipt_sha256': sha(display_path), 'displayed_theorems': 14, 'displayed_definitions': 43,
           'qualification': 'All checks here authenticate actual hosted receipts, logs, source hashes and accepted theorem rows. No local Lean replay is performed. External compiled dependencies and Lean kernel are reused. Compiled object hashes and snapshot checks were produced in the successful hosted run; the full object/snapshot files are not part of this ZIP.'}
artifact.with_suffix('.authenticated.json').write_text(json.dumps(summary, indent=2) + '\n')
print(json.dumps({k: v for k, v in summary.items() if k != 'raw_summary'}, indent=2))
print(json.dumps({k: v for k, v in raw['summary'].items() if k != 'modules'}, indent=2))
