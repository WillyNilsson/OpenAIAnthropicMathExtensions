"""Check actual scoped receipts against the frozen checkout and downloaded logs."""
import hashlib
import json
from pathlib import Path
import sys

artifact = Path(sys.argv[1])
expected_theorems = Path(sys.argv[2])
merge_commit = '7779b80f9ee71a0e625166a58d5cdddfc8ea488c'
allowed = {'Classical.choice', 'Quot.sound', 'propext'}
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
receipts = [(p, json.loads(p.read_text())) for p in artifact.rglob('verification.json')]
main_path, main = next((p, r) for p, r in receipts if 'stages' in r)
assert main['result'] == 'passed' and main['checkout_base'] == merge_commit
assert 'version 4.33.1,' in main['toolchain']
assert main['stages'] and all(s['exit_code'] == 0 for s in main['stages'])
assert main['stages'][-1]['name'] == 'fresh-kernel'
for stage in main['stages']:
    assert sha(main_path.parent / stage['log']) == stage['log_sha256'], stage['name']
for source in main['inputs']:
    assert sha(Path(source['path'])) == source['sha256'], source['path']
assert all(d['expected'] == d['actual'] and d['tracked_sources_clean'] for d in main['dependencies'])
theorem_file = main_path.parent / 'theorems.json'
assert sha(theorem_file) == main['theorems_sha256']
theorems = json.loads(theorem_file.read_text())
assert len(theorems) == len({r['name'] for r in theorems}) == main['exported_theorems']
assert all(set(r['axioms']) <= allowed for r in theorems)
expected = json.loads(expected_theorems.read_text())
assert {r['name']: r for r in theorems} == {r['name']: r for r in expected}
raw_records = []
for raw_path, raw in receipts:
    if 'summary' not in raw:
        continue
    assert raw['result'] == 'passed' and raw['exit_code'] == 0
    assert raw['proof_source_commit'] == raw['main_checkout_base'] == merge_commit
    assert raw['main_result_before'] == raw['main_result_after'] == 'passed'
    assert raw['main_receipt_sha256_before'] == raw['main_receipt_sha256_after'] == sha(main_path)
    assert sha(raw_path.parent / 'RawAxiomAudit.log') == raw['log_sha256']
    for key in ('proof_inputs', 'main_configuration_inputs', 'supplemental_inputs'):
        for source in raw.get(key, []):
            assert sha(Path(source['path'])) == source['sha256'], source['path']
    assert set(raw['summary']['reachable_axioms']) <= allowed
    raw_records.append({'receipt': str(raw_path.relative_to(artifact)),
                        'receipt_sha256': sha(raw_path), 'summary': raw['summary'],
                        'exit_code': raw['exit_code'],
                        'main_receipt_unchanged': True,
                        'proof_source_commit': raw['proof_source_commit']})
summary = {
    'schema': 1, 'result': 'authenticated_hosted_scoped_pass',
    'checked_commit': merge_commit,
    'checked_tree': '79da23741028364b7a14cd8f350b9da2b6872422',
    'head_commit': 'cf1a277b67c791970108a5e9e37e7e857b26b2bb',
    'main_receipt': str(main_path.relative_to(artifact)),
    'main_receipt_sha256': sha(main_path),
    'source_and_configuration_hashes_matched': len(main['inputs']),
    'successful_stage_and_log_bindings': len(main['stages']),
    'dependency_pins_matched': len(main['dependencies']),
    'exported_theorem_records': len(theorems),
    'inspected_project_declarations': main['inspected_declarations'],
    'accepted_theorem_file': str(expected_theorems),
    'accepted_theorem_file_sha256': sha(expected_theorems),
    'accepted_theorem_rows_match_exactly_by_name': True,
    'raw_audits': raw_records,
    'qualification': 'The actual hosted job rebuilt these exact source bytes and ran its audits and fresh replay. The artifact ZIP digest and all available receipt/log/source hashes are checked. Compiled object hashes are recorded by the hosted verifier; the object files are not included in this artifact and are not independently recomputed here. This is not a local Lean rerun, a full dependency rebuild, or an independently implemented kernel.'
}
destination = artifact.with_suffix('.authenticated.json')
destination.write_text(json.dumps(summary, indent=2) + '\n')
print(json.dumps({k: v for k, v in summary.items() if k != 'raw_audits'}, indent=2))
for raw in raw_records:
    print(json.dumps({'raw_receipt': raw['receipt'],
                      **{k: v for k, v in raw['summary'].items() if k != 'modules'},
                      'modules': len(raw['summary']['modules'])}, indent=2))
