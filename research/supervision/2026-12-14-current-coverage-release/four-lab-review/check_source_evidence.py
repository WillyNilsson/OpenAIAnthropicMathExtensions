#!/usr/bin/env python3
"""Read-only reconstruction of source/evidence identities for the review.

This verifies receipt bindings and recorded logs; it does not rerun Lean or
authenticate external compiled caches from source. Output is outside the clone.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE / 'source'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
REPORT = {'schema': 'supervisor-four-lab-source-evidence-review-v1',
          'observed_at_utc': datetime.now(timezone.utc).isoformat(),
          'scope': 'Read-only source, recorded-log, and receipt identity checks; no new Lean replay.',
          'editions': [], 'errors': []}


def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def get(ref, path):
    return git('show', ref + ':' + path)


def check(ok, text):
    if not ok:
        REPORT['errors'].append(text)
    return bool(ok)


def record_inputs(inputs, proof, head):
    result = []
    for row in inputs:
        p = row['path']
        source, published = get(proof, p), get(head, p)
        good = check(sha(source) == row['sha256'] and blob(source) == row['git_blob'],
                     f'{head}: frozen input mismatch: {p}')
        same = check(source == published, f'{head}: evidence edition changed input: {p}')
        result.append({'path': p, 'module': row.get('module'), 'git_blob': row['git_blob'],
                       'sha256': row['sha256'], 'frozen_matches_receipt': good,
                       'evidence_head_unchanged': same})
    return result


def check_logs(receipt, reader, label):
    for row in receipt['stages']:
        check(row['exit_code'] == 0, f'{label}: nonzero stage: {row["name"]}')
        check(sha(reader(row['log'])) == row['log_sha256'],
              f'{label}: stage log digest: {row["name"]}')
    inv = reader('theorems.json')
    check(sha(inv) == receipt['theorems_sha256'], f'{label}: inventory digest')
    records = json.loads(inv)
    check(len(records) == receipt['exported_theorems'], f'{label}: inventory count')
    check(len({x['name'] for x in records}) == len(records), f'{label}: duplicate theorem name')
    check(all(set(x['axioms']) <= ALLOWED for x in records), f'{label}: nonstandard axiom')
    audit = next(x for x in receipt['stages'] if x['name'] in
                 {'ObservationFourLabAudit', 'ObservationConverseAudit'})
    text = reader(audit['log']).decode()
    reported = [json.loads(x[6:]) for x in text.splitlines() if x.startswith('AUDIT ')]
    check(reported == records, f'{label}: audit output/inventory mismatch')
    m = re.search(r'^INSPECTED (\d+)$', text, re.M)
    check(m is not None and int(m[1]) == receipt['inspected_declarations'],
          f'{label}: inspected count')
    return records


for pr, head, directory in [
    (14, '0ee7082056707fe16f47831f2064ef2012bc1a0f', 'research/four-lab-formalization/verification'),
    (19, '4310383dbd33a9ddf228bd6396debe6e27d4cad2', 'research/four-lab-formalization/verification/coded-cores'),
    (24, '08f9402f9e7ddcdc691978c0353fa164b61276c7', 'research/four-lab-converse/verification'),
]:
    binding = json.loads(get(head, directory + '/source-binding.json'))
    proof = binding['proof_source_commit']
    data = get(head, directory + '/verification.json')
    receipt = json.loads(data)
    check(sha(data) == binding['verification_receipt_sha256'], f'PR{pr}: receipt binding')
    tree = git('rev-parse', proof + '^{tree}').decode().strip()
    check(tree == binding['proof_source_tree'], f'PR{pr}: frozen tree binding')
    check(receipt['result'] == 'passed', f'PR{pr}: receipt did not pass')
    checked = record_inputs(receipt['inputs'], proof, head)
    records = check_logs(receipt, lambda p: get(head, directory + '/' + p), f'PR{pr}')
    binding_rows = {x['path']: (x['sha256'], x['git_blob']) for x in binding['checked_inputs']}
    actual_rows = {x['path']: (x['sha256'], x['git_blob']) for x in receipt['inputs']}
    check(binding_rows == actual_rows, f'PR{pr}: input binding list differs')
    manifest = json.loads(get(proof, 'lake-manifest.json'))
    pins = {x['name']: x['rev'] for x in manifest['packages']}
    check(all(x['expected'] == x['actual'] == pins[x['name']] and x['tracked_sources_clean']
              for x in receipt['dependencies']), f'PR{pr}: reported dependency identities')
    check(set(pins) == {x['name'] for x in receipt['dependencies']}, f'PR{pr}: dependency list')
    REPORT['editions'].append({'pr': pr, 'head': head, 'proof_source': proof, 'proof_tree': tree,
        'receipt_sha256': sha(data), 'strict_stages': len(receipt['stages']) - 1,
        'fresh_replay': receipt['stages'][-1], 'inputs': checked,
        'exported_theorems': len(records), 'inspected_declarations': receipt['inspected_declarations'],
        'dependencies': pins, 'toolchain': receipt['toolchain'],
        'trust_boundary': receipt['trust_boundary']})

head = REPORT['editions'][-1]['head']
directory = 'research/four-lab-converse/verification'
receipt = json.loads(get(head, directory + '/verification.json'))
local_records = json.loads(get(head, directory + '/theorems.json'))
hosted = json.loads((HERE / 'latest-hosted/verification.json').read_text())
hosted_records = check_logs(hosted, lambda p: (HERE/'latest-hosted'/p).read_bytes(), 'latest-hosted')
check(hosted['inputs'] == receipt['inputs'], 'latest hosted inputs differ from frozen source inputs')
check(hosted_records == local_records, 'latest hosted theorem inventory differs')
merge_tree = git('rev-parse', hosted['checkout_base'] + '^{tree}').decode().strip()
head_tree = git('rev-parse', head + '^{tree}').decode().strip()
check(merge_tree == head_tree, 'latest hosted merge tree differs from evidence-head tree')
REPORT['latest_hosted'] = {'run_id': 49356579079, 'job_id': 151891926521,
    'artifact_id': 16794666518, 'artifact_sha256': sha((HERE/'latest-hosted-16794666518.zip').read_bytes()),
    'checkout_commit': hosted['checkout_base'], 'checkout_tree': merge_tree, 'head_tree': head_tree,
    'input_count': len(hosted['inputs']), 'inputs_equal_frozen_source_receipt': hosted['inputs'] == receipt['inputs'],
    'theorem_inventory_identical': hosted_records == local_records,
    'fresh_replay': hosted['stages'][-1], 'receipt_sha256': sha((HERE/'latest-hosted/verification.json').read_bytes())}

raw = json.loads(get(head, directory + '/raw-body/verification.json'))
check(raw['result'] == 'passed' and raw['exit_code'] == 0, 'raw audit did not pass')
check(raw['proof_inputs'] == [x for x in receipt['inputs'] if 'module' in x], 'raw audit proof input mismatch')
check(set(raw['summary']['reachable_axioms']) <= ALLOWED, 'raw audit axiom mismatch')
check(raw['summary']['unsafe_declarations_included'] == raw['summary']['partial_declarations_included'] == 0,
      'raw audit unsafe/partial dependency present')
check(sha(get(head, 'research/four-lab-converse/verification-extra/RawAxiomAudit.lean')) == raw['raw_audit_sha256'],
      'raw scanner hash mismatch')
check(sha(get(head, 'research/four-lab-converse/verification-extra/run_raw_audit.py')) == raw['runner_sha256'],
      'raw scanner runner hash mismatch')
check(sha(get(head, directory + '/raw-body/RawAxiomAudit.log')) == raw['log_sha256'], 'raw audit log hash')
REPORT['raw_body_audit'] = {'result': raw['result'], 'summary': raw['summary'],
    'seconds': raw['seconds'], 'source_sha256': raw['raw_audit_sha256'],
    'runner_sha256': raw['runner_sha256'], 'log_sha256': raw['log_sha256'],
    'main_result_at_time': raw['main_result_after'],
    'note': 'The main replay was still running when the supplemental audit ended; later main success is separately evidenced.'}

upstream = json.loads(get(head, 'research/four-lab-converse/UPSTREAM.json'))
REPORT['upstream_reuse'] = []
for row in upstream['sources']:
    original = get(row['source_commit'], row['source_path'])
    copied = get(head, row['path'])
    check(original == copied and sha(copied) == row['sha256'] and blob(copied) == row['git_blob'],
          'Upstream copy mismatch: ' + row['path'])
    entry = dict(row)
    entry['immutable_source_matches'] = original == copied
    entry['current_branch_aliases'] = []
    for other in ['0390327574efb1f195697fbd25cd99575638d0a0', '3127d504abc02b52dba5cd654d51ef3941842b35']:
        result = subprocess.run(['git', 'cat-file', '-e', other + ':' + row['source_path']], cwd=ROOT,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if result.returncode == 0:
            alias = get(other, row['source_path'])
            entry['current_branch_aliases'].append({'head': other, 'path': row['source_path'],
                                                   'git_blob': blob(alias), 'identical': alias == copied})
    REPORT['upstream_reuse'].append(entry)

REPORT['ancestry'] = []
chain = ['ac6d56bef016fb011afe745dc5c7b6ccbfbc4cf3'] + [x['head'] for x in REPORT['editions']]
for a, b in zip(chain, chain[1:]):
    ok = subprocess.run(['git', 'merge-base', '--is-ancestor', a, b], cwd=ROOT).returncode == 0
    check(ok, f'Expected ancestry missing: {a} -> {b}')
    REPORT['ancestry'].append({'ancestor': a, 'descendant': b, 'confirmed': ok})
REPORT['source_checkout_clean'] = not git('status', '--porcelain').strip()
REPORT['result'] = 'passed' if not REPORT['errors'] else 'issues'
(HERE/'source-evidence-check.json').write_text(json.dumps(REPORT, indent=2) + '\n')
print(json.dumps({'result': REPORT['result'], 'errors': REPORT['errors'],
                  'editions': [{k: d[k] for k in ['pr','head','proof_source','strict_stages',
                              'exported_theorems','inspected_declarations']} for d in REPORT['editions']],
                  'latest_hosted': REPORT['latest_hosted'], 'upstream_count': len(REPORT['upstream_reuse']),
                  'divergent_aliases': [a for e in REPORT['upstream_reuse']
                                        for a in e['current_branch_aliases'] if not a['identical']],
                  'source_checkout_clean': REPORT['source_checkout_clean']}, indent=2))
raise SystemExit(0 if not REPORT['errors'] else 1)
