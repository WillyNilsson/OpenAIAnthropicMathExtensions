#!/usr/bin/env python3
"""Compare two already authenticated completed runs; never invoke Lean.

Original receipts are read-only. A new derived comparison is written only
after the local/hosted bindings, source identities, logs and results agree.
"""
from datetime import datetime, timezone
from pathlib import Path
import argparse
import hashlib
import json
import subprocess


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, required=True)
    args = parser.parse_args()
    repo = args.repo.resolve()
    packet = repo / 'research/four-lab-exact-fidelity'
    verification = packet / 'verification'
    output = verification / 'completed-run-comparison.json'
    require(not output.exists(), 'Output already exists; original reports are never overwritten')
    guards = {}

    def read(path):
        value = path.read_bytes()
        guards[path] = hashlib.sha256(value).hexdigest()
        return value

    def load(path):
        return json.loads(read(path))

    def ref(path):
        return {'path': path.relative_to(repo).as_posix(), 'sha256': digest(path)}

    local_binding_path = verification / 'local-evidence/source-binding.json'
    hosted_binding_path = verification / 'hosted-source-binding.json'
    local_binding, hosted_binding = load(local_binding_path), load(hosted_binding_path)
    bindings = [local_binding, hosted_binding]
    require(all(b['result'] == 'passed' for b in bindings), 'Both source bindings must pass')
    source = local_binding['proof_source_commit']
    tree = local_binding['proof_source_tree']
    require(hosted_binding['proof_source_commit'] == source and hosted_binding['proof_source_tree'] == tree,
            'Bindings target different proof sources')
    actual_tree = subprocess.check_output(['git', 'rev-parse', source + '^{tree}'], cwd=repo, text=True).strip()
    require(actual_tree == tree and hosted_binding['full_tree_identity'] is True,
            'Frozen source or hosted full tree differs')
    main_dirs = [verification / 'local-evidence/local/main',
                 verification / 'hosted/four-lab-exact-fidelity-verified']
    raw_dirs = [verification / 'local-evidence/local/raw',
                verification / 'hosted/four-lab-exact-fidelity-raw-audit']
    mains, raws, theorem_bytes = [], [], []
    for binding, main_dir, raw_dir in zip(bindings, main_dirs, raw_dirs):
        main_path, raw_path = main_dir / 'verification.json', raw_dir / 'verification.json'
        require(binding['main_receipt_sha256'] == digest(main_path) and
                binding['raw_receipt_sha256'] == digest(raw_path), 'Binding receipt digest differs')
        m, r = load(main_path), load(raw_path)
        require(m['result'] == r['result'] == 'passed' and r['exit_code'] == 0,
                'An original run did not pass')
        require(r['main_result_before'] == r['main_result_after'] == 'passed' and
                r['main_receipt_sha256_before'] == r['main_receipt_sha256_after'] == digest(main_path),
                'Raw audit did not follow the completed main run')
        for stage in m['stages']:
            require(stage['exit_code'] == 0, 'An actual stage failed')
            log = main_dir / stage['log']
            require(hashlib.sha256(read(log)).hexdigest() == stage['log_sha256'], 'Stage log changed')
        require(hashlib.sha256(read(raw_dir / 'RawAxiomAudit.log')).hexdigest() == r['log_sha256'],
                'Raw audit log changed')
        theorems = read(main_dir / 'theorems.json')
        require(hashlib.sha256(theorems).hexdigest() == m['theorems_sha256'], 'Theorem inventory changed')
        require(len(json.loads(theorems)) == m['exported_theorems'], 'Theorem count differs')
        mains.append(m)
        raws.append(r)
        theorem_bytes.append(theorems)
    require(theorem_bytes[0] == theorem_bytes[1], 'Exact theorem types or axiom lists differ')
    main_keys = ['inputs', 'upstream_sources', 'dependencies', 'inherited_pin_check',
                 'toolchain', 'trust_boundary', 'mathlib_roots', 'exported_theorems',
                 'inspected_declarations', 'theorems_sha256']
    raw_keys = ['proof_inputs', 'main_configuration_inputs', 'supplemental_inputs',
                'dependencies', 'toolchain', 'summary', 'trust_boundary']
    for key in main_keys:
        require(mains[0][key] == mains[1][key], 'Main comparison differs: ' + key)
    for key in raw_keys:
        require(raws[0][key] == raws[1][key], 'Raw comparison differs: ' + key)
    require(raws[0]['summary']['unsafe_declarations_included'] == 0 and
            raws[0]['summary']['partial_declarations_included'] == 0 and
            set(raws[0]['summary']['reachable_axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'},
            'Unexpected raw trust dependency')
    claims_path = packet / 'claims.json'
    claims = load(claims_path)
    require(claims['proof_source_commit'] == source and claims['proof_source_tree'] == tree,
            'Claim registration targets another source')
    require(claims['new_exported_theorem_count'] + claims['reused_exported_theorem_count'] ==
            claims['combined_exported_theorem_count'] == mains[0]['exported_theorems'], 'Claim count differs')
    require(claims['main_evidence']['sha256'] == digest(main_dirs[1] / 'verification.json') and
            claims['raw_evidence']['sha256'] == digest(raw_dirs[1] / 'verification.json'),
            'Claim register does not refer to these hosted originals')
    inputs = mains[0]['inputs'] + raws[0]['supplemental_inputs']
    require(len({row['path'] for row in inputs}) == len(inputs), 'Duplicate protected input')
    for row in inputs:
        path = repo / row['path']
        original = subprocess.check_output(['git', 'show', source + ':' + row['path']], cwd=repo)
        require(read(path) == original and hashlib.sha256(original).hexdigest() == row['sha256'],
                'Protected source changed: ' + row['path'])
    report = {
        'schema': 'four-lab-exact-fidelity-completed-run-comparison-v1',
        'result': 'passed',
        'checked_utc': datetime.now(timezone.utc).isoformat(timespec='seconds').replace('+00:00', 'Z'),
        'proof_source_commit': source, 'proof_source_tree': tree,
        'hosted_checkout_commit': hosted_binding['hosted_checkout_commit'],
        'hosted_source_full_tree_identity': True,
        'local_source_binding': ref(local_binding_path), 'hosted_source_binding': ref(hosted_binding_path),
        'claim_register': ref(claims_path),
        'main_comparison_keys_identical': main_keys, 'raw_comparison_keys_identical': raw_keys,
        'theorem_inventory_bytes_identical': True, 'protected_input_count': len(inputs),
        'protected_inputs_unchanged': True,
        'new_public_theorems': claims['new_exported_theorem_count'],
        'reused_public_theorems': claims['reused_exported_theorem_count'],
        'combined_public_theorems': mains[0]['exported_theorems'],
        'inspected_declarations': mains[0]['inspected_declarations'],
        'raw_summary': raws[0]['summary'],
        'timings_seconds': {label: {key: binding[key] for key in
            ['strict_rebuild_seconds', 'fresh_replay_seconds', 'raw_audit_seconds']}
            for label, binding in zip(['local', 'hosted'], bindings)},
        'comparator_sha256': digest(Path(__file__).resolve()),
        'trust_boundary': {
            'new_Lean_execution_by_this_comparator': False,
            'independently_implemented_kernel': False,
            'all_dependency_sources_recompiled': False,
            'compiled_dependency_cache_authenticated_from_source': False,
            'scope': 'Read-only equality check of separately authenticated actual completed local and hosted runs, original logs, frozen source inputs and exact theorem inventories. This is evidence bookkeeping, not a new proof verifier or scientific peer review.'
        }
    }
    for path, expected in guards.items():
        require(digest(path) == expected, 'Evidence changed during comparison: ' + str(path))
    with output.open('x') as stream:
        json.dump(report, stream, indent=2)
        stream.write('\n')
    print(json.dumps({key: report[key] for key in ['result', 'proof_source_commit', 'protected_input_count',
                      'new_public_theorems', 'reused_public_theorems', 'timings_seconds']}, indent=2))


if __name__ == '__main__':
    main()
