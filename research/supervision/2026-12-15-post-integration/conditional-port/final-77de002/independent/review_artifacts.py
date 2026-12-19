#!/usr/bin/env python3
"""Read-only review of authentic hosted artifacts; never executes Lean or project code."""
from pathlib import Path, PurePosixPath
from collections import Counter, defaultdict
import datetime as dt
import hashlib
import json
import re
import stat
import subprocess
import sys
import zipfile

ROOT = Path('/workspace/scratch/f1a1d7838d14/conditional-port-review')
OUT = Path(__file__).resolve().parent
HEAD = '77de002b12685bdc5807003299fce5c0034dc42c'
TREE = '40fece8007c150a74a6b945aa06b4df69bb929c1'
REPO = 'WillyNilsson/conditional-information-fluctuations'
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}
PIPELINE = 'e54accd4d2753bddebc7a485cad6f6ca73ec6df5'
SELECTED = ['ConditionalFluctuations.' + n for n in [
    'second_moment_bound', 'variance_bound', 'variance_identity', 'zero_width',
    'second_moment_sharp', 'variance_sharp']]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read_json(p):
    return json.loads(Path(p).read_text())


def write_json(name, value):
    (OUT / name).write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')


def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT, text=True).strip()


def static_contract():
    assert git('rev-parse', 'HEAD') == HEAD
    assert git('rev-parse', 'HEAD^{tree}') == TREE
    assert not git('status', '--porcelain')
    freeze_path = 'publication/palomar-port/hosted-2026-12-15-r5/source-freeze.json'
    freeze = read_json(ROOT / freeze_path)
    inputs = freeze['inputs']
    assert len(inputs) == freeze['input_file_count'] == 142
    assert all(sha((ROOT / p).read_bytes()) == h for p, h in inputs.items())
    by_module = {}
    for p in inputs:
        if not p.endswith('.lean'):
            continue
        base = 'formal/vendor/QICLean/' if p.startswith('formal/vendor/QICLean/') else 'formal/'
        name = p.removeprefix(base).removesuffix('.lean').replace('/', '.')
        assert name not in by_module
        by_module[name] = p
    ordered, seen = [], set()
    def visit(name):
        if name in seen or name not in by_module:
            return
        seen.add(name)
        for dep in re.findall(r'^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)\s*$',
                              (ROOT / by_module[name]).read_text(), re.M):
            visit(dep)
        ordered.append(name)
    visit('ConditionalFluctuationsPort')
    assert len(by_module) == 117 and len(ordered) == 113
    assert set(by_module) - seen == {'AuditAll', 'ConditionalFluctuationsAudit',
        'ConditionalFluctuationsChallenge', 'ConditionalFluctuationsRawAudit'}
    comparator = read_json(ROOT / 'formal/comparator.json')
    assert comparator['theorem_names'] == SELECTED
    assert comparator['definition_names'] == []
    assert set(comparator['permitted_axioms']) == ALLOWED
    return freeze_path, inputs, ordered, comparator


def authenticate_archive(kind, zip_path):
    api = read_json(OUT / f'{kind}-api.json')
    run, jobs, artifact = api['run'], api['jobs']['jobs'], api['artifact']
    assert run['status'] == 'completed' and run['conclusion'] == 'success'
    assert run['head_sha'] == HEAD and run['head_commit']['tree_id'] == TREE
    assert run['event'] == 'push' and run['run_attempt'] == 1
    expected_run = 49460900472 if kind == 'source' else 49460904455
    expected_job = 152257408036 if kind == 'source' else 152257510299
    assert run['id'] == expected_run
    job = next(j for j in jobs if j['id'] == expected_job)
    assert job['head_sha'] == HEAD and job['status'] == 'completed' and job['conclusion'] == 'success'
    step = next(s for s in job['steps'] if s['number'] == (7 if kind == 'source' else 16))
    assert step['status'] == 'completed' and step['conclusion'] == 'success'
    assert artifact['workflow_run']['head_sha'] == HEAD
    assert artifact['workflow_run']['id'] == run['id'] and not artifact['expired']
    blob = zip_path.read_bytes()
    digest = sha(blob)
    assert len(blob) == artifact['size_in_bytes']
    assert 'sha256:' + digest == artifact['digest']
    members, contents = [], {}
    with zipfile.ZipFile(zip_path) as z:
        assert sum(i.file_size for i in z.infolist()) < 256 * 1024 * 1024
        for item in z.infolist():
            p = PurePosixPath(item.filename)
            assert not p.is_absolute() and '..' not in p.parts
            assert '\\' not in item.filename and ':' not in item.filename
            assert not stat.S_ISLNK(item.external_attr >> 16)
            if item.is_dir():
                continue
            assert item.filename not in contents
            data = z.read(item)
            assert len(data) == item.file_size
            contents[item.filename] = data
            members.append({'path': item.filename, 'bytes': len(data), 'sha256': sha(data)})
    write_json(f'{kind}-archive-members.json', members)
    binding = {'run_id': run['id'], 'job_id': job['id'], 'artifact_id': artifact['id'],
        'head_commit': HEAD, 'head_tree': TREE, 'run_url': run['html_url'],
        'job_url': job['html_url'], 'artifact_name': artifact['name'],
        'original_zip': str(zip_path), 'zip_bytes': len(blob), 'zip_sha256': digest,
        'github_digest_matched': True, 'members': len(members),
        'completed_at': job['completed_at'], 'relevant_step': step}
    return contents, binding


def source_review(contents, binding, inputs, ordered, comparator):
    assert 'failure.json' not in contents and 'failed-command.json' not in contents
    verification = json.loads(contents['verification.json'])
    assert verification['status'] == 'passed' and verification['inputs'] == inputs
    assert verification['selected_theorems'] == SELECTED
    assert verification['structure']['proof_closure_modules'] == len(ordered)
    assert verification['structure']['regular_lean_files'] == 117
    stages = verification['stages']
    expected = [(['lake', 'build', n], f'build-{n}.log') for n in ordered]
    expected += [(['lake', 'build', 'ConditionalFluctuationsChallenge'], 'build-challenge.log'),
        (['lake', 'env', 'lean', '-j1', '-DwarningAsError=true', 'AuditAll.lean'], 'historical-audit.log'),
        (['lake', 'env', 'lean', '-j1', '-DwarningAsError=true', 'ConditionalFluctuationsAudit.lean'], 'all-source-axioms.log'),
        (['lake', 'env', 'lean', '-j1', '-DautoImplicit=false', '-DwarningAsError=true', '--run', 'ConditionalFluctuationsRawAudit.lean'], 'raw-body-axioms.log'),
        (['lake', 'env', 'leanchecker', '--fresh', '-v', 'ConditionalFluctuationsPort'], 'fresh-kernel.log')]
    assert len(stages) == len(expected) == 118
    for stage, (command, name) in zip(stages, expected):
        assert stage['command'] == command and stage['log'] == name
        assert stage['exit_code'] == 0 and stage['seconds'] >= 0
        assert sha(contents[name]) == stage['log_sha256']
    manifest = read_json(ROOT / 'formal/lake-manifest.json')
    git_deps = {d['name']: d for d in manifest['packages'] if d['type'] == 'git'}
    assert set(verification['dependencies']) == set(git_deps)
    for name, dep in verification['dependencies'].items():
        assert dep['revision'] == git_deps[name]['rev'] and dep['url'] == git_deps[name]['url']
        assert dep['tracked_clean'] is True
    historical = [json.loads(s.removeprefix('AXIOM_AUDIT '))
        for s in contents['historical-audit.log'].decode().splitlines() if s.startswith('AXIOM_AUDIT ')]
    assert len(historical) == 950
    assert 'AXIOM_AUDIT_COUNT 950' in contents['historical-audit.log'].decode().splitlines()
    claims = [n for c in read_json(ROOT / 'formal/CLAIMS.json') for n in c['declarations']]
    assert len(claims) == len(set(claims)) == verification['historical_claim_declaration_count'] == 61
    assert set(claims) <= {r['name'] for r in historical}
    assert all(set(r['axioms']) <= ALLOWED for r in historical)
    raw_lines = contents['raw-body-axioms.log'].decode().splitlines()
    roots = [json.loads(s.removeprefix('RAW_ROOTS ')) for s in raw_lines if s.startswith('RAW_ROOTS ')]
    summaries = [json.loads(s.removeprefix('RAW_SUMMARY ')) for s in raw_lines if s.startswith('RAW_SUMMARY ')]
    assert len(roots) == 113 and len(summaries) == 1
    assert raw_lines.count('RAW_AXIOM_AUDIT_PASSED') == 1
    raw = summaries[0]
    assert raw == verification['raw_body_audit']
    assert len({r['module'] for r in roots}) == 113
    assert {r['module'] for r in roots} == set(raw['modules']) == set(ordered)
    assert all(len(r['names']) == len(set(r['names'])) for r in roots)
    raw_by_module = {r['module']: set(r['names']) for r in roots}
    raw_names = set().union(*raw_by_module.values())
    assert len(raw_names) == raw['root_declarations'] == 2503
    assert raw['reachable_declarations'] == 70007
    assert set(raw['reachable_axioms']) == ALLOWED
    assert raw['unsafe_declarations_included'] == raw['partial_declarations_included'] == 0
    assert set(SELECTED + claims) <= raw_names
    export_lines = contents['all-source-axioms.log'].decode().splitlines()
    occurrences = [json.loads(s.removeprefix('PORT_AXIOM_AUDIT '))
        for s in export_lines if s.startswith('PORT_AXIOM_AUDIT ')]
    assert occurrences == json.loads(contents['audited-occurrences.json'])
    assert len(occurrences) == verification['audited_occurrence_count'] == 2017
    assert export_lines.count('PORT_AXIOM_AUDIT_COUNT 2017') == 1
    assert export_lines.count('PORT_MODULE_COUNT 113') == 1
    groups = defaultdict(list)
    pairs = set()
    for row in occurrences:
        assert set(row) == {'module', 'name', 'kind', 'type', 'axioms'}
        assert row['kind'] in {'theorem', 'declaration'} and row['type']
        assert set(row['axioms']) <= ALLOWED
        pair = (row['module'], row['name'])
        assert pair not in pairs and row['name'] in raw_by_module[row['module']]
        pairs.add(pair)
        groups[row['name']].append(row)
    merged = []
    repeated = []
    for name in sorted(groups):
        group = groups[name]
        fields = {k:v for k,v in group[0].items() if k != 'module'}
        assert all({k:v for k,v in row.items() if k != 'module'} == fields for row in group)
        modules = sorted(row['module'] for row in group)
        if len(group) > 1:
            assert fields['kind'] == 'theorem'
            repeated.append({'name': name, 'modules': modules, 'extra_occurrences': len(group)-1})
        merged.append({**fields, 'modules': modules})
    assert len(merged) == verification['audited_declaration_count'] == 2005
    assert merged == json.loads(contents['audited-declarations.json'])
    assert set(SELECTED + claims) <= set(groups)
    objects = verification['objects_before_after_fresh']
    assert objects and all(re.fullmatch('[0-9a-f]{64}', h) for h in objects.values())
    fresh = contents['fresh-kernel.log']
    assert fresh
    write_json('repeated-exported-theorems.json', repeated)
    write_json('source-command-log-bindings.json', stages)
    return {**binding, 'status': 'independent artifact review passed', 'input_count': len(inputs),
        'commands_executed': len(stages), 'all_command_exit_codes_zero': True,
        'all_command_log_hashes_matched': True, 'substantive_modules': len(ordered),
        'historical_audit_rows': len(historical), 'historical_claim_declarations': len(claims),
        'exported_occurrences': len(occurrences), 'unique_exported_declarations': len(merged),
        'occurrence_kinds': dict(Counter(row['kind'] for row in occurrences)),
        'unique_kinds': dict(Counter(row['kind'] for row in merged)),
        'repeated_names': len(repeated), 'repeat_extra_occurrences': sum(r['extra_occurrences'] for r in repeated),
        'raw_body_audit': raw, 'dependency_revisions': verification['dependencies'],
        'fresh_replay_command': stages[-1], 'fresh_replay_log_bytes': len(fresh),
        'object_fingerprints_in_executed_verifier_record': len(objects),
        'object_limitation': 'Compiled objects are not recompiled or independently rehashed here; their pre/post equality is checked by the authenticated executed verifier.',
        'official_preflight': 'Reviewed separately; not inferred from source verification.'}


def official_review(contents, binding, inputs, ordered, comparator):
    assert set(contents) == {'mechanical-report.json'}
    report = json.loads(contents['mechanical-report.json'])
    assert report['status'] == 'pass' and report['stage'] == 'complete'
    assert not report['errors'] and not report['warnings']
    assert report['source']['commit'] == HEAD and report['source']['repository'] == REPO
    assert report['source']['project_path'] == 'formal'
    assert report['pipeline_commit'] == PIPELINE
    assert report['execution_profile'] == 'palomar-standard-v1'
    assert report['workflow_url'] == binding['run_url']
    actual_comparator = report['comparator']
    for key, value in comparator.items():
        assert actual_comparator[key] == value
    assert actual_comparator['sha256'] == inputs['formal/comparator.json']
    for key, path in [('challenge', 'formal/ConditionalFluctuationsChallenge.lean'),
                      ('solution', 'formal/ConditionalFluctuationsSolution.lean'),
                      ('lake_manifest', 'formal/lake-manifest.json')]:
        assert report[key]['path'] == path and report[key]['sha256'] == inputs[path]
    assert report['challenge']['untrusted_sources'] == []
    assert report['challenge']['trust_level'] == 'high'
    assert all(n.startswith('Mathlib.') for n in report['challenge']['direct_imports'])
    assert report['source_requirements']['files_checked'] == 117
    assert report['source_requirements']['module_required'] is True
    protected = json.loads(report['protected_config'])
    assert sha(report['protected_config'].encode()) == report['protected_config_sha256']
    assert protected['definition_names'] == [] and protected['theorem_names'] == SELECTED
    assert set(protected['permitted_axioms']) == ALLOWED
    assert protected['solution_module'] == 'ConditionalFluctuationsSolution'
    assert report['lean_toolchain'] == 'leanprover/lean4:v4.35.0'
    attempts = report['kernel_attempts']
    assert {k['name'] for k in attempts} == {'con-ron', 'nanoda'} and len(attempts) == 2
    assert all(k['exit_code'] == 0 and k['status'] == 'accepted' and k['reason'] == 'complete' for k in attempts)
    assert 'Lean default kernel accepts the solution' in report['comparator_log_tail']
    return {**binding, 'status': 'independent artifact review passed',
        'mechanical_report_sha256': sha(contents['mechanical-report.json']),
        'pipeline_commit': report['pipeline_commit'], 'selected_theorems': SELECTED,
        'definition_holes': [], 'permitted_axioms': sorted(ALLOWED),
        'challenge': report['challenge'], 'kernel_attempts': attempts,
        'lean_default_kernel_acceptance_in_log': True,
        'source_files_structure_checked': report['source_requirements']['files_checked'],
        'venue_intake_or_acceptance_inferred': False,
        'scope': 'Six fixed selected target theorems and their authenticated Challenge; broad source audit is a separate gate.'}


if __name__ == '__main__':
    kind, archive = sys.argv[1:]
    assert kind in {'source', 'official'}
    freeze_path, inputs, ordered, comparator = static_contract()
    contents, binding = authenticate_archive(kind, Path(archive))
    result = (source_review if kind == 'source' else official_review)(contents, binding, inputs, ordered, comparator)
    result['reviewed_at_utc'] = dt.datetime.now(dt.timezone.utc).isoformat()
    result['reviewer'] = 'integration_release; independent read-only artifact review'
    result['source_freeze_path'] = freeze_path
    result['source_freeze_sha256'] = sha((ROOT / freeze_path).read_bytes())
    result['reviewer_program_sha256'] = sha(Path(__file__).read_bytes())
    write_json(f'{kind}-independent-review.json', result)
    print(json.dumps({'kind': kind, 'status': result['status'], 'archive_sha256': binding['zip_sha256'],
        'receipt': str(OUT / f'{kind}-independent-review.json')}, indent=2))
