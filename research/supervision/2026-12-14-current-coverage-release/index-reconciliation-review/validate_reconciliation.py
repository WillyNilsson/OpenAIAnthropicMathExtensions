"""Validate the narrow metadata patch without changing the integration checkout."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path('/workspace/scratch/72283e91a400/current-round/index-reconciliation')
EVIDENCE_ROOT = Path('/workspace/scratch/72283e91a400/supervisor-main')
OUT = Path(__file__).resolve().parent
BASE = '32401309e2dfdc62d25174eb36eebfeca770ce52'
PACKET = 'research/supervision/2026-12-14-current-coverage-release'
EXPECTED = {
    'research/repositories.json',
    'docs/PUBLICATION_REGISTER.md',
    'research/publication-intake.json',
    'research/tasks/2026-12-14-quantum-memory.json',
    'research/briefs/2026-12-14-quantum-memory.json',
    PACKET + '/quantum-memory-coordination-handoff.md',
}


def run(*args, **kwargs):
    return subprocess.run(args, cwd=ROOT, check=True, capture_output=True, **kwargs)


def original(path):
    return run('git', 'show', BASE + ':' + path).stdout


def old_json(path):
    return json.loads(original(path))


def now_json(path):
    return json.loads((ROOT / path).read_text())


def sha(data):
    return hashlib.sha256(data).hexdigest()


assert run('git', 'rev-parse', 'HEAD').stdout.decode().strip() == BASE
names = set(run('git', 'diff', '--name-only').stdout.decode().splitlines())
assert names == EXPECTED, names ^ EXPECTED
untracked = run('git', 'ls-files', '--others', '--exclude-standard').stdout.decode().splitlines()
assert not untracked, untracked
for name in names:
    if name.endswith('.json'):
        now_json(name)

old = old_json('research/repositories.json')
new = now_json('research/repositories.json')
old_by = {x['repository']: x for x in old['repositories']}
new_by = {x['repository']: x for x in new['repositories']}
assert list(old_by) == list(new_by) and len(new_by) == 22
changed_repos = {k for k in old_by if old_by[k] != new_by[k]}
assert changed_repos == {
    'WillyNilsson/conditional-information-fluctuations',
    'WillyNilsson/isometric-unit-lattices-lean',
    'WillyNilsson/OpenAIAnthropicMathExtensions',
}
for key in changed_repos:
    a, b = old_by[key], new_by[key]
    for field, value in a.items():
        if field not in {'publication_readiness', 'recorded_editions'}:
            assert b[field] == value, (key, field)
    assert b['recorded_editions'][:len(a['recorded_editions'])] == a['recorded_editions']
assert new['observed_at'] == old['observed_at']

old = old_json('research/publication-intake.json')
new = now_json('research/publication-intake.json')
a = {x['id']: x for x in old['candidates']}
b = {x['id']: x for x in new['candidates']}
assert list(b)[:len(a)] == list(a)
for key in ['information-resource-frontier-20261214', 'seven-site-reliable-capacity']:
    assert a[key] == b[key]
for field in ['external_followups', 'operational_followups']:
    assert old[field] == new[field]
for key in a:
    assert a[key]['owner'] == b[key]['owner']
quantum = 'quantum-three-paper-edition-20261214'
assert b[quantum]['observations'][:len(a[quantum]['observations'])] == a[quantum]['observations']
for field in ['source_commit', 'integrated_commit', 'source_url', 'manuscript_or_handoff']:
    assert a[quantum][field] == b[quantum][field]
memory = 'identical-copy-quantum-memory'
for field in ['earlier_observations', 'scientific_significance', 'verification_scope', 'limitations', 'source_commit', 'source_branch', 'readiness']:
    assert a[memory][field] == b[memory][field]
four = 'four-laboratory-observation-thresholds'
for field, value in b[four]['earlier_observations'][0].items():
    assert a[four][field] == value

task_path = 'research/tasks/2026-12-14-quantum-memory.json'
task_old, task_new = old_json(task_path), now_json(task_path)
for field, value in task_old.items():
    if field not in {'paths', 'updated_utc'}:
        assert task_new[field] == value
removed = set(task_old['paths']) - set(task_new['paths'])
assert removed == {'research/publication-intake.json', 'research/repositories.json', 'docs/PUBLICATION_REGISTER.md'}
assert task_new['paths'] == ['research/quantum-memory', '.github/workflows/quantum-memory.yml']
assert task_new['status'] == 'ready'
brief_path = 'research/briefs/2026-12-14-quantum-memory.json'
brief_old, brief_new = old_json(brief_path), now_json(brief_path)
for field, value in brief_old.items():
    if field != 'updated_utc':
        assert brief_new[field] == value
assert brief_new['updated_utc'] == task_new['updated_utc'] == '2026-12-14T19:43:59Z'

ledger_path = 'research/publications.json'
assert (ROOT / ledger_path).read_bytes() == original(ledger_path)
register_old = original('docs/PUBLICATION_REGISTER.md').decode()
register_new = (ROOT / 'docs/PUBLICATION_REGISTER.md').read_text()
historical_rows = [line for line in register_old.splitlines() if line.startswith(('| [certxiv:', '| [github:OAME-'))]
assert len(historical_rows) == 24
assert all(line in register_new.splitlines() for line in historical_rows)
new_row_index = next(i for i, line in enumerate(register_new.splitlines()) if line.startswith('| [certxiv:2612.00093@v1]'))
assert register_new.splitlines()[new_row_index - 1].startswith('| ')

# All new local evidence links must exist either in this narrow checkout or in
# the parent-prepared public receipt packet that accompanies integration.
links = set()
for name in EXPECTED:
    content = (ROOT / name).read_text()
    links.update(re.findall(r'research/supervision/2026-12-14-current-coverage-release/[A-Za-z0-9_./-]+\.(?:json|md)', content))
evidence = []
for link in sorted(links):
    local, parent = ROOT / link, EVIDENCE_ROOT / link
    if local.is_file():
        source, location = local, 'patch-checkout'
    else:
        assert parent.is_file(), link
        source, location = parent, 'parent-prepared-public-packet'
    evidence.append({'path': link, 'availability': location, 'sha256': sha(source.read_bytes())})

# Added external links must stay on the already established public repositories
# and public article endpoint. No account URL, credential or revision token is
# needed for this metadata work.
patch = run('git', 'diff', '--binary', '--full-index').stdout
added = '\n'.join(line[1:] for line in patch.decode().splitlines() if line.startswith('+') and not line.startswith('+++'))
public_repos = set(old_by)
for repo in re.findall(r'https://github\.com/([^/\s]+/[^/\s)"`,]+)', added):
    assert repo in public_repos, repo
assert not re.search(r'github_pat_|ghp_[A-Za-z0-9]|Bearer\s+[A-Za-z0-9]|revision[_-]?token|research-supervision|[?&](?:token|code|access_token)=', added, re.I)

patch_path = OUT / 'index-reconciliation.patch'
patch_path.write_bytes(patch)
run('git', 'diff', '--check')
coordination = run('python3', 'tools/coordination.py', 'check', '--base', BASE, '--branch', 'supervisor/2026-12-14-coverage-integration')
(OUT / 'coordination-check.txt').write_bytes(coordination.stdout + coordination.stderr)

temporary_index = OUT / 'validation-index'
env = dict(os.environ, GIT_INDEX_FILE=str(temporary_index))
try:
    run('git', 'read-tree', BASE, env=env)
    run('git', 'apply', '--check', '--cached', str(patch_path), env=env)
finally:
    temporary_index.unlink(missing_ok=True)
    Path(str(temporary_index) + '.lock').unlink(missing_ok=True)

receipt = {
    'schema': 1,
    'result': 'passed',
    'recorded_utc': '2026-12-14T19:43:59Z',
    'base_commit': BASE,
    'patch_sha256': sha(patch),
    'changed_paths': sorted(EXPECTED),
    'checks': {
        'json_parse': 'passed',
        'git_diff_check': 'passed',
        'coordination_with_exact_base_and_destination_branch': 'passed',
        'patch_applies_to_exact_base_using_temporary_index': 'passed',
        'allowed_six_path_scope': 'passed',
        'unchanged_other_repository_entries': 19,
        'preserved_original_inventory_pins_and_scientific_summaries': True,
        'preserved_original_repository_edition_records': True,
        'preserved_24_historical_register_rows': True,
        'unchanged_unrelated_candidates_and_followups': True,
        'preserved_existing_quantum_and_memory_observations': True,
        'retained_memory_ready_status_owner_scientific_paths_summary_and_source': True,
        'new_public_link_and_secret_pattern_review': 'passed',
    },
    'publication_ledger': {'changed': False, 'sha256': sha((ROOT / ledger_path).read_bytes()), 'note': 'Parent-added publication records are outside this patch and must remain in the final integration.'},
    'latest_memory_task_inspected': {'source_commit': '69900e79af447ae0e998c3df976bd1efb4a3afad', 'git_blob': 'ce2b3dc550867464e5f166283b6bee69c38e8547', 'status': 'ready', 'updated_utc': '2026-12-14T19:14:48Z', 'snapshot_sha256': sha((OUT / 'latest-memory-task.json').read_bytes())},
    'referenced_public_evidence': evidence,
    'file_sha256': {name: sha((ROOT / name).read_bytes()) for name in sorted(EXPECTED)},
    'remaining_integration_work': ['Apply alongside the parent-prepared dated public receipt packet and parent-owned appended publication ledger.', 'Regenerate and check dashboards in the final combined integration.', 'Record completion of the final combined kernel, axiom, evidence and release gates separately; this patch keeps them pending.'],
    'limitations': ['No Lean proof rerun was needed or performed for these metadata changes.', 'No scientific source, checker, remote branch, submission or permission was changed.', 'Latest continuations are qualified against the saved 19:23 UTC observation; they are not included in the reviewed predecessor proof closure.'],
}
(OUT / 'validation-receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps({'result': 'passed', 'changed_paths': len(EXPECTED), 'patch_sha256': receipt['patch_sha256'], 'parent_packet_dependencies': sum(x['availability'] == 'parent-prepared-public-packet' for x in evidence)}, indent=2))
