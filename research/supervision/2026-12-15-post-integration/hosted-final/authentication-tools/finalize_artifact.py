"""Join an authenticated immutable ZIP with its actual final workflow records."""
import hashlib
import json
from pathlib import Path
import sys

folder = Path('/tmp/pr42-final-hosted-evidence')
suite, artifact_id = sys.argv[1:]
read = lambda path: json.loads(path.read_text())
manifest = read(folder/f'artifact-{artifact_id}.manifest.json')
authentication = read(folder/f'artifact-{artifact_id}.authenticated.json')
run = read(folder/f'{suite}-run.json')
jobs = read(folder/f'{suite}-jobs.json')
job_log = read(folder/f'{suite}-job-log.json')
head = 'cf1a277b67c791970108a5e9e37e7e857b26b2bb'
tree = '79da23741028364b7a14cd8f350b9da2b6872422'
assert run['head_sha'] == manifest['artifact']['workflow_run']['head_sha'] == head
assert run['id'] == manifest['artifact']['workflow_run']['id']
assert run['head_commit']['tree_id'] == authentication['checked_tree'] == tree
assert run['status'] == 'completed' and run['conclusion'] == 'success'
assert all(j['status'] == 'completed' and j['conclusion'] == 'success' for j in jobs['jobs'])
assert all(s['conclusion'] == 'success' for j in jobs['jobs'] for s in j['steps'])
assert job_log['checkout_commit_present']
record = {**manifest, 'workflow_run': {
    key: run[key] for key in ['id', 'name', 'path', 'event', 'run_attempt',
                             'head_sha', 'head_commit', 'created_at', 'run_started_at',
                             'updated_at', 'status', 'conclusion', 'html_url']},
    'workflow_jobs': jobs['jobs'], 'authentication': authentication,
    'job_log': job_log, 'archive_path': f'artifact-{artifact_id}.zip'}
destination = folder/f'{suite}-authentication.json'
destination.write_text(json.dumps(record, indent=2)+'\n')
print(json.dumps({'suite': suite, 'record': str(destination),
                  'record_sha256': hashlib.sha256(destination.read_bytes()).hexdigest(),
                  'artifact_id': int(artifact_id), 'zip_sha256': manifest['zip_sha256'],
                  'actual_run': run['id'], 'actual_run_conclusion': run['conclusion'],
                  'checked_commit': authentication['checked_commit'],
                  'checked_tree': authentication['checked_tree']}, indent=2))
