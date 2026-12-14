#!/usr/bin/env python3
"""Read immutable Git blobs and a downloaded hosted ZIP. Does not compile or run proofs."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import re
import subprocess
import zipfile

ROOT = Path('/workspace/scratch/72283e91a400/current-round/combined-integration')
OUT = Path(__file__).resolve().parent
HEAD = 'e0c9fee2894bab389770d179f208c4fb07064a35'
SCIENCE = 'e215e5e7b592105079254634c57e9bf46d420b02'
BASE = 'research/four-lab-labelsize/'

def sha(b): return hashlib.sha256(b).hexdigest()
def get(path, ref=HEAD):
    return subprocess.check_output(['git', 'show', ref + ':' + path], cwd=ROOT)
def read(path): return json.loads(get(BASE + 'verification/' + path))
def batch(specs):
    raw = subprocess.check_output(['git', 'cat-file', '--batch'], cwd=ROOT,
                                  input=('\n'.join(specs)+'\n').encode())
    found, pos = {}, 0
    for spec in specs:
        end = raw.index(b'\n', pos)
        header = raw[pos:end].decode().split()
        assert len(header) == 3 and header[1] == 'blob', (spec, header)
        size = int(header[2]); start = end + 1
        found[spec] = (header[0], raw[start:start+size])
        pos = start+size+1
    assert pos == len(raw)
    return found

binding = read('source-binding.json')
entries = binding['inputs'] + binding['additional_audit_workflow_lake_inputs']
assert len(entries) == 79 and len({x['path'] for x in entries}) == 79
with zipfile.ZipFile(OUT/'pr26-hosted-proof.zip') as archive:
    members = {}
    for n in archive.namelist():
        prefix, name = n.split('/', 1)
        assert prefix in {'four-lab-labelsize-verified','four-lab-labelsize-raw-audit'}
        target = ('raw-body/' if prefix == 'four-lab-labelsize-raw-audit' else '') + name
        assert target not in members
        members[target] = archive.read(n)
assert len(members) == 79
specs = [ref+':'+x['path'] for x in entries for ref in [HEAD, SCIENCE]]
specs += [HEAD+':'+BASE+'verification/hosted/'+name for name in members]
objects = batch(specs)
input_rows = []
for entry in entries:
    row = {'path':entry['path'], 'expected_sha256':entry['sha256'], 'expected_git_blob':entry['git_blob']}
    for ref, label in [(HEAD,'head'),(SCIENCE,'science')]:
        blob, body = objects[ref+':'+entry['path']]
        row[label+'_matches'] = blob == entry['git_blob'] and sha(body) == entry['sha256']
    assert row['head_matches'] and row['science_matches'], row
    input_rows.append(row)
artifact_rows = []
for name, data in members.items():
    _, archived = objects[HEAD+':'+BASE+'verification/hosted/'+name]
    assert data == archived, name
    artifact_rows.append({'path':name,'sha256':sha(data),'identical_to_committed_hosted_copy':True})
local = read('verification.json')
hosted = json.loads(members['verification.json'])
raw_local = read('raw-body/verification.json')
raw_hosted = json.loads(members['raw-body/verification.json'])
checked = read('hosted-check.json')
assert local['result'] == hosted['result'] == raw_local['result'] == raw_hosted['result'] == 'passed'
assert all(x['exit_code'] == 0 for v in [local,hosted] for x in v['stages'])
assert local['dependencies'] == hosted['dependencies']
local_inputs = {x['path']:x['sha256'] for x in local['inputs']}
hosted_inputs = {x['path']:x['sha256'] for x in hosted['inputs']}
assert local_inputs == hosted_inputs == {x['path']:x['sha256'] for x in binding['inputs']}
assert get(BASE+'verification/theorems.json') == members['theorems.json']
theorems = json.loads(members['theorems.json'])
assert len(theorems)==997
assert all(set(x['axioms']) <= {'propext','Classical.choice','Quot.sound'} for x in theorems)
assert raw_local['summary'] == raw_hosted['summary']
assert set(raw_hosted['summary']['reachable_axioms']) == {'propext','Classical.choice','Quot.sound'}
assert raw_hosted['summary']['unsafe_declarations_included'] == 0
assert raw_hosted['summary']['partial_declarations_included'] == 0
assert sha((OUT/'pr26-hosted-proof.zip').read_bytes()) == checked['artifact_zip_sha256']
assert sha(members['verification.json']) == checked['main_receipt_sha256']
assert sha(members['raw-body/verification.json']) == checked['raw_receipt_sha256']
for prefix, receipt in [('',hosted), ('raw-body/',raw_hosted)]:
    if prefix:
        assert sha(members[prefix+'RawAxiomAudit.log']) == receipt['log_sha256']
    else:
        for stage in receipt['stages']:
            assert sha(members[stage['log']]) == stage['log_sha256']
selected = [x for x in theorems if x['name'].endswith((
    '.exists_fourLab_polynomial_separation','.exists_fin_real_labels','.exists_real_labels',
    '.real_fourLab_certificate','.real_low_ppt_bound','.real_helperC_bound_dimension'))]
(OUT/'selected-compiled-statements.json').write_text(json.dumps(selected,indent=2)+'\n')
packet = []
for entry in entries:
    path = entry['path']
    if path.startswith(BASE+'Extensions/') and path.endswith('.lean'):
        _, body = objects[HEAD+':'+path]
        text = body.decode()
        packet.append({'path':path,'physical_lines':len(text.splitlines()),
                       'has_module_header':bool(re.search(r'^module\s*$',text,re.M))})
root_names = subprocess.check_output(['git','ls-tree','--name-only',HEAD],cwd=ROOT,text=True).splitlines()
result = {
    'schema':1,'reviewed_utc':datetime.now(timezone.utc).isoformat(),
    'method':'Immutable Git blob and downloaded artifact comparison only; no build or proof execution.',
    'head':HEAD,'science':SCIENCE,'science_tree':checked['proof_source_tree'],
    'checked_hosted_merge':checked['checked_merge_commit'],'checked_hosted_tree':checked['checked_merge_tree'],
    'input_bindings':len(entries),'all_inputs_match_both_commits':True,'inputs':input_rows,
    'artifact_id':checked['artifact_id'],'artifact_run':checked['run_id'],'artifact_job':checked['job_id'],
    'downloaded_zip_sha256':checked['artifact_zip_sha256'],'artifact_files':artifact_rows,
    'all_79_hosted_artifact_files_match_committed_copies':True,
    'local_and_hosted_75_main_inputs_equal':True,'nine_dependency_records_equal':True,
    'theorem_records':len(theorems),'theorem_file_bytes_identical':True,
    'hosted_strict_stages':len([s for s in hosted['stages'] if s['name']!='fresh-kernel']),
    'hosted_fresh_replay':next(s for s in hosted['stages'] if s['name']=='fresh-kernel'),
    'hosted_raw_audit_seconds':raw_hosted['seconds'],'raw_summary':raw_hosted['summary'],
    'all_hosted_stage_log_hashes_match':True,
    'packet_module_header_scan':packet,'full_repository_source_preflight_performed':False,
    'root_license_filenames':[x for x in root_names if re.match(r'(?i)^(?:licen[cs]e|copying)(?:\..*)?$',x)],
    'trust_boundary':'Hosted and local runs use the same Lean kernel. Pinned external compiled dependencies are reused, not all authenticated by rebuilding their sources. This refresh validates source/evidence binding and selected semantics; it is not a new replay or human expert review.'}
(OUT/'source-and-artifact-review.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ['input_bindings','all_inputs_match_both_commits','all_79_hosted_artifact_files_match_committed_copies','theorem_records','hosted_strict_stages','root_license_filenames']},indent=2))
print('Packet Lean files without module:',sum(not x['has_module_header'] for x in packet),'of',len(packet))
