#!/usr/bin/env python3
"""Continue release checks after the preserved, test-only oversized-packet repair."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, subprocess, time
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent/'successor-integration'
BASE='8474d24477286e241deb3ccacb4e01601ee79474'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def utc():return datetime.now(timezone.utc).isoformat()
def main():
    if not __debug__:raise SystemExit('Verification requires Python assertions enabled.')
    proof=json.loads((HERE/'direct-lean-verification.json').read_text())
    old=json.loads((HERE/'release-gates-publish.json').read_text())
    assert proof['status']=='passed'
    assert json.loads((HERE/'release-gates-generate.json').read_text())['status']=='passed'
    assert old['status']=='failed_or_interrupted'
    assert old['stages'][0]['name']=='publish-working-editions' and old['stages'][0]['exit_code']==0
    inputs=json.loads((ROOT/'build/lean-input.json').read_text())['inputs']
    assert all(sha(ROOT/p)==h for p,h in inputs.items())
    assert all(sha(ROOT/p)==h for p,h in proof['additional_support_inputs'].items())
    production={}
    for name in ['tools/editions.py','tools/referee.py','tools/astra.py']:
        before=subprocess.check_output(['git','show',proof['source_commit']+':'+name],cwd=ROOT)
        assert (ROOT/name).read_bytes()==before,name
        production[name]=sha(ROOT/name)
    target=HERE/'release-gates-final.json'
    assert not target.exists(),'Never overwrite an earlier receipt.'
    receipt={'schema':1,'phase':'continuation-after-test-only-repair','status':'running',
        'started_utc':utc(),'proof_source_commit':proof['source_commit'],
        'proof_inputs_sha256':proof['source_inputs_sha256'],
        'runner_sha256':sha(Path(__file__)),'prior_failed_receipt':'release-gates-publish.json',
        'prior_failed_receipt_sha256':sha(HERE/'release-gates-publish.json'),
        'successful_working_edition_publish_preserved':True,
        'test_file':'tests/test_referee_editions.py','test_file_sha256':sha(ROOT/'tests/test_referee_editions.py'),
        'unchanged_production_files':production,'proof_or_pdf_rebuild_repeated':False,'stages':[]}
    def save():target.write_text(json.dumps(receipt,indent=2)+'\n')
    save()
    commands=[('unit-tests',['python3','-m','unittest','discover','-s','tests','-v']),
        ('release-manifest-check',['python3','tools/papers.py','--check']),
        ('coordination-history-check',['python3','tools/coordination.py','check','--base',BASE]),
        ('final-dashboard-check',['python3','tools/coordination.py','dashboard','--check']),
        ('whitespace-check',['git','diff','--check'])]
    try:
        for name,cmd in commands:
            print('Starting final '+name,flush=True);log=HERE/('final-'+name+'.log');start=time.monotonic()
            with log.open('w') as stream:
                result=subprocess.run(cmd,cwd=ROOT,stdout=stream,stderr=subprocess.STDOUT)
            receipt['stages'].append({'name':name,'command':cmd,'exit_code':result.returncode,
                'seconds':round(time.monotonic()-start,3),'log':log.name,'sha256':sha(log)})
            save();assert result.returncode==0,f'{name} failed; see {log}'
            print('Passed final '+name,flush=True)
        assert all(sha(ROOT/p)==h for p,h in inputs.items())
        assert all(sha(ROOT/p)==h for p,h in proof['additional_support_inputs'].items())
        receipt.update(status='passed',finished_utc=utc(),proof_inputs_unchanged=True)
        save()
    except BaseException as error:
        receipt.update(status='failed_or_interrupted',finished_utc=utc(),error=repr(error));save();raise
if __name__=='__main__':main()
