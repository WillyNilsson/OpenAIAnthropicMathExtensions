#!/usr/bin/env python3
"""Copy completed original verification/release evidence without rewriting receipts."""
from pathlib import Path
from datetime import datetime, timezone
import gzip, hashlib, io, json, shutil, tarfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent / 'successor-integration'
TARGET = ROOT / 'research/supervision/2026-12-14-successor-coverage-release'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    if not __debug__:
        raise SystemExit('Archive validation requires Python assertions enabled.')
    proof = json.loads((HERE/'direct-lean-verification.json').read_text())
    assert proof['status'] == 'passed'
    for phase in ['generate', 'final']:
        assert json.loads((HERE/f'release-gates-{phase}.json').read_text())['status']=='passed'
    assert json.loads((HERE/'pdf-review.json').read_text())['status']=='passed'
    inputs = json.loads((ROOT/'build/lean-input.json').read_text())['inputs']
    assert all(sha((ROOT/p).read_bytes())==h for p,h in inputs.items())
    assert all(sha((ROOT/p).read_bytes())==h for p,h in proof['additional_support_inputs'].items())
    assert not TARGET.exists(), 'Preserve an existing archive; create a separate observation instead.'
    TARGET.mkdir(parents=True)
    selected = ['README.md','verify_combined_root.py','run_release_gates.py','finish_release_gates.py','archive_release.py',
        'direct-lean-verification.json','compiled-project-objects.json',
        'source-freeze-preservation.json','canonical-source-preservation.json',
        'verifier-boundary-review.md','verifier-boundary-review.json',
        'replay-resource-observation.json',
        'release-gates-generate.json','release-gates-publish.json','release-gates-final.json','pdf-review.json',
        'oversize-correction.json','oversize-test-correction.patch','oversize-test-review.md','oversize-test-review.json',
        'pdf-byte-comparison.json']
    for name in selected:
        assert (HERE/name).is_file(),name
        shutil.copyfile(HERE/name,TARGET/name)
    shutil.copyfile(ROOT/'build/lean-input.json',TARGET/'lean-input.json')
    shutil.copytree(HERE/'initial-release-attempt',TARGET/'initial-release-attempt')
    log_records=[]
    def archive(name, raw, source):
        destination=TARGET/name
        destination.parent.mkdir(parents=True,exist_ok=True)
        data=gzip.compress(raw,mtime=0)
        destination.write_bytes(data)
        log_records.append({'path':name,'source':source,'sha256':sha(data),
            'uncompressed_sha256':sha(raw),'uncompressed_bytes':len(raw),'bytes':len(data)})
    for path in ['build/compile.log','build/default-check.log','build/audit.log',
                 'build/repetition-audit.log','build/kernel.log','build/evidence.json']:
        archive('logs/'+Path(path).name+'.gz',(ROOT/path).read_bytes(),path)
    for phase in ['generate','publish','final']:
        receipt=json.loads((HERE/f'release-gates-{phase}.json').read_text())
        for stage in receipt['stages']:
            path=HERE/stage['log'];raw=path.read_bytes()
            assert sha(raw)==stage['sha256'],path
            archive('logs/release/'+path.name+'.gz',raw,'review/'+path.name)
    stream=io.BytesIO()
    module_logs=[]
    with tarfile.open(fileobj=stream,mode='w',format=tarfile.PAX_FORMAT) as tar:
        for module in proof['modules']:
            raw=(ROOT/module['log']).read_bytes()
            assert sha(raw)==module['log_sha256'],module['module']
            member=module['module']+'.log'
            info=tarfile.TarInfo(member);info.size=len(raw);info.mtime=0
            info.uid=info.gid=0;info.uname=info.gname=''
            tar.addfile(info,io.BytesIO(raw))
            module_logs.append({'member':member,'sha256':sha(raw),'source':module['log']})
    archive('logs/project-compile-logs.tar.gz',stream.getvalue(),'One exact log per compilation target; all member hashes are checked.')
    records={'schema':1,'source_commit':proof['source_commit'],
        'original_receipts_unchanged':True,'archives':log_records,
        'compile_log_members':module_logs,
        'qualification':'Gzip/tar packaging of actual completed logs only. This step performs no additional Lean compilation or kernel replay.'}
    (TARGET/'log-archive.json').write_text(json.dumps(records,indent=2)+'\n')
    files={p.relative_to(TARGET).as_posix():{'sha256':sha(p.read_bytes()),'bytes':p.stat().st_size}
           for p in sorted(TARGET.rglob('*')) if p.is_file()}
    manifest={'schema':1,'created_utc':datetime.now(timezone.utc).isoformat(),
        'local_proof_source_commit':proof['source_commit'],
        'local_proof_source_tree':proof['source_tree'],
        'proof_input_count':proof['input_count'],
        'proof_inputs_sha256':proof['source_inputs_sha256'],
        'files':files,
        'public_source_binding':'A later public commit/tree must be bound to these exact unchanged proof inputs. No public identity is invented by this local archive.'}
    (TARGET/'MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
    assert all(sha((TARGET/p).read_bytes())==v['sha256'] for p,v in files.items())
    print(f'Archived {len(files)} exact evidence/support files under {TARGET}')


if __name__=='__main__':
    main()
