#!/usr/bin/env python3
"""Resume only the interrupted fresh replay; never compile or modify proof inputs."""
from __future__ import annotations

from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('original_runner', HERE / 'verify_combined_root.py')
original = importlib.util.module_from_spec(spec)
spec.loader.exec_module(original)
ROOT, BUILD, LIB = original.ROOT, original.BUILD, original.LIB
RECEIPT = HERE / 'resumed-fresh-replay.json'
OLD_RECEIPT = HERE / 'direct-lean-verification.interrupted.json'
OLD_LOG = HERE / 'kernel.interrupted.log'


def save(path, data):
    path.write_text(json.dumps(data, indent=2) + '\n')


def hashes(directory):
    return {p.relative_to(directory).as_posix(): original.digest(p.read_bytes())
            for p in sorted(directory.rglob('*')) if p.is_file()}


def main():
    assert not RECEIPT.exists(), 'Resume receipt already exists; do not start another replay.'
    assert not OLD_RECEIPT.exists(), 'Original receipt already archived; inspect before retrying.'
    shutil.copyfile(original.RECEIPT, OLD_RECEIPT)
    shutil.copyfile(BUILD / 'kernel.log', OLD_LOG)
    combined = json.loads(OLD_RECEIPT.read_text())
    assert combined['status'] == 'running'
    assert len(combined['modules']) == 130
    assert all(m['exit_code'] == 0 for m in combined['modules'])
    assert {s['name'] for s in combined['stages']} == {
        'prepare-source-inputs', 'ordinary-kernel-replay', 'compiled-type-axiom-audit'}
    assert all(s['exit_code'] == 0 for s in combined['stages'])
    inputs = json.loads((BUILD / 'lean-input.json').read_text())['inputs']
    assert len(inputs) == 134
    assert original.digest(json.dumps(inputs, sort_keys=True).encode()) == combined['source_inputs_sha256']
    assert all(original.digest((ROOT / p).read_bytes()) == h for p, h in inputs.items())
    for s in combined['stages']:
        assert original.digest((ROOT / s['log']).read_bytes()) == s['sha256']
    for m in combined['modules']:
        assert original.digest((ROOT / m['source']).read_bytes()) == m['source_sha256']
        assert original.digest((ROOT / m['log']).read_bytes()) == m['log_sha256']
    manifest = json.loads((ROOT / 'lake-manifest.json').read_text())
    packages = [original.PACKAGES / p['name'] for p in manifest['packages']]
    for pin, p in zip(manifest['packages'], packages):
        assert original.capture(['git', 'rev-parse', 'HEAD'], p) == pin['rev']
        assert not original.capture(['git', 'status', '--porcelain', '--untracked-files=no'], p)
    external = [p / '.lake/build' for p in packages]
    before_cache = original.metadata_stamp(external)
    assert {'files': before_cache[0], 'sha256': before_cache[1]} == combined['external_object_metadata_before']
    objects = hashes(LIB)
    assert len(objects) == 130 and all(p.endswith('.olean') for p in objects)
    assert all(LIB.joinpath(*m['module'].split('.')).with_suffix('.olean').is_file()
               for m in combined['modules'])
    rows = [json.loads(x[6:]) for x in (BUILD / 'audit.log').read_text().splitlines()
            if x.startswith('AUDIT ')]
    assert len(rows) == 1684 and len({r['module'] for r in rows}) == 129
    assert all(set(r['axioms']) <= original.ALLOWED for r in rows)
    assert len({r['name'] for r in rows}) == len(rows)
    env = dict(os.environ)
    env['PATH'] = str(original.RUNTIME / 'bin') + os.pathsep + env.get('PATH', '')
    env['LEAN_PATH'] = os.pathsep.join([str(LIB), *[
        str(p / '.lake/build/lib/lean') for p in packages if (p / '.lake/build/lib/lean').is_dir()]])
    env['LEAN_NUM_THREADS'] = '1'
    cmd = [str(original.RUNTIME / 'bin/leanchecker'), '--fresh', '-v', 'Extensions']
    receipt = {
        'schema': 1, 'status': 'running', 'started_utc': original.utc(),
        'supervisor_pid': os.getpid(), 'source_commit': combined['source_commit'],
        'source_tree': combined['source_tree'], 'input_count': len(inputs),
        'source_inputs_sha256': combined['source_inputs_sha256'],
        'original_receipt_sha256': original.digest(OLD_RECEIPT.read_bytes()),
        'original_log_sha256': original.digest(OLD_LOG.read_bytes()),
        'interruption_observation': 'Original tool session was unknown and root observed no surviving runner or checker process. The original receipt had no fresh-replay result and kernel.log was empty.',
        'original_fresh_replay_outcome': 'interrupted; neither success nor mathematical failure established',
        'recompiled_targets': 0, 'existing_olean_count': len(objects),
        'existing_olean_sha256': objects, 'runner_sha256': original.digest(Path(__file__).read_bytes()),
        'command': cmd, 'lean_path': env['LEAN_PATH'], 'lean_num_threads': 1,
        'timeout_seconds': 2700,
        'external_object_metadata_before': {'files': before_cache[0], 'sha256': before_cache[1]},
        'external_objects_reused_not_source_authenticated': True,
        'independent_kernel_implementation': False,
    }
    save(RECEIPT, receipt)
    combined.update(status='resumed_fresh_replay_running', public_theorem_records=len(rows),
                    proof_modules=len({r['module'] for r in rows}),
                    interrupted_receipt=OLD_RECEIPT.name, resumed_fresh_replay=RECEIPT.name)
    save(original.RECEIPT, combined)
    print('Starting resumed fresh replay of unchanged compiled source.', flush=True)
    start = time.monotonic()
    try:
        with (BUILD / 'kernel.log').open('w') as stream:
            run = subprocess.Popen(cmd, cwd=ROOT, env=env, stdout=stream, stderr=subprocess.STDOUT)
            receipt['checker_pid'] = run.pid
            save(RECEIPT, receipt)
            try:
                code = run.wait(timeout=receipt['timeout_seconds'])
            except subprocess.TimeoutExpired:
                run.kill()
                run.wait()
                raise
        receipt['exit_code'] = code
        receipt['seconds'] = round(time.monotonic() - start, 3)
        assert code == 0, f'Fresh replay failed with exit code {code}'
        with (BUILD / 'kernel.log').open('a') as stream:
            stream.write('Fresh replay passed\n')
        receipt['log_sha256'] = original.digest((BUILD / 'kernel.log').read_bytes())
        assert all(original.digest((ROOT / p).read_bytes()) == h for p, h in inputs.items())
        assert hashes(LIB) == objects, 'Project objects changed during replay'
        receipt['source_and_project_objects_unchanged'] = True
        after_cache = original.metadata_stamp(external)
        receipt['external_object_metadata_after'] = {'files': after_cache[0], 'sha256': after_cache[1]}
        receipt['external_cache_metadata_unchanged'] = before_cache == after_cache
        assert before_cache == after_cache, 'External cache metadata changed'
        receipt.update(status='passed', finished_utc=original.utc())
        save(RECEIPT, receipt)
        combined['stages'].append({
            'name': 'fresh-kernel-replay', 'command': cmd, 'exit_code': code,
            'seconds': receipt['seconds'], 'log': 'build/kernel.log',
            'sha256': receipt['log_sha256'], 'resumed_after_interruption': True,
            'resume_receipt': RECEIPT.name})
        combined.update(status='passed', finished_utc=receipt['finished_utc'],
                        external_object_metadata_after=receipt['external_object_metadata_after'],
                        external_cache_metadata_unchanged=True,
                        source_and_project_objects_unchanged=True)
        save(original.RECEIPT, combined)
        print('Resumed fresh replay passed; no source or object changes.', flush=True)
    except BaseException as error:
        receipt.update(status='failed_or_interrupted', error=repr(error),
                       seconds=round(time.monotonic() - start, 3), finished_utc=original.utc())
        save(RECEIPT, receipt)
        combined.update(status='fresh_replay_failed_or_interrupted', error=repr(error),
                        finished_utc=receipt['finished_utc'])
        save(original.RECEIPT, combined)
        raise


if __name__ == '__main__':
    main()
