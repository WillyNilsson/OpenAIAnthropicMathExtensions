#!/usr/bin/env python3
"""Compile the integrated Lean root using immutable dependency objects.

This deliberately does not run Lake in another workstream's cache. Every
project object and every log is written in the isolated integration checkout.
The external object cache is reused, not authenticated against a source build.
"""
from __future__ import annotations

from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

ROOT = Path('/workspace/scratch/72283e91a400/current-round/combined-integration')
REVIEW = Path(__file__).resolve().parent
RUNTIME = Path('/workspace/scratch/f8e3ea10ccef/work/lean-4.33.1-linux')
PACKAGES = Path('/workspace/scratch/f8e3ea10ccef/work/lean_release/.lake/packages')
BUILD = ROOT / 'build'
LIB = BUILD / 'combined-direct/lib/lean'
LOGS = BUILD / 'combined-direct/logs'
RECEIPT = REVIEW / 'direct-lean-verification.json'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def utc() -> str:
    return datetime.now(timezone.utc).isoformat()


def capture(cmd: list[str], cwd: Path = ROOT) -> str:
    return subprocess.check_output(cmd, cwd=cwd, text=True).strip()


def metadata_stamp(paths: list[Path]) -> tuple[int, str]:
    h = hashlib.sha256()
    count = 0
    for base in paths:
        if not base.exists():
            continue
        for directory, dirs, files in os.walk(base):
            dirs.sort()
            for name in sorted(files):
                p = Path(directory) / name
                stat = p.stat()
                h.update(f'{p}:{stat.st_size}:{stat.st_mtime_ns}\n'.encode())
                count += 1
    return count, h.hexdigest()


def main() -> None:
    assert not LIB.exists(), 'A new empty project object directory is required.'
    LIB.mkdir(parents=True)
    LOGS.mkdir(parents=True)
    manifest = json.loads((ROOT / 'lake-manifest.json').read_text())
    package_paths = [PACKAGES / p['name'] for p in manifest['packages']]
    env = dict(os.environ)
    env['PATH'] = str(RUNTIME / 'bin') + os.pathsep + env.get('PATH', '')
    env['LEAN_PATH'] = os.pathsep.join([str(LIB), *[
        str(p / '.lake/build/lib/lean') for p in package_paths
        if (p / '.lake/build/lib/lean').is_dir()]])
    env['LEAN_NUM_THREADS'] = '2'
    receipt = {
        'schema': 1, 'started_utc': utc(), 'status': 'running',
        'source_commit': capture(['git', 'rev-parse', 'HEAD']),
        'source_tree': capture(['git', 'rev-parse', 'HEAD^{tree}']),
        'runner_sha256': digest(Path(__file__).read_bytes()),
        'method': 'Direct strict Lean compilation in dependency order; all local proof modules and umbrella freshly compiled. No Lake operation writes to the dependency cache.',
        'toolchain': capture([str(RUNTIME / 'bin/lean'), '--version']),
        'external_dependency_objects_reused': True,
        'external_dependency_sources_recompiled': False,
        'independent_kernel_implementation': False,
        'dependency_source_pins': [], 'stages': [], 'modules': [],
    }

    def save() -> None:
        RECEIPT.write_text(json.dumps(receipt, indent=2) + '\n')

    def stage(name: str, cmd: list[str], log: Path, threads: int = 1) -> None:
        print('Starting ' + name, flush=True)
        started = time.monotonic()
        with log.open('w') as stream:
            run = subprocess.run(cmd, cwd=ROOT,
                env=dict(env, LEAN_NUM_THREADS=str(threads)),
                stdout=stream, stderr=subprocess.STDOUT)
        receipt['stages'].append({'name': name, 'command': cmd,
            'exit_code': run.returncode, 'seconds': round(time.monotonic()-started, 3),
            'log': log.relative_to(ROOT).as_posix(),
            'sha256': digest(log.read_bytes())})
        save()
        assert run.returncode == 0, f'{name} failed; see {log}'
        print('Passed ' + name, flush=True)

    try:
        assert 'version 4.33.1,' in receipt['toolchain']
        assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in receipt['toolchain']
        for spec, p in zip(manifest['packages'], package_paths):
            head = capture(['git', 'rev-parse', 'HEAD'], p)
            clean = not capture(['git', 'status', '--porcelain', '--untracked-files=no'], p)
            assert head == spec['rev'] and clean, spec['name']
            receipt['dependency_source_pins'].append({'name': spec['name'],
                'revision': head, 'tracked_sources_clean': clean})
        external_builds = [p / '.lake/build' for p in package_paths]
        before_cache = metadata_stamp(external_builds)
        receipt['external_object_metadata_before'] = {'files': before_cache[0], 'sha256': before_cache[1]}
        stage('prepare-source-inputs', ['python3', 'tools/evidence.py', '--prepare'], BUILD/'prepare.log')
        inputs = json.loads((BUILD/'lean-input.json').read_text())['inputs']
        receipt['input_count'] = len(inputs)
        receipt['source_inputs_sha256'] = digest(json.dumps(inputs, sort_keys=True).encode())
        files = [*sorted((ROOT/'Extensions').glob('*.lean')), ROOT/'Extensions.lean']
        sources = {'.'.join(p.relative_to(ROOT).with_suffix('').parts): p for p in files}
        dependencies = {m: set(re.findall(r'^(?:public )?import (Extensions(?:\.[\w]+)*)$',
            p.read_text(), re.M)) for m,p in sources.items()}
        assert all(deps <= sources.keys() for deps in dependencies.values())
        completed = set()
        pending = set(sources)
        started = time.monotonic()

        def compile_one(module: str) -> dict:
            assert shutil.disk_usage(ROOT).free > 150 * 1024**2, 'Less than150MiB free disk.'
            p = sources[module]
            output = LIB / Path(*module.split('.')).with_suffix('.olean')
            output.parent.mkdir(parents=True, exist_ok=True)
            log = LOGS / (module + '.log')
            cmd = [str(RUNTIME/'bin/lean'), '-DautoImplicit=false', '-DwarningAsError=true',
                '--root=' + str(ROOT), '-o', str(output), str(p)]
            begin = time.monotonic()
            with log.open('w') as stream:
                run = subprocess.run(cmd, cwd=ROOT, env=env, stdout=stream, stderr=subprocess.STDOUT)
            return {'module': module, 'source': p.relative_to(ROOT).as_posix(),
                'source_sha256': digest(p.read_bytes()), 'exit_code': run.returncode,
                'seconds': round(time.monotonic()-begin, 3), 'command': cmd,
                'log': log.relative_to(ROOT).as_posix(), 'log_sha256': digest(log.read_bytes())}

        print(f'Starting clean compilation of {len(sources)} project modules', flush=True)
        with ThreadPoolExecutor(max_workers=2) as pool:
            running = {}
            while pending or running:
                ready = sorted(m for m in pending if dependencies[m] <= completed)
                for module in ready[:max(0, 2-len(running))]:
                    running[pool.submit(compile_one, module)] = module
                    pending.remove(module)
                assert running, 'Cyclic local import graph.'
                done, _ = wait(running, return_when=FIRST_COMPLETED)
                for future in done:
                    module = running.pop(future)
                    row = future.result()
                    receipt['modules'].append(row)
                    save()
                    assert row['exit_code'] == 0, f'Compilation failed: {module}; see {row["log"]}'
                    completed.add(module)
                    print(f'Compiled {len(completed)}/{len(sources)} {module}', flush=True)
        (BUILD/'compile.log').write_text(''.join(
            '# ' + row['module'] + '\n' + (ROOT/row['log']).read_text()
            for row in receipt['modules']))
        receipt['compile_seconds'] = round(time.monotonic()-started, 3)
        save()
        checker = str(RUNTIME/'bin/leanchecker')
        stage('ordinary-kernel-replay', [checker, 'Extensions'], BUILD/'default-check.log')
        stage('compiled-type-axiom-audit', [str(RUNTIME/'bin/lean'), '-DwarningAsError=true',
            'tools/Audit.lean'], BUILD/'audit.log')
        rows = [json.loads(x[6:]) for x in (BUILD/'audit.log').read_text().splitlines() if x.startswith('AUDIT ')]
        assert rows and all(set(x['axioms']) <= ALLOWED for x in rows)
        assert len({x['name'] for x in rows}) == len(rows)
        assert {x['module'] for x in rows} == set(sources)-{'Extensions'}
        receipt['public_theorem_records'] = len(rows)
        receipt['proof_modules'] = len({x['module'] for x in rows})
        stage('fresh-kernel-replay', [checker, '--fresh', '-v', 'Extensions'], BUILD/'kernel.log')
        with (BUILD/'kernel.log').open('a') as stream:
            stream.write('Fresh replay passed\n')
        receipt['stages'][-1]['sha256'] = digest((BUILD/'kernel.log').read_bytes())
        for p, expected in inputs.items():
            assert digest((ROOT/p).read_bytes()) == expected, 'Proof input changed: ' + p
        after_cache = metadata_stamp(external_builds)
        receipt['external_object_metadata_after'] = {'files': after_cache[0], 'sha256': after_cache[1]}
        receipt['external_cache_metadata_unchanged'] = before_cache == after_cache
        assert before_cache == after_cache, 'External cache metadata changed; investigate concurrent writes.'
        receipt['status'] = 'passed'
        receipt['finished_utc'] = utc()
        save()
        print('Combined strict compilation, audit and ordinary/fresh replay passed.', flush=True)
    except BaseException as error:
        receipt['status'] = 'failed_or_interrupted'
        receipt['error'] = str(error)
        receipt['finished_utc'] = utc()
        save()
        raise


if __name__ == '__main__':
    main()
