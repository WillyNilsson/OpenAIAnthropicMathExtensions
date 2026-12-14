#!/usr/bin/env python3
"""Record actual post-replay generation/release checks; never synthesize proof evidence."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent / 'successor-integration'
BASE = '8474d24477286e241deb3ccacb4e01601ee79474'


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def utc():
    return datetime.now(timezone.utc).isoformat()


def main():
    if not __debug__:
        raise SystemExit("Release verification requires Python assertions enabled.")
    ap = argparse.ArgumentParser()
    ap.add_argument('phase', choices=['generate', 'publish'])
    args = ap.parse_args()
    verification = json.loads((HERE / 'direct-lean-verification.json').read_text())
    assert verification['status'] == 'passed', 'Actual combined replay must pass first.'
    inputs = json.loads((ROOT / 'build/lean-input.json').read_text())['inputs']
    assert all(digest(ROOT / p) == h for p, h in inputs.items())
    commands = {
        'generate': [
            ('deterministic-diagnostics', ['python3', 'tools/diagnostics.py']),
            ('evidence-update', ['python3', 'tools/evidence.py', '--update']),
            ('dashboard-write', ['python3', 'tools/coordination.py', 'dashboard', '--write']),
            ('dashboard-check', ['python3', 'tools/coordination.py', 'dashboard', '--check']),
            ('references', ['python3', 'tools/references.py']),
            ('paper-assembly', ['python3', 'tools/papers.py']),
            ('pdf-build-and-inspect', ['bash', 'tools/pdf-ci.sh']),
        ],
        'publish': [
            ('publish-working-editions', ['python3', 'tools/papers.py', '--publish']),
            ('unit-tests', ['python3', '-m', 'unittest', 'discover', '-s', 'tests', '-v']),
            ('release-manifest-check', ['python3', 'tools/papers.py', '--check']),
            ('coordination-history-check', ['python3', 'tools/coordination.py', 'check', '--base', BASE]),
            ('final-dashboard-check', ['python3', 'tools/coordination.py', 'dashboard', '--check']),
            ('whitespace-check', ['git', 'diff', '--check']),
        ],
    }
    if args.phase == 'publish':
        visual = json.loads((HERE / 'pdf-review.json').read_text())
        assert visual['status'] == 'passed'
        assert all(digest(ROOT / p) == h for p, h in visual['reviewed_pdf_sha256'].items())
    target = HERE / f'release-gates-{args.phase}.json'
    assert not target.exists(), 'Do not overwrite an existing stage receipt.'
    receipt = {'schema': 1, 'phase': args.phase, 'status': 'running',
               'started_utc': utc(), 'source_base_commit': subprocess.check_output(
                   ['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
               'proof_input_checkpoint': verification['source_commit'],
               'proof_inputs_sha256': verification['source_inputs_sha256'],
               'runner_sha256': digest(Path(__file__)), 'stages': []}

    def save():
        target.write_text(json.dumps(receipt, indent=2) + '\n')

    save()
    try:
        for name, cmd in commands[args.phase]:
            print('Starting ' + name, flush=True)
            log = HERE / (name + '.log')
            start = time.monotonic()
            with log.open('w') as stream:
                result = subprocess.run(cmd, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT)
            row = {'name': name, 'command': cmd, 'exit_code': result.returncode,
                   'seconds': round(time.monotonic()-start, 3), 'log': log.name,
                   'sha256': digest(log)}
            receipt['stages'].append(row)
            save()
            assert result.returncode == 0, f'{name} failed; see {log}'
            print('Passed ' + name, flush=True)
        assert all(digest(ROOT / p) == h for p, h in inputs.items())
        receipt.update(status='passed', finished_utc=utc(), proof_inputs_unchanged=True)
        save()
    except BaseException as error:
        receipt.update(status='failed_or_interrupted', error=repr(error), finished_utc=utc())
        save()
        raise


if __name__ == '__main__':
    main()
