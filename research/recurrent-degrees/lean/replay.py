"""Rebuild the required FixedQuery dependency closure and audit the new proofs."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from schedule import scheduled
from counter import counters

ROOT = 'Extensions.OneJump'
LEAN = ['lean', '-j1', '-DautoImplicit=false', '-DwarningAsError=true']
STANDARD = {'propext', 'Quot.sound', 'Classical.choice'}


def require(test, reason):
    if not test:
        raise RuntimeError(reason)


def dependencies(core, packages):
    deps = []
    for obj in json.loads((core / 'lake-manifest.json').read_bytes())['packages']:
        dep = packages / obj['name']
        rev = sp.check_output(['git', '-C', dep, 'rev-parse', 'HEAD'], text=True).strip()
        require(rev == obj['rev'], 'wrong package revision: ' + obj['name'])
        deps.append(dep / '.lake/build/lib/lean')
    return deps


def project(core, tmp):
    """Use clean objects for every local module, including generated and adapted sources."""
    sources = {}
    graph = {}

    def add(name):
        if name in sources:
            return
        rel = Path(*name.split('.')).with_suffix('.lean')
        if (tmp / rel).exists():
            root = tmp
        elif name.startswith(('FixedQuery.', 'OAI.')):
            root = core
        else:
            root = HERE
        text = (root / rel).read_text(encoding="utf-8")
        sources[name] = (root, rel)
        graph[name] = [
            line.split()[1] for line in text.splitlines()
            if line.startswith(('import FixedQuery.', 'import Extensions.', 'import OAI.'))
        ]
        for dep in graph[name]:
            add(dep)

    add(ROOT)
    required = {'Extensions.' + p.stem for p in (HERE / 'Extensions').glob('*.lean')}
    required.update({'Extensions.Scheduled', 'Extensions.ScheduledCode'})
    require(required == {n for n in graph if n.startswith('Extensions.')}, 'extension scope')
    counter_set = {'OAI.NumberTheory.SingleFold.' + m for m in
                   ('CounterMachine', 'MacroMachine', 'TuringSimulation', 'RecursiveEnumeration')}
    require(counter_set == {n for n in graph if n.startswith('OAI.')}, 'counter scope')
    return sources, graph


def rebuild(sources, graph, tmp, env):
    def build(name):
        root, rel = sources[name]
        obj = tmp / rel.with_suffix('.olean')
        obj.parent.mkdir(exist_ok=True, parents=True)
        sp.run([*LEAN, '-R', root, '-o', obj, root / rel], check=True, env=env)

    ts = TopologicalSorter(graph)
    ts.prepare()
    count = 0
    print('Rebuilding', len(graph), 'modules', flush=True)
    with ThreadPoolExecutor(max_workers=3) as pool:
        pending = {}
        while ts.is_active():
            for name in ts.get_ready():
                pending[pool.submit(build, name)] = name
            finished, _ = wait(pending, return_when=FIRST_COMPLETED)
            for job in finished:
                name = pending.pop(job)
                job.result()
                ts.done(name)
                count += 1
                print(count, 'of', len(graph), name, flush=True)


def inventory(sources, env):
    audit = sp.check_output([*LEAN, HERE / 'Audit.lean'], encoding='utf-8', env=env)
    rows = [json.loads(s[6:]) for s in audit.splitlines() if s.startswith("AUDIT ")]
    require(rows and f'TOTAL {len(rows)}' in audit.splitlines(), 'incomplete axiom report')
    require(len({r['name'] for r in rows}) == len(rows), 'duplicate theorem')
    require(all(set(r['axioms']) <= STANDARD for r in rows), 'nonstandard dependency')
    expected = {n for n in sources if n.startswith('Extensions.')}
    require({r['module'] for r in rows} == expected, 'audit scope')
    return {
        'sources': {
            n: hashlib.sha256((p/r).read_text(encoding='utf-8').encode()).hexdigest()
            for n, (p, r) in sorted(sources.items())
        },
        'theorems': sorted(rows, key=lambda r: (r['module'], r['name'])),
    }


def run():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--packages', type=Path, required=True,
                    help="Existing .lake/packages for the pinned manifest")
    ap.add_argument('--core', type=Path, default=HERE.parents[1] / 'frontier/decision/lean')
    ap.add_argument('--record', action='store_true',
                    help="Refresh the theorem inventory after successful replay")
    opts = ap.parse_args()
    core = opts.core.resolve()
    deps = dependencies(core, opts.packages.resolve())
    os.chdir(core)
    version = sp.check_output(['lean', '--version'], text=True)
    require('version 4.33.1,' in version, 'toolchain mismatch')
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        (tmp / 'Extensions').mkdir()
        scheduled(core, tmp / 'Extensions')
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [tmp, *deps])),
                   LEAN_NUM_THREADS="2")
        counters(core, tmp)
        sources, graph = project(core, tmp)
        rebuild(sources, graph, tmp, env)
        result = inventory(sources, env)
        count = len(result['theorems'])
        reg = HERE / 'theorems.json'
        if not opts.record:
            require(result == json.loads(reg.read_bytes()), 'source or statement changed')
        print('Audited', count, 'public proofs. Starting fresh kernel replay.', flush=True)
        sp.run(['leanchecker', '--fresh', '-v', ROOT], check=True, env=env)
        if opts.record:
            reg.write_text(json.dumps(result, ensure_ascii=False, indent=2) + '\n',
                           encoding='utf-8', newline='\n')
        print('PASS:', len(graph), 'rebuilt modules,', count,
              'registered theorems, fresh kernel replay', flush=True)


if __name__ == '__main__':
    run()
