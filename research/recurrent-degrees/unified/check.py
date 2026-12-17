"""Reproduce the combined proof on the pinned Matveev toolchain."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from port import prepare, replay

REV = '4ecdc9f1dc6bac40a7f61ca41f620b176704e550'
FINAL = ('Extensions.Masked', 'Extensions.Digits', 'Extensions.Unary', 'Extensions.Logarithms',
         'Extensions.Exact', 'Extensions.Obstruction', 'Extensions.TwoRoots', 'Extensions.SignedRoots',
         'Extensions.Windows', 'Extensions.Projection', 'Extensions.SearchHeight',
         'Extensions.WindowBound', 'Extensions.Paths', 'Extensions.Bands',
         'Extensions.SparseRows', 'Extensions.NormalForm', 'Extensions.Trim', 'Extensions.Parity',
         'Extensions.ResidueMask', 'Extensions.Rotation', 'Extensions.Interpolation',
         'Extensions.Ultimate', 'Extensions.Synchronized', 'Extensions.ThinDecoder',
         'Extensions.ThinRecurrence', 'Extensions.ThinVisits', 'Extensions.ThinFourier')
ROOTS = ('Extensions.Synchronized', 'Extensions.ThinFourier')


def path(name):
    return Path(*name.split('.')).with_suffix('.lean')


def generate(work):
    work.mkdir(parents=True, exist_ok=True)
    (work / "lean-toolchain").write_bytes((HERE / "lean-toolchain").read_bytes())
    graph = prepare(work)
    for n in FINAL:
        dst = work / path(n)
        replay.require(n not in graph, f"module name collision: {n}")
        src = HERE / path(n)
        if not dst.exists() or dst.read_bytes() != src.read_bytes():
            dst.write_bytes(src.read_bytes())
        graph[n] = [line.split()[1] for line in src.read_text().splitlines()
                    if line.startswith('import Extensions.')]
    report = (replay.HERE / 'Audit.lean').read_text(encoding='utf-8')
    # Inspect the external theorem itself as well as its local consequences.
    report += '''
run_cmd do
  let name := `Matveev.matveev_rat'
  let some info := (← getEnv).find? name | throwError "Missing Matveev declaration"
  unless info.isTheorem do throwError "Expected a proved theorem at {name}"
  let axs ← collectAxioms name
  let row := Json.mkObj [
    ("name", toJson name.toString),
    ("axioms", toJson ((axs.map Name.toString).qsort (· < ·)))]
  IO.println ("DEPENDENCY " ++ row.compress)
'''
    (work / 'Audit.lean').write_text(report.replace(replay.ROOT, '\nimport '.join(ROOTS)), encoding='utf-8')
    return graph


def verify_dep(dep):
    def git(*args):
        return sp.check_output(['git', *args], cwd=dep, text=True).strip()

    replay.require(git('rev-parse', 'HEAD') == REV, 'unexpected Matveev revision')
    replay.require(not git('status', '--porcelain'), 'Matveev source tree is not clean')
    replay.require((dep / 'lean-toolchain').read_text().strip() ==
                   (HERE / 'lean-toolchain').read_text().strip(), 'toolchain mismatch')
    replay.require('version 4.36.0,' in sp.check_output(['lean', '--version'], cwd=dep,
                   text=True), 'wrong Lean version')
    sp.run(['lake', 'build', 'Matveev.Consequences', 'Mathlib.Computability.Halting'], cwd=dep, check=True)
    replay.dependencies(dep, dep / '.lake/packages')
    return sp.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=dep, text=True).strip()


def audit(work, graph, env, record, fresh=False):
    rows = sp.check_output(['lean', '-j1', '-DautoImplicit=false', 'Audit.lean'],
                           cwd=work, env=env, encoding='utf-8').splitlines()
    deps = [json.loads(s[11:]) for s in rows if s.startswith('DEPENDENCY ')]
    replay.require(len(deps) == 1 and deps[0]['name'] == "Matveev.matveev_rat'"
                   and set(deps[0]['axioms']) <= replay.STANDARD, 'unexpected Matveev dependency')
    proofs = [json.loads(s[6:]) for s in rows if s.startswith('AUDIT ')]
    replay.require(f'TOTAL {len(proofs)}' in rows, 'incomplete audit')
    replay.require(len({r['name'] for r in proofs}) == len(proofs), 'duplicate proof')
    replay.require({n for n in graph if n.startswith('Extensions.')} ==
                   {r['module'] for r in proofs}, 'wrong scope')
    replay.require(all(set(r['axioms']) <= replay.STANDARD for r in proofs), 'nonstandard dependency')
    focus = [r for r in proofs if r['module'] in FINAL]
    central = {'Extensions.Logarithms.gap', 'Extensions.Exact.two_powers',
               'Extensions.Exact.fixed_witness', 'Extensions.Exact.fixed_queries',
               'Extensions.Exact.finite_union', 'Extensions.Exact.slope',
               'Extensions.Exact.masked', 'Extensions.Exact.classification',
               'Extensions.Unary.at_most_one', 'Extensions.Digits.pump',
               'Extensions.Obstruction.obstruction', 'Extensions.Obstruction.extremes',
               'Extensions.Obstruction.Same.minimal', 'Extensions.Obstruction.Same.equation',
               'Extensions.TwoRoots.classify', 'Extensions.TwoRoots.decidability',
               'Extensions.TwoRoots.positive_roots', 'Extensions.TwoRoots.repeated_codes',
               'Extensions.SignedRoots.classify', 'Extensions.SignedRoots.decidability',
               'Extensions.SignedRoots.small', 'Extensions.SignedRoots.all_split',
               'Extensions.SignedRoots.active', 'Extensions.Synchronized.signed',
               'Extensions.TwoRoots.lower', 'Extensions.Windows.least',
               'Extensions.Windows.Respect.ex', 'Extensions.WindowBound.witness',
               'Extensions.WindowBound.compiler', 'Extensions.Paths.repeatPoint',
               'Extensions.Bands.signs', 'Extensions.SparseRows.bands',
               'Extensions.Synchronized.sum_degree', 'Extensions.Synchronized.degree',
               'Extensions.Synchronized.fixed', 'Extensions.Synchronized.geometry_of_rotation',
               'Extensions.Rotation.supply', 'Extensions.Rotation.returns', 'Extensions.Rotation.periods',
               'Extensions.Rotation.proportional', 'Extensions.Rotation.floorPath',
               'Extensions.NormalForm.classify', 'Extensions.NormalForm.growth',
               'Extensions.Trim.correct', 'Extensions.Trim.finite_input', 'Extensions.Trim.classify',
               'Extensions.Parity.finite_input', 'Extensions.Parity.infinite_iff',
               'Extensions.Parity.ultimate', 'Extensions.Parity.boost_equation',
               'Extensions.ResidueMask.minimal', 'Extensions.ResidueMask.split',
               'Extensions.ResidueMask.expansion', 'Extensions.ResidueMask.easy',
               'Extensions.ResidueMask.complete', 'Extensions.Interpolation.repeated',
               'Extensions.Ultimate.prime', 'Extensions.Ultimate.powers',
               'Extensions.Ultimate.progression', 'Extensions.Ultimate.affine_equation',
               'Extensions.Ultimate.finite_iff', 'Extensions.ThinDecoder.decode',
               'Extensions.ThinDecoder.synchrony', 'Extensions.ThinDecoder.partial_iff',
               'Extensions.ThinDecoder.concrete_bounds', 'Extensions.ThinDecoder.concrete_product',
               'Extensions.ThinRecurrence.recurrence', 'Extensions.ThinRecurrence.range_iff',
               'Extensions.ThinRecurrence.realized', 'Extensions.ThinVisits.hits_of_moments',
               'Extensions.ThinFourier.error_bound', 'Extensions.ThinFourier.moments_of_expansion',
               'Extensions.ThinFourier.multiplication'}
    replay.require(central <= {r['name'] for r in focus}, 'missing result')
    data = {
        'matveev_commit': REV,
        'matveev_theorem': deps[0],
        'lean_version': '4.36.0',
        'sources': {n: hashlib.sha256((work / path(n)).read_bytes()).hexdigest()
                    for n in sorted(graph)},
        'public_count': len(proofs),
        'combined_theorems': sorted(focus, key=lambda row: row['name']),
    }
    file = HERE / 'combined.json'
    if not record:
        replay.require(data == json.loads(file.read_bytes()), 'proof inventory changed')
    print('Standard axiom audit passed for', len(proofs), 'public proofs.', flush=True)
    # Check the new files in the kernel over their compiled imports.
    # This differs from the 4.33.1 replay of the full closure from scratch.
    for name in FINAL:
        sp.run(['leanchecker', '-v', name], cwd=work, env=env, check=True)
    if fresh:
        print('Replaying the complete combined environment from scratch.', flush=True)
        for root in ROOTS:
            sp.run(['leanchecker', '--fresh', '-v', root], cwd=work, env=env, check=True)
    if record:
        file.write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    print('PASS:', len(graph), 'local modules, including the combined theorem', flush=True)


def run():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--matveev', type=Path, required=True, help='Clean checkout of ' + REV)
    ap.add_argument('--record', action='store_true', help='Refresh inventory after replay')
    ap.add_argument('--fresh', action='store_true',
                    help='Additionally replay all imported declarations in an empty Lean environment')
    args = ap.parse_args()
    dep = args.matveev.resolve()
    os.chdir(HERE)
    deps = verify_dep(dep)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        graph = generate(work)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), deps]), LEAN_NUM_THREADS='2')
        # The imported 4.33.1 sources use tactic names deprecated on 4.36.
        # Keep warnings visible. The 4.33.1 replay treats them as errors.
        replay.LEAN = ['lean', '-j1', '-DautoImplicit=false']
        replay.rebuild({n: (work, path(n)) for n in graph}, graph, work, env)
        audit(work, graph, env, args.record, args.fresh)


if __name__ == '__main__':
    run()
