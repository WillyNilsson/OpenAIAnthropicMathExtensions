"""Rebuild just the counter machine and simulation from the vendored OAI sources."""
from pathlib import Path


def counters(core: Path, tmp: Path):
    path = Path('OAI/NumberTheory/SingleFold')
    target = tmp / path
    target.mkdir(parents=True, exist_ok=True)
    # The later sections of CounterMachine and CounterCompilation build
    # Diophantine polynomials. The Turing machine simulation needs neither.
    src = (core / path / 'CounterMachine.lean').read_text(encoding='utf-8')
    stop = src.index('omit [DecidableEq Q] in\nlemma haltsAt_unique')
    prefix = src[:stop].replace('import OAI.NumberTheory.SingleFold.Packed',
        'import Mathlib.Computability.TuringMachine.ToPartrec\n'
        'import Mathlib.Data.Fintype.Sigma\nimport Mathlib.Data.Fintype.Sum\nimport Mathlib.Data.Fintype.Pi\n'
        'import Mathlib.Tactic.FinCases\nimport Mathlib.Tactic.IntervalCases\n'
        'import Mathlib.Tactic.NormNum\nimport Mathlib.Tactic.Ring')
    (target / 'CounterMachine.lean').write_text(
        prefix + 'end\nend SingleFold.Counter\nend OAI\n', encoding='utf-8')
    src = (core / path / 'MacroMachine.lean').read_text(encoding='utf-8')
    (target / 'MacroMachine.lean').write_text(src.replace(
        'import OAI.NumberTheory.SingleFold.CounterCompilation',
        'import OAI.NumberTheory.SingleFold.CounterMachine'), encoding='utf-8')
