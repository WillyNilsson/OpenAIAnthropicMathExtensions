"""Apply the scheduled interval change to the checked two-power generator."""
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1] / 'two-power-degree' / 'lean'))
from generate import generate, tarski


def scheduled(core, out):
    generate(core, out / 'Scheduled.lean')
    tarski(core, out / 'ScheduledCode.lean')
    file = out / 'Scheduled.lean'
    src = file.read_text(encoding='utf-8')
    # Only the endpoints controlling indices change. The input bound remains dyadic.
    src = 'import Extensions.Intervals\n' + src
    src = src.replace('namespace FixedQuery\nstructure GapData', '''open Extensions.Intervals
variable [schedule : Schedule]
namespace FixedQuery
structure GapData''')
    src = src.replace('def Cut (B', 'def Split (B')
    src = src.replace('2 ^ (i + 1)', 'edge (i + 1)').replace('2 ^ (i + 2)', 'edge (i + 2)')
    src = src.replace('end GapData', '''def Cut (B : GapData) := ∃ s : Schedule, @Split s B
end GapData''')
    src = src.replace('.Cut', '.Split')
    src = src.replace('dyadic_cells', 'cells_comp').replace('dyadic ', 'blocks ')
    src = src.replace('cells_iff', 'interval_iff').replace('cells_zero', 'at_zero')
    src = src.replace('cells_cover', 'cover_index')
    src = src.replace('a.trans_le (Nat.pow_le_pow_right (by decide)', 'a.trans_le (schedule.mono.monotone')
    src = src.replace('apply Nat.pow_le_pow_right (by decide)\n    change x.2',
                      'apply schedule.mono.monotone\n    change x.2')
    # Hide the particular schedule from the Tarski layer.
    start = src.index('theorem fixed_query (')
    stop = src.index('theorem every_fixed_query', start)
    old = src[start:stop]
    wrapper = old[:old.index(':= by')].replace('.Split', '.Cut') + '''\
:= by
  obtain ⟨s,h⟩ := hB
  let : Schedule := s
  exact scheduled_query b h hg hu p

'''
    src = src[:start] + old.replace('theorem fixed_query', 'theorem scheduled_query') + wrapper + \
          src[stop:].replace('.Split', '.Cut')
    for name in ('abs_sum', 'conjunction', 'Difference.side_test', 'Difference.sum',
                 'bounded', 'test_arith', 'test_correct', 'test_depends', 'lex'):
        src = src.replace('private theorem ' + name, 'omit schedule in\nprivate theorem ' + name)
    src = src.replace('theorem fixed_query (', 'omit schedule in\ntheorem fixed_query (')
    src = src.replace('namespace FixedQuery.Eliminate', 'namespace FixedQuery.Eliminate\nomit schedule')
    src = src.replace('theorem every_fixed_query', 'omit schedule in\ntheorem every_fixed_query')
    # Keep both the original and the generalized front end importable.
    for path in (file, out / 'ScheduledCode.lean'):
        if path != file:
            src = path.read_text(encoding='utf-8')
        for old, new in (('Extensions.Separated', 'Extensions.Scheduled'),
                         ('GapData', 'ScheduledData'), ('GapRow', 'ScheduledRow'),
                         ('GapFront', 'ScheduledFront'), ('TraceCode', 'ScheduledCode'),
                         ('gap_', 'scheduled_')):
            src = src.replace(old, new)
        path.write_text(src, encoding='utf-8', newline='\n')
