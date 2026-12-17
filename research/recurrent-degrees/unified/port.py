"""Generate Lean 4.36 inputs from the audited 4.33.1 source closure."""
import sys
from pathlib import Path
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'lean'))
import replay


def port(name, text):
    if name == "Extensions.Degrees":
        text = "import Mathlib.Computability.Halting\n" + text
    if name.endswith(".RecursiveEnumeration"):
        text = "import Mathlib.Computability.RE\n" + text
    if name == 'Extensions.Tables':
        text = text.replace('  simp [eq_comm,h]', '  rw [eq_comm] at h\n  simp [h]')
    # The induction case label changed in 4.36.
    if "Nat.strong_induction_on" in text:
        text = text.replace("| h ", "| ind ")
    return text.replace('import Mathlib.Logic.ExistsUnique', 'import Mathlib.Basic.ExistsUnique')


def prepare(out):
    core = HERE.parent.parent / 'frontier/decision/lean'
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp)
        (tmp / 'Extensions').mkdir()
        replay.scheduled(core, tmp / 'Extensions')
        replay.counters(core, tmp)
        sources, graph = replay.project(core, tmp)
        for n, (root, path) in sources.items():
            body = port(n, (root / path).read_text(encoding='utf-8'))
            file = out / path
            file.parent.mkdir(exist_ok=True, parents=True)
            if not file.exists() or file.read_text(encoding='utf-8') != body:
                file.write_text(body, encoding='utf-8')
    return graph
