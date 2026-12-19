"""Authenticate final hosted root evidence; execute no Lean or typesetting."""
import gzip
import hashlib
import json
from pathlib import Path
import re
import sys

root = Path('/tmp/willy-pr28-pr29-integration')
sys.path.insert(0, str(root))
from tools import evidence as e
from tools import papers

artifact = Path(sys.argv[1])
jobs = json.loads(Path(sys.argv[2]).read_text())['jobs']
head = 'cf1a277b67c791970108a5e9e37e7e857b26b2bb'
checkout = '7779b80f9ee71a0e625166a58d5cdddfc8ea488c'
tree = '79da23741028364b7a14cd8f350b9da2b6872422'
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
read = lambda path: json.loads(path.read_text())
formal = next(j for j in jobs if j['id'] == 152244560194)
controls = next(j for j in jobs if j['id'] == 152244559572)
assert formal['conclusion'] == controls['conclusion'] == 'success'
for job in (formal, controls):
    assert all(s['status'] == 'completed' and s['conclusion'] == 'success'
               for s in job['steps'])

stamp = read(artifact/'lean-input.json')
assert stamp['inputs'] == e.stamp() and len(stamp['inputs']) == 217
assert 'version 4.33.1,' in stamp['version']
toolchain_log = (artifact/'toolchain.txt').read_text()
assert checkout in toolchain_log and 'version 4.33.1,' in toolchain_log
audit = e.parse_audit((artifact/'audit.log').read_text(encoding='utf-8-sig'),
                      (artifact/'kernel.log').read_text(encoding='utf-8-sig'), e.modules())
assert len(audit) == 2998 and len(e.modules()) == 212
compile_matches = re.findall(r'Build completed successfully \((\d+) jobs\)',
                             (artifact/'compile.log').read_text())
assert compile_matches
assert sha(artifact/'numbers.json') == sha(root/'research/expected.json')
data = read(artifact/'evidence.json')
assert data['base_commit'] == checkout
assert data['lean'] == stamp and data['audit'] == audit
book = read(root/'research/registry.json')
assert data['registry'] == book and len(book['claims']) == 301
notes = sorted((root/'notes').glob('*.tex'))
assert data['sources'] == {p.stem: sha(p) for p in notes} and len(notes) == 16
e.validate(book, audit, [p.stem for p in notes], read(root/'research/expected.json'))
toolchain, revisions = e.pins()
assert data['toolchain'] == toolchain and data['revisions'] == revisions and len(revisions) == 9
assert data['diagnostics_sha256'] == sha(artifact/'numbers.json')
expected_linked = read(root/'research/upstream.json')
for key, value in expected_linked.items():
    value['same_sources'] = e.verify_linked(key, value)
assert data['linked'] == expected_linked
# evidence.writej sorts object keys in the archived JSON. The generator renders
# the registry/upstream order read from the authenticated original source files.
# Their complete JSON payloads were compared above; theorem rows stay unchanged.
render_data = dict(data, registry=book, linked=expected_linked)
assert e.index(render_data) == (root/'docs/theorems.md').read_text()

maps = e.paper_maps(render_data)
assert set(p.stem for p in (artifact/'claim-maps').glob('*.json')) == set(maps)
for key, value in maps.items():
    assert read(artifact/'claim-maps'/(key+'.json')) == value

rebuilt_lines = (artifact/'rebuilt-pdf.sha256').read_text().splitlines()
rebuilt_hashes = {}
for line in rebuilt_lines:
    digest, name = line.split(None, 1)
    name = Path(name.strip().lstrip('*')).name
    assert name not in rebuilt_hashes
    rebuilt_hashes[name] = digest
assert set(rebuilt_hashes) == {key+'.pdf' for key in maps}
pdfs = []
bad_pattern = (r'^.*(?:Missing character:|Overfull \\[hv]box|undefined references|'
               r'undefined citations|multiply defined|LaTeX Error:|Citation .* undefined|'
               r'Reference .* undefined).*$')
for key in maps:
    tex = artifact/'papers'/(key+'.tex')
    pdf = artifact/'papers'/(key+'.pdf')
    log = artifact/'papers'/(key+'.log')
    assert tex.read_text() == papers.source(render_data, key)
    papers.valid_pdf(pdf)
    assert not re.findall(bad_pattern, log.read_text(errors='replace'),
                          re.MULTILINE | re.IGNORECASE), key
    digest = sha(pdf)
    assert digest == rebuilt_hashes[key+'.pdf']
    pdfs.append({'paper': key, 'bytes': pdf.stat().st_size,
                 'rebuilt_sha256': digest, 'published_sha256': sha(root/'papers'/(key+'.pdf')),
                 'rebuilt_bytes_match_published': pdf.read_bytes() == (root/'papers'/(key+'.pdf')).read_bytes(),
                 'assembled_source_sha256': sha(tex), 'typesetting_log_sha256': sha(log)})

accepted_bell = read(root/'research/bell-strong-converse/compiled-statements.json')['theorems']
assert len(accepted_bell) == 98
assert all(audit[row['name']] == row for row in accepted_bell)
accepted_repetition = read(root/'research/repetition-formalization/round3/claims.json')['theorems']
assert len(accepted_repetition) == 1251
for row in accepted_repetition:
    assert all(audit[row['name']][key] == row[key] for key in ('name', 'module', 'axioms'))

summary = {
    'schema': 1, 'result': 'authenticated_final_hosted_root_pass',
    'public_head': head, 'checked_commit': checkout, 'checked_tree': tree,
    'workflow_run': 49457045187, 'formal_job': formal['id'], 'controls_job': controls['id'],
    'formal_and_controls_all_steps_successful': True,
    'canonical_root_inputs_matched': 217, 'exporting_scientific_modules': 212,
    'imported_scientific_modules_including_umbrella': 213,
    'unique_theorem_records': 2998, 'registry_claims': 301,
    'accepted_bell_rows_exact': 98, 'accepted_repetition_names_modules_axioms': 1251,
    'full_repetition_statement_row_binding': 'Authenticated independently in the canonical repetition artifact; root pretty-printing uses global qualification.',
    'compile_log_successful_jobs': int(compile_matches[-1]),
    'ordinary_replay_log_bytes': (artifact/'default-check.log').stat().st_size,
    'ordinary_replay_basis': 'Actual successful proof step and unchanged source-bound set-euo-pipefail sequential lean-ci.sh; an empty ordinary replay log is not given fabricated success text.',
    'diagnostics_sha256': sha(artifact/'numbers.json'), 'dependency_pins': 9,
    'theorem_index_matches_actual_audit': True, 'exact_paper_claim_maps': 16,
    'render_order_qualification': 'Archived evidence JSON sorts object keys. Exact index and manuscript regeneration uses the source registry/upstream object order after requiring complete payload equality; no theorem row is rewritten.',
    'fresh_pdf_typesetting_and_inspection': 'passed', 'pdfs': pdfs,
    'all_16_fresh_pdf_bytes_match_published': all(x['rebuilt_bytes_match_published'] for x in pdfs),
    'source_tools': {path: sha(root/path) for path in ['.github/workflows/verify.yml',
                     'tools/lean-ci.sh', 'tools/evidence.py', 'tools/papers.py', 'tools/pdf-ci.sh', 'tools/Audit.lean']},
    'qualification': 'Actual hosted receipts, logs and final generated files are authenticated. No local Lean, numerical replay or typesetting is executed here. The same Lean kernel and pinned compiled dependencies are reused; this is not an independently implemented kernel or human mathematical review.'}
artifact.with_suffix('.authenticated.json').write_text(json.dumps(summary, indent=2)+'\n')
print(json.dumps({k:v for k,v in summary.items() if k not in ('pdfs','source_tools')}, indent=2))
