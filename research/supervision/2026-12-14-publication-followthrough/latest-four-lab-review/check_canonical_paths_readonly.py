from pathlib import Path
import subprocess, json, hashlib, ast
ROOT=Path('/workspace/scratch/72283e91a400/current-round/successor-integration')
OUT=Path('/workspace/scratch/72283e91a400/current-round/latest-four-lab-review')
BASE='8474d24477286e241deb3ccacb4e01601ee79474'
REP='a48eff648186edf222e1e59e0f755e69595140fe'
LAB='e0c9fee2894bab389770d179f208c4fb07064a35'
PRED='08f9402f9e7ddcdc691978c0353fa164b61276c7'
def git(*args):return subprocess.check_output(['git',*args],cwd=ROOT)
def tree(commit):
 result={}
 for line in git('ls-tree','-r',commit).decode().splitlines():
  meta,path=line.split('\t');result[path]=meta.split()[2]
 return result
cache={}
def blob(sha):
 if sha not in cache:cache[sha]=git('cat-file','blob',sha)
 return cache[sha]
old,new,base=tree(LAB),tree(REP),tree(BASE)
future=dict(base)
for path in git('diff','--name-only',PRED,LAB).decode().splitlines():
 if path in old:future[path]=old[path]
 else:future.pop(path,None)
prefix='research/repetition-formalization/Extensions/'
added=[]
for path,sha in new.items():
 if path.startswith(prefix) and path.endswith('.lean') and Path(path).name!='RepetitionAudit.lean':
  target='Extensions/'+Path(path).name
  future[target]=sha;added.append(target)
assert len(added)==43

def resolve(mapping,project,audit):
 roots=[f'research/{project}/Extensions']
 if project=='four-lab-labelsize':roots+=['research/four-lab-converse/Extensions','research/four-lab-converse/vendor/Extensions']
 else:roots+=['research/four-lab-converse/vendor/Extensions']
 roots+=['research/four-lab-formalization/Extensions','research/observation-thresholds/Extensions','Extensions']
 order={};visiting=set();aliases=[]
 def visit(name):
  if name in order:return
  assert name not in visiting
  visiting.add(name)
  found=[f'{root}/{name}.lean' for root in roots if f'{root}/{name}.lean' in mapping]
  assert found,('missing',name)
  assert len({mapping[x] for x in found})==1,('divergent',name,found)
  if len(found)>1:aliases.append({'module':name,'selected':found[0],'aliases':found,'blob':mapping[found[0]]})
  for line in blob(mapping[found[0]]).decode().splitlines():
   if line.startswith('import '):
    for item in line.split()[1:]:
     if item.startswith('Extensions.'):visit(item.removeprefix('Extensions.'))
  order[name]=(found[0],mapping[found[0]])
  visiting.remove(name)
 visit(audit)
 return order,aliases
results=[]
for project,audit in [('four-lab-converse','ObservationConverseAudit'),('four-lab-labelsize','ObservationLabelSizeAudit')]:
 before,_=resolve(old,project,audit);after,aliases=resolve(future,project,audit)
 assert before==after,(project,'source selection changed')
 results.append({'project':project,'modules':len(before),'ordered_source_paths_and_blobs_identical':True,'aliases_accepted_by_existing_code':aliases})
manifest_checks=[]
for project in ['four-lab-formalization','four-lab-converse','four-lab-labelsize']:
 p=f'research/{project}/verification/verification.json'
 receipt=json.loads(blob(old[p]))
 checks=[]
 for row in receipt['inputs']:
  path=row['path'];actual=hashlib.sha256(blob(future[path])).hexdigest()
  prior=hashlib.sha256(blob(old[path])).hexdigest()
  checks.append({'path':path,'sha256':actual,'matches_prior_receipt':actual==row['sha256'],'matches_reviewed_PR26_tree':actual==prior,'prior_receipt_already_differs_from_PR26_tree':prior!=row['sha256']})
 assert all(x['matches_reviewed_PR26_tree'] for x in checks),(project,'input changed by proposed integration')
 manifest_checks.append({'project':project,'inputs':len(checks),'all_reviewed_source_inputs_preserved':True,'comparisons':checks})
formal_code=ast.parse(blob(old['research/four-lab-formalization/verify.py']).decode())
formal_modules=next(ast.literal_eval(n.value) for n in formal_code.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='MODULES' for t in n.targets))
formal_paths=['research/observation-thresholds/Extensions/ObservationComparison.lean' if m=='ObservationComparison' else f'research/four-lab-formalization/Extensions/{m}.lean' for m in formal_modules]
assert all(old[p]==future[p] for p in formal_paths)
seals=[]
for project in ['four-lab-converse','four-lab-labelsize']:
 manifest=json.loads(blob(future[f'research/{project}/UPSTREAM.json']))
 for row in manifest['sources']:
  assert hashlib.sha256(blob(future[row['path']])).hexdigest()==row['sha256']
  assert future[row['path']]==row['git_blob']
  assert git('rev-parse',row['source_commit']+':'+row['source_path']).decode().strip()==row['git_blob']
 seals.append({'project':project,'upstream_sources':len(manifest['sources']),'all_git_blob_sha256_and_source_commit_checks_passed':True})
converse_sources,_=resolve(future,'four-lab-converse','ObservationConverseAudit')
raw_pin='76aeb0c4f84e9919bf46b914b50e2b95efa45afe'
raw_tree=tree(raw_pin)
assert all(raw_tree[path]==sha for path,sha in converse_sources.values())
result={'schema':1,'method':'In-memory Git-tree simulation only; no checkout mutation, build or proof execution.','base':BASE,'repetition':REP,'labelsize':LAB,'canonical_root_scientific_files_added_or_preserved':len(added),'canonical_files':sorted(added),'fixed_formalization_modules_preserved':len(formal_paths),'upstream_seal_checks':seals,'converse_raw_pin':raw_pin,'converse_raw_pin_matches_all_57_current_selected_modules':True,'dynamic_resolvers':results,'receipt_inputs':manifest_checks,'conclusion':'No four-lab verifier edit required when canonical root aliases retain exact bytes and existing scoped/vendor paths and pins remain intact. Divergent aliases continue to fail before compilation.'}
(OUT/'canonicalization-source-resolution.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in ['canonical_files','receipt_inputs','dynamic_resolvers']},indent=2))
print('resolver module counts',[(r['project'],r['modules']) for r in results])
print('preserved recorded input counts',[(r['project'],r['inputs']) for r in manifest_checks])
print('Historical receipt differences pre-existing in PR26 tree',[(r['project'],c['path']) for r in manifest_checks for c in r['comparisons'] if c['prior_receipt_already_differs_from_PR26_tree']])
