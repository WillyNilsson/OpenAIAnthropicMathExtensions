"""Rebuild the required FixedQuery dependency closure and audit the new proofs."""
from pathlib import Path
from graphlib import TopologicalSorter
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import argparse, os, json, subprocess as sp, sys, tempfile, hashlib
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from generate import generate, tarski

def require(test,reason):
    if not test: raise RuntimeError(reason)

def run():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--packages',type=Path,required=True,help="Existing .lake/packages for the pinned manifest")
    ap.add_argument('--core',type=Path,default=here.parents[1]/'frontier/decision/lean')
    ap.add_argument('--record',action='store_true',help="Refresh the theorem inventory after successful replay")
    opts=ap.parse_args()
    packages=opts.packages.resolve()
    core=opts.core.resolve()
    deps=[]
    for obj in json.loads((core/'lake-manifest.json').read_bytes())['packages']:
        dep=packages/obj['name']
        rev=sp.check_output(['git','-C',dep,'rev-parse','HEAD'],text=True).strip()
        require(rev==obj['rev'],'wrong package revision: '+obj['name'])
        deps.append(dep/'.lake/build/lib/lean')
    os.chdir(core)
    require('version 4.33.1,' in sp.check_output(['lean','--version'],text=True),'toolchain mismatch')
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td)
        (tmp/'Extensions').mkdir()
        generate(core,tmp/'Extensions/Separated.lean')
        tarski(core,tmp/'Extensions/TraceCode.lean')
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[tmp,*deps])),LEAN_NUM_THREADS="2")
        sources={}
        graph={}
        def add(name):
            if name in sources:return
            rel=Path(*name.split('.')).with_suffix('.lean')
            root=core if name.startswith(('FixedQuery.', 'OAI.')) else (tmp if (tmp/rel).exists() else here)
            text=(root/rel).read_text(encoding="utf-8")
            sources[name]=(root,rel)
            graph[name]=[x.split()[1] for x in text.splitlines()
                         if x.startswith(('import FixedQuery.', 'import Extensions.', 'import OAI.'))]
            for k in graph[name]:add(k)
        add('Extensions.Networks')
        require({n for n in graph if n.startswith('OAI.')} ==
                {'.'.join(p.relative_to(core).with_suffix('').parts)
                 for p in (core/'OAI/NumberTheory/SingleFold').glob('*.lean')},
                'single-fold source closure differs from the vendored project')
        def build(name):
            root,rel=sources[name]
            obj=tmp/rel.with_suffix('.olean')
            obj.parent.mkdir(exist_ok=True,parents=True)
            sp.run(['lean','-j1','-DautoImplicit=false','-DwarningAsError=true',
                    '-R',root,'-o',obj,root/rel],check=True,env=env)
        ts=TopologicalSorter(graph)
        ts.prepare()
        count=0
        print('Rebuilding',len(graph),'modules',flush=True)
        with ThreadPoolExecutor(max_workers=3) as pool:
            pending={}
            while ts.is_active():
                for name in ts.get_ready():
                    pending[pool.submit(build,name)]=name
                finished,_=wait(pending,return_when=FIRST_COMPLETED)
                for job in finished:
                    name=pending.pop(job)
                    job.result()
                    ts.done(name)
                    count+=1
                    print(count,'of',len(graph),name,flush=True)
        audit=sp.check_output(['lean','-j1','-DautoImplicit=false','-DwarningAsError=true',here/'Audit.lean'],
                              encoding='utf-8',env=env)
        rows=[json.loads(line[6:]) for line in audit.splitlines() if line.startswith("AUDIT ")]
        require(rows and 'TOTAL '+str(len(rows)) in audit.splitlines(),'incomplete axiom report')
        require(all(set(r['axioms'])<={'propext','Quot.sound','Classical.choice'} for r in rows),'nonstandard dependency')
        require({r['module'] for r in rows}=={n for n in graph if n.startswith('Extensions.')},'audit scope')
        result={'sources':{n:hashlib.sha256((p/r).read_text(encoding='utf-8').encode()).hexdigest()
                           for n,(p,r) in sorted(sources.items())},
                'theorems':sorted(rows,key=lambda r:(r['module'],r['name']))}
        reg=here/'theorems.json'
        if not opts.record: require(result==json.loads(reg.read_bytes()),'source or statement changed')
        print('Audited',len(rows),'public proofs. Starting fresh kernel replay.',flush=True)
        sp.run(['leanchecker','--fresh','-v','Extensions.Networks'],check=True,env=env)
        if opts.record: reg.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8',newline='\n')
        print('PASS:',len(graph),'rebuilt modules,',len(rows),'registered theorems, fresh kernel replay',flush=True)
if __name__=='__main__':run()
