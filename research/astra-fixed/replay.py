"""Recheck the incremental modules against the unchanged FixedQuery build."""
from pathlib import Path
import argparse,hashlib,os,json,tempfile,subprocess as sp,sys
from graphlib import TopologicalSorter
def check(ok,why):
    if not ok:raise RuntimeError(why)
def collect(out):
    rows=[json.loads(line[6:]) for line in out.splitlines() if line.startswith("AUDIT ")]
    check(rows and "TOTAL "+str(len(rows)) in out.splitlines(),"audit incomplete")
    check(all(set(row["axioms"])<={"propext","Quot.sound","Classical.choice"} for row in rows),"dependencies")
    return sorted(rows,key=lambda x:(x["module"],x["name"]))
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages",type=Path,required=True)
    pk=parser.parse_args().packages.resolve()
    here=Path(__file__).resolve().parent
    core=here.parent/"frontier/decision/lean"
    ext=sorted((here/"Extensions").glob("Astra*.lean"))
    check(ext,"no proof checkpoint yet")
    manifest=json.loads((core/"lake-manifest.json").read_bytes())
    deps=[]
    for p in manifest["packages"]:
        parent=pk/p["name"]
        check(sp.check_output(["git","-C",parent,"rev-parse","HEAD"],text=True).strip()==p["rev"],p["name"])
        deps.append(parent/".lake/build/lib/lean")
    os.chdir(core)
    check("version 4.33.1," in sp.check_output(["lean","--version"],text=True),"toolchain")
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[tmp,*deps])),LEAN_NUM_THREADS="2")
        def compile_file(p,root):
            rel=p.relative_to(root)
            obj=tmp/rel.with_suffix(".olean")
            obj.parent.mkdir(exist_ok=True,parents=True)
            sp.run(["lean","-j1","-DautoImplicit=false","-DwarningAsError=true","-R",root,"-o",obj,p],check=True,env=env)
        fs=[*core.glob("FixedQuery/*.lean"),*core.glob("OAI/NumberTheory/SingleFold/*.lean"),core/"FixedQuery.lean"]
        mods={".".join(p.relative_to(core).with_suffix("").parts):p for p in fs}
        graph={m:{s.split()[1] for s in f.read_text(encoding="utf-8").splitlines() if s.startswith(("import FixedQuery.","import OAI."))} for m,f in mods.items()}
        for name in TopologicalSorter(graph).static_order():compile_file(mods[name],core)
        for f in ext:compile_file(f,here)
        text=sp.check_output(["lean","-j1","-DwarningAsError=true",here/"Audit.lean"],encoding="utf-8",env=env)
        rows=collect(text)
        check(rows==json.loads((here/"theorems.json").read_bytes()),"declaration registry changed")
        check({r["module"] for r in rows}=={"Extensions."+f.stem for f in ext},"incomplete module set")
        sp.run(["leanchecker","--fresh","-v","Extensions."+ext[-1].stem],env=env,check=True)
        print("Verified",len(ext),"incremental modules and",len(rows),"theorem statements")
if __name__=="__main__":main()
