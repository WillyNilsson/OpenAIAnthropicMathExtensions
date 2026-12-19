#!/usr/bin/env python3
"""Index declaration locations and *syntactic module imports* without running Lean.

This is a navigation index, not a proof-dependency or semantic verifier. Source
text is deliberately not stored in the distributable index.
"""
import argparse, collections, gzip, hashlib, json, re, sqlite3
from pathlib import Path

DECL = re.compile(r'^\s*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(theorem|lemma|def|abbrev|structure|class|axiom|instance|inductive|opaque)\s+([^\s(:{\[]+)')
IMPORT = re.compile(r'^\s*(?:public\s+)?import\s+(?:all\s+)?([\w.]+)', re.M)
SCOPE = re.compile(r'^\s*(?:(noncomputable)\s+)?(namespace|section|end)\b\s*([^\s]*)')

def strip_comments(s):
    # Keep line locations, support nested Lean block comments, and preserve strings.
    out=[]; i=0; depth=0; string=False
    while i<len(s):
        if depth:
            if s[i:i+2]=='/-': depth+=1;out.extend('  ');i+=2
            elif s[i:i+2]=='-/':depth-=1;out.extend('  ');i+=2
            else:out.append('\n' if s[i]=='\n' else ' ');i+=1
        elif string:
            out.append(s[i])
            if s[i]=='\\' and i+1<len(s):out.append(s[i+1]);i+=2;continue
            if s[i]=='"':string=False
            i+=1
        elif s[i:i+2]=='/-':depth=1;out.extend('  ');i+=2
        elif s[i:i+2]=='--':
            j=s.find('\n',i)
            if j<0:j=len(s)
            out.extend(' '*(j-i));i=j
        else:
            if s[i]=='"':string=True
            out.append(s[i]);i+=1
    return ''.join(out)

def declarations(text):
    scopes=[]
    for line_no,line in enumerate(text.splitlines(),1):
        m=SCOPE.match(line)
        if m:
            _,kind,name=m.groups()
            if kind=='namespace':scopes.append(('namespace',name))
            elif kind=='section':scopes.append(('section',name))
            elif scopes:scopes.pop()
        m=DECL.match(line)
        if m:
            kind,name=m.groups()
            if name in [':=','where',':','[']:continue
            ns='.'.join(n for k,n in scopes if k=='namespace')
            qualified=(ns+'.' if ns else '')+name
            yield kind,name,qualified,line_no

def main():
    p=argparse.ArgumentParser();p.add_argument('--source',type=Path,default=Path('/tmp/alpoge_primary_cache/Arithmetic'))
    p.add_argument('--database',type=Path,default=Path('/tmp/alpoge_primary_cache/corpus.sqlite'))
    p.add_argument('--out',type=Path,default=Path(__file__).resolve().parents[1]/'data');args=p.parse_args()
    args.out.mkdir(parents=True,exist_ok=True)
    if args.database.exists():args.database.unlink()
    db=sqlite3.connect(args.database)
    db.executescript('''
    PRAGMA journal_mode=OFF; PRAGMA synchronous=OFF;
    CREATE TABLE modules(project TEXT,module TEXT,path TEXT,lines INTEGER,bytes INTEGER,sha256 TEXT,PRIMARY KEY(project,module));
    CREATE TABLE imports(project TEXT,module TEXT,imported TEXT);
    CREATE TABLE declarations(project TEXT,module TEXT,kind TEXT,name TEXT,qualified_name TEXT,line INTEGER);
    ''')
    stats=collections.defaultdict(lambda:collections.Counter());sha_projects=collections.defaultdict(set);sha_count=collections.Counter();total=0
    manifest_path=args.out/'modules.jsonl.gz';decl_path=args.out/'declarations.jsonl.gz'
    with gzip.open(manifest_path,'wt') as mf,gzip.open(decl_path,'wt') as df:
        for path in sorted(args.source.glob('*/src/**/*.lean')):
            rel=path.relative_to(args.source);project=rel.parts[0];module='.'.join(rel.parts[2:])[:-5]
            b=path.read_bytes();s=b.decode('utf-8');lines=s.count('\n');sha=hashlib.sha256(b).hexdigest()
            # Most generated files have no comments: avoid the lexical pass in this case.
            clean=strip_comments(s) if '/-' in s or '--' in s else s
            imps=IMPORT.findall(clean);decls=list(declarations(clean))
            db.execute('INSERT INTO modules VALUES(?,?,?,?,?,?)',(project,module,str(rel),lines,len(b),sha))
            db.executemany('INSERT INTO imports VALUES(?,?,?)',((project,module,i) for i in imps))
            db.executemany('INSERT INTO declarations VALUES(?,?,?,?,?,?)',((project,module,k,n,q,l) for k,n,q,l in decls))
            mf.write(json.dumps({'project':project,'module':module,'path':str(rel),'lines':lines,'bytes':len(b),'sha256':sha,'imports':imps},separators=(',',':'))+'\n')
            for k,n,q,l in decls:df.write(json.dumps([project,module,k,n,q,l],separators=(',',':'))+'\n')
            stats[project].update({'modules':1,'lines':lines,'bytes':len(b),'declarations':len(decls),'imports':len(imps)})
            sha_projects[sha].add(project);sha_count[sha]+=1;total+=1
            if total%10000==0:print('indexed',total,flush=True)
    db.executescript('CREATE INDEX decl_name ON declarations(name); CREATE INDEX decl_qualified ON declarations(qualified_name); CREATE INDEX import_target ON imports(project,imported);')
    db.commit()
    overlap={}
    projects=sorted(stats)
    for a in projects:
        for b in projects:
            if a<b:overlap[a+'|'+b]=sum(a in ps and b in ps for ps in sha_projects.values())
    license_files=[str(x.relative_to(args.source)) for x in args.source.rglob('*') if x.is_file() and any(y in x.name.lower() for y in ['license','licence','copying'])]
    (args.out/'corpus_summary.json').write_text(json.dumps({'method':'Static source index; import edges are not elaborated proof dependencies. Declaration names use a lightweight parser and need source confirmation.',
        'projects':dict(stats),'totals':dict(sum(stats.values(),collections.Counter())),
        'distinct_module_byte_hashes':len(sha_count),'files_in_repeated_byte_hash_groups':sum(c for c in sha_count.values() if c>1),
        'pairwise_identical_modules':overlap,'license_filename_matches':license_files},indent=2))
    print(json.dumps({'totals':dict(sum(stats.values(),collections.Counter())),'unique_sha256':len(sha_count),'database_bytes':args.database.stat().st_size}),flush=True)

if __name__=='__main__':main()
