#!/usr/bin/env python3
"""Query original-name locations or import closures in the source navigation index."""
import argparse,collections,json,sqlite3
from pathlib import Path

def main():
    p=argparse.ArgumentParser();p.add_argument('name');p.add_argument('--project');p.add_argument('--closure',action='store_true');p.add_argument('--database',default='/tmp/alpoge_primary_cache/corpus.sqlite');a=p.parse_args()
    c=sqlite3.connect(a.database);c.row_factory=sqlite3.Row
    if not a.closure:
        q='select * from declarations where (name=? or qualified_name=?)';v=[a.name,a.name]
        if a.project:q+=' and project=?';v.append(a.project)
        print(json.dumps([dict(x) for x in c.execute(q,v)],indent=2));return
    if not a.project:p.error('--project is required for --closure')
    modules={r['module']:dict(r) for r in c.execute('select * from modules where project=?',(a.project,))}
    im=collections.defaultdict(list)
    for r in c.execute('select * from imports where project=?',(a.project,)):im[r['module']].append(r['imported'])
    todo=[a.name];seen=set()
    while todo:
        m=todo.pop()
        if m not in modules or m in seen:continue
        seen.add(m);todo.extend(im[m])
    print(json.dumps({'warning':'Syntactic import closure, not elaborated constant dependencies.','modules':len(seen),'lines':sum(modules[m]['lines'] for m in seen),'members':sorted(seen)},indent=2))

if __name__=='__main__':main()
