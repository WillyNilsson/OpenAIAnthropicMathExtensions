#!/usr/bin/env python3
"""Capture the public verification catalogue and reconcile source import closures."""
import collections, concurrent.futures, hashlib, json, re, sqlite3, time, urllib.request, urllib.error
from pathlib import Path
from urllib.parse import urljoin
from html.parser import HTMLParser

class Node:
    def __init__(self,tag='',attrs=()):self.tag=tag;self.attrs=dict(attrs);self.children=[]
    def find_all(self,tags):
        tags=[tags] if isinstance(tags,str) else tags
        return [r for c in self.children if isinstance(c,Node) for r in ([c] if c.tag in tags else [])+c.find_all(tags)]
    def find(self,tag):return next(iter(self.find_all(tag)),None)
    def select(self,tag):return self.find_all(tag)
    def __getitem__(self,key):return self.attrs[key]
    def get_text(self,separator='',strip=False):
        parts=[]
        def rec(n):
            for c in n.children:
                if isinstance(c,Node):rec(c)
                else:parts.append(c.strip() if strip else c)
        rec(self)
        return separator.join(p for p in parts if p or not strip)
    @property
    def h1(self):return self.find('h1')

class SimpleHTML(HTMLParser):
    def __init__(self,s):
        super().__init__(convert_charrefs=True);self.root=Node();self.stack=[self.root];self.feed(s)
    def handle_starttag(self,tag,attrs):
        n=Node(tag,attrs);self.stack[-1].children.append(n)
        if tag not in {'meta','link','br','hr','img','input','source','wbr'}:self.stack.append(n)
    def handle_endtag(self,tag):
        for i in range(len(self.stack)-1,0,-1):
            if self.stack[i].tag==tag:self.stack=self.stack[:i];break
    def handle_data(self,data):self.stack[-1].children.append(data)

def BeautifulSoup(s,parser):return SimpleHTML(s).root

BASE='https://math.mit.edu/~drew/alpoge-anon-claude/'
ROOT=Path(__file__).resolve().parents[1]

def get(url):
    cache=Path('/tmp/alpoge_primary_cache/verification_pages');cache.mkdir(parents=True,exist_ok=True)
    dest=cache/(hashlib.sha256(url.encode()).hexdigest()+'.html')
    if dest.exists():return dest.read_text()
    for attempt in range(3):
        try:
            with urllib.request.urlopen(url,timeout=40) as r:s=r.read().decode()
            dest.write_text(s);return s
        except (urllib.error.URLError,TimeoutError):
            if attempt==2:raise
            time.sleep(attempt+1)

def main():
    soup=BeautifulSoup(get(BASE),'html.parser')
    catalog=[]
    for row in soup.select('table')[0].select('tr')[1:]:
        cells=row.find_all(['td','th'])
        if len(cells)<4:continue
        catalog.append({'number':int(cells[0].get_text()),'published_statement':cells[1].get_text(strip=True),
            'targets':[{'label':a.get_text(' ',strip=True),'url':urljoin(BASE,a['href'])} for a in cells[2].find_all('a')],
            'reported_verdict':cells[3].get_text(' ',strip=True),'independent_semantic_audit':'pending'})
    project_urls=sorted({t['url'].split('#')[0] for s in catalog for t in s['targets']})
    db=sqlite3.connect('/tmp/alpoge_primary_cache/corpus.sqlite')
    modules={(p,m):{'lines':n,'sha256':h} for p,m,n,h in db.execute('select project,module,lines,sha256 from modules')}
    imports=collections.defaultdict(list)
    for p,m,i in db.execute('select project,module,imported from imports'):imports[(p,m)].append(i)
    def closure(p,roots):
        todo=list(roots);seen=set()
        while todo:
            m=todo.pop()
            if m in seen or (p,m) not in modules:continue
            seen.add(m);todo.extend(imports[(p,m)])
        return seen
    reports=[];target_map={}
    with concurrent.futures.ThreadPoolExecutor(2) as pool:
        pages=list(pool.map(get,project_urls))
    for url,html in zip(project_urls,pages):
        ps=BeautifulSoup(html,'html.parser');project=ps.h1.get_text(strip=True)
        table=ps.select('table')[0];targets=[]
        for row in table.select('tr')[1:]:
            cells=row.find_all(['td','th'])
            if len(cells)<3:continue
            a=cells[0].find('a')
            if not a:continue
            name=a.get_text(strip=True);module='Statements.'+name
            cl=closure(project,[module]);target={'module':module,'published_type':cells[1].get_text(' ',strip=True),
                'reported_status':cells[2].get_text(' ',strip=True),'static_import_closure_modules':len(cl),
                'static_import_closure_lines':sum(modules[(project,m)]['lines'] for m in cl)}
            target_map[urljoin(url,a['href'])]={'project':project,**target};targets.append(target)
        allcl=closure(project,[t['module'] for t in targets])
        text=ps.get_text(' ',strip=True)
        match=re.search(r'come to ([\d,]+) modules and ([\d,]+) lines',text)
        reported=[int(x.replace(',','')) for x in match.groups()] if match else None
        actual=[len(allcl),sum(modules[(project,m)]['lines'] for m in allcl)]
        reports.append({'project':project,'url':url,'targets':targets,'reported_closure':reported,'recomputed_static_closure':actual,'matches_reported_counts':reported==actual,
            'source_files_outside_target_closure':sorted(m for p,m in modules if p==project and m not in allcl)})
    audit_path=ROOT/'data/semantic_audits.json'
    audits=json.loads(audit_path.read_text()) if audit_path.exists() else {}
    for s in catalog:
        for t in s['targets']:t.update(target_map.get(t['url'],{}))
        if s['published_statement'] in audits:
            s['independent_semantic_audit']=audits[s['published_statement']]['summary']
            s['audit_record']=audits[s['published_statement']]
        elif s['published_statement'] in ['AbcInequalityRationals','ExtendedRiemannHypothesis']:
            s['independent_semantic_audit']='Definitions and MIT Formal Conjectures bridge inspected; bridge not recompiled in this investigation.'
        elif s['published_statement'] in ['SkolemProblem','SkolemPositivity']:
            s['independent_semantic_audit']='Statement and selected proof chain inspected; see research_extensions.md for scope.'
    (ROOT/'data/statement_catalog.json').write_text(json.dumps(catalog,indent=2))
    (ROOT/'data/verification_closure_reconciliation.json').write_text(json.dumps(reports,indent=2))
    print(json.dumps({'statements':len(catalog),'projects':len(reports),'all_closures_match':all(r['matches_reported_counts'] for r in reports),
        'aggregate_closure':list(map(sum,zip(*(r['recomputed_static_closure'] for r in reports)))),
        'mismatches':[r['project'] for r in reports if not r['matches_reported_counts']]}))

if __name__=='__main__':main()
