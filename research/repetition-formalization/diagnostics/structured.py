exec(open('/workspace/scratch/ec5bde2533fa/audit-tensor/probe/probe.py').read().split('start=time.time();')[0])

def parity(p): return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
rows=[]
for m,d in [(3,3),(4,4)]:
    T=np.zeros((d,)*m,dtype=complex)
    for p in itertools.permutations(range(d)): T[p]=parity(p)
    T/=np.linalg.norm(T)
    b1,xs=optimize(T,starts=30)
    b2,ys=optimize(tensor_group(T,T),starts=15,seed=[np.kron(X,X) for X in xs])
    row=dict(kind='determinant',m=m,d=d,b1=b1,b2=b2,ratio=b2/b1**2,identity=d**(-m/2))
    rows.append(row); print(row,flush=True)
for m in [5,6,7]:
    inds=np.array(list(itertools.product([0,1],repeat=m)))
    T=(-1.0)**np.sum(inds*np.roll(inds,-1,axis=1),axis=1)
    T=T.reshape((2,)*m)/np.linalg.norm(T)
    b1,xs=optimize(T,starts=40)
    b2,ys=optimize(tensor_group(T,T),starts=15,seed=[np.kron(X,X) for X in xs])
    row=dict(kind='cycle_graph',m=m,d=2,b1=b1,b2=b2,ratio=b2/b1**2,identity=2**(-m/2))
    rows.append(row); print(row,flush=True)
with open('/workspace/scratch/ec5bde2533fa/audit-tensor/probe/structured-results.json','w') as f: json.dump(rows,f,indent=2)
