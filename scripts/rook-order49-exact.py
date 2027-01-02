"""Exact maximal EPPA selections of L(K_7,7); see rook-proof.md."""
from itertools import combinations, permutations
from functools import lru_cache

def read6(s):
    b=[ord(c)-63 for c in s]
    if b[0]<63: n=b[0];b=b[1:]
    else: n=(b[1]<<12)|(b[2]<<6)|b[3];b=b[4:]
    bits=((c>>i)&1 for c in b for i in range(5,-1,-1))
    A=[set() for _ in range(n)]
    for j in range(1,n):
        for i in range(j):
            if next(bits): A[i].add(j);A[j].add(i)
    return A

def code(A,S):
    S=sorted(S);n=len(S)
    out=[n] if n<63 else [63,(n>>12)&63,(n>>6)&63,n&63]
    acc=k=0
    for j,v in enumerate(S):
        for u in S[:j]:
            acc=(acc<<1)|(u in A[v]);k+=1
            if k==6:out.append(acc);acc=k=0
    if k:out.append(acc<<(6-k))
    return ''.join(chr(x+63) for x in out)

def recognize(s):
    A=read6(s);n=len(A)
    if n!=49 or any(len(x)!=12 for x in A):return None
    lines=set()
    for v in range(n):
        rem=set(A[v]);cs=[]
        while rem:
            u=min(rem);c={u};q=[u];rem.remove(u)
            while q:
                for w in A[q.pop()]&rem:
                    rem.remove(w);c.add(w);q.append(w)
            if len(c)!=6 or not all(c-{u} <= A[u] for u in c):return None
            cs.append(frozenset(c|{v}))
        if len(cs)!=2:return None
        lines.update(cs)
    if len(lines)!=14:return None
    lines=sorted(lines,key=lambda c:tuple(sorted(c)))
    p={0}|{i for i in range(1,14) if not lines[0]&lines[i]}
    q=set(range(14))-p
    if len(p)!=7 or len(q)!=7:return None
    if not all(bool(lines[i]&lines[j])==((i in p)!=(j in p)) for i in range(14) for j in range(i)):return None
    coords=[]
    for v in range(n):
        a=[i for i in sorted(p) if v in lines[i]];b=[i for i in sorted(q) if v in lines[i]]
        if len(a)!=1 or len(b)!=1:return None
        coords.append((sorted(p).index(a[0]),sorted(q).index(b[0])))
    if len(set(coords))!=49:return None
    if not all((j in A[i])==(coords[i][0]==coords[j][0] or coords[i][1]==coords[j][1]) for i in range(49) for j in range(i)):return None
    return A,coords

def good(r,n):
    adj=[0]*(2*n)
    for i,x in enumerate(r):
        for j in range(n):
            if x>>j&1:adj[i]|=1<<(n+j);adj[n+j]|=1<<i
    masks=[[],[]];same=opp=False
    for i,x in enumerate(adj):
        vs=[j for j in range(2*n) if x>>j&1]
        for u,v in combinations(vs,2):
            m=(1<<i)|(1<<u)|(1<<v);side=i//n
            for t in (0,1):
                for a in masks[t]:
                    if not a&m:
                        if t==side:same=True
                        else:opp=True
            if same and opp:return False
            masks[side].append(m)
    return True

def transpose(r):
    n=len(r)
    return tuple(sum(((r[i]>>j)&1)<<i for i in range(n)) for j in range(n))

def canonical(r):
    n=len(r);best=None
    for a in (tuple(r),transpose(r)):
        cols=transpose(a)
        for perm in permutations(range(n)):
            x=tuple(sorted(sum(((c>>old)&1)<<i for i,old in enumerate(perm)) for c in cols))
            if best is None or x<best:best=x
    return transpose(best)

def enumerate_maximal(n):
    # For each ordered row prefix, cells are columns indistinguishable by it.
    # Enumerate one representative of each subset orbit of the next row.
    found=set()
    def subsets(cells,k=0,mask=0,nxt=()):
        if k==len(cells):
            yield mask,nxt;return
        c=cells[k];v=0
        while True:
            yield from subsets(cells,k+1,mask|v,nxt+tuple(x for x in (c^v,v) if x))
            if v==c:break
            remaining=c&~v;v|=remaining&-remaining
    def visit(r,cells):
        if len(r)==n:
            if all(not good(r[:i]+(r[i]|(1<<j),)+r[i+1:],n)
                   for i in range(n) for j in range(n) if not r[i]>>j&1):
                found.add(canonical(r))
            return
        for mask,nxt in subsets(cells):
            if r and mask<r[-1]:continue
            t=r+(mask,)
            if good(t+(0,)*(n-len(t)),n):visit(t,nxt)
    visit((),((1<<n)-1,))
    return tuple(sorted(found))

@lru_cache(maxsize=1)
def roots():
    return enumerate_maximal(7)

def solve(code6):
    obj=recognize(code6)
    if obj is None:return None
    A,coords=obj;inverse={p:i for i,p in enumerate(coords)}
    rows=[]
    for r in roots():
        S=sorted(inverse[(i,j)] for i,x in enumerate(r) for j in range(7) if x>>j&1)
        rows.append(dict(selected_vertices=S,subgraph_graph6=code(A,S)))
    return dict(status="complete",method="exact-rook-line-graph",witnesses=rows)

if __name__=="__main__":
    import sys,json,zipfile,gzip
    z=zipfile.ZipFile(sys.argv[1]);g=json.loads(gzip.decompress(z.read("source-groups.jsonl.gz")))
    r=solve(g["rows"][0]["graph6"])
    assert r and len(r["witnesses"])==12
    print(json.dumps(r,separators=(",",":")))
