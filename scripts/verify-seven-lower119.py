"""Verify the finite parts of the exact 119 lower bound for F~r??.

Run: python scripts/verify-seven-lower119.py /path/to/gps1.g
The only external input is the pinned PrimGrp catalogue file.
This complements, rather than replaces, the structural proof in
notes/eppa-seven-exact119.md and the exclusions through order 107.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from pathlib import Path
import ast, hashlib, re, sys

def es(n):
    return [(i,j) for j in range(1,n) for i in range(j)]

def graph6(s):
    n=ord(s[0])-63
    A=[0]*n
    for k,(i,j) in enumerate(es(n)):
        if (ord(s[1+k//6])-63)>>(5-k%6)&1:
            A[i]|=1<<j
            A[j]|=1<<i
    return A

A=graph6('F~r??')
def verts(u):
    return [i for i in range(7) if u>>i&1]
def canon(B):
    n=len(B)
    return min(sum(((B[p[i]]>>p[j])&1)<<k for k,(i,j) in enumerate(es(n)))
               for p in permutations(range(n)))
def ind(u, complement=False):
    v=verts(u)
    return [sum((((A[i]>>j)&1)^int(complement and i!=j))<<k for k,j in enumerate(v)) for i in v]
def typ(u):
    return (u.bit_count(),canon(ind(u)))

# Degree certificate: I(U) is the common-neighbour count.
assert canon(ind(62))==canon(graph6('D{_'))
assert canon(ind(63,True))==canon(graph6('E}??'))
assert all(A[i]&65==1 for i in range(1,6))
E=[[65,20,1],[96,20,-1],[67,28,2],[69,28,2],[81,28,10],[30,29,14],[100,52,1],[112,52,1],[54,53,2],[92,60,14],[62,61,-46],[75,71,8],[77,71,3],[83,71,-2],[99,71,-4],[101,85,8],[105,85,11],[106,85,1],[91,87,-8],[103,87,7],[107,87,-7],[115,87,4],[94,93,-14],[109,93,-14],[110,93,-1],[111,95,-1],[120,116,-1],[118,117,-2],[121,117,-10],[123,119,6],[126,125,36]]
assert all(typ(u)==typ(v) for u,v,k in E)
l=Counter(A)
extra=0
for t in range(128):
    c=11*(t&65==1)+sum(k*((t&u==u)-(t&v==v)) for u,v,k in E)
    r=11*(t&1)-c
    assert r>=0
    extra+=r*l[t]
assert 11*27+extra==357
print('Degree certificate: 11*d >= 357, hence d >= 33; complementary degree >= 56.')

# The kernel of any affine binary representation must be closed
# under isomorphism of its supporting induced subgraphs.
even=[x for x in range(128) if x.bit_count()%2==0]
classes=defaultdict(set)
for x in even:
    if x: classes[typ(x)].add(x)
spaces=[frozenset({0})]
seen=set(spaces)
for K in spaces:
    for x in even:
        if x not in K:
            S=K|{x^y for y in K}
            if S not in seen:
                seen.add(S)
                spaces.append(S)
valid=[K for K in spaces if all(x.bit_count()!=2 and (not x or classes[typ(x)]<=K) for x in K)]
assert {tuple(sorted(K)) for K in valid}=={(0,),(0,15),(0,63)}
print('All affine binary dependence kernels:',sorted(tuple(sorted(K)) for K in valid))

def triple(t):
    return sum((A[i]>>j)&1 for i,j in combinations(t,2))

# Invariant symplectic triple values satisfy the four-point identity.
fs=[f for f in product(range(2),repeat=4)
    if all(sum(f[triple(t)] for t in combinations(u,3))%2==0 for u in combinations(range(7),4))]
assert fs==[(0,0,0,0),(0,1,0,1),(1,0,1,0),(1,1,1,1)]
for f,r in zip(fs,[0,4,2,6]):
    B=[sum(f[triple((0,i,j))]<<j for j in range(1,7) if i!=j) for i in range(1,7)]
    rad={x for x in even if all((x&b).bit_count()%2==0 for b in B)}
    assert len(rad)==2**(6-r)
    good=[]
    for K in valid:
        if not K<=rad:continue
        if any(sum(f[triple((0,i,j))] for i,j in combinations(range(1,7),2)
                   if x>>i&1 and x>>j&1)%2 for x in K):continue
        d=6-(len(K).bit_length()-1)
        if 2*d-r<=6:good.append(K)
    assert good==([frozenset({0})] if r==6 else [])
# In the sole remaining case the form has 28 singular vectors,
# whereas the degree-36 action consists of plus-type quadratic forms.
assert sum(x.bit_count()*(x.bit_count()-1)//2%2==0 for x in range(64))==28

# In a projective representation collinearity of triples is invariant.
# Two collinear triples sharing two points lie on the same line.
valid_masks=[]
for mask in range(16):
    lines=[set(t) for t in combinations(range(7),3) if mask>>triple(t)&1]
    changed=True
    while changed:
        changed=False
        for i in range(len(lines)):
            j=next((j for j in range(i+1,len(lines)) if len(lines[i]&lines[j])>=2),None)
            if j is not None:
                lines[i]|=lines.pop(j)
                changed=True
                break
    if all(mask>>triple(t)&1 for L in lines for t in combinations(L,3)):
        valid_masks.append(mask)
assert valid_masks==[0,15]
print('Projective and symplectic quotient checks passed.')

# Pinned primitive-group catalogue.
raw=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(raw).hexdigest()=="4cb4d4e71f7949c267f06e97dacfbab3164888b69e770551adfc85fc64c5647d"
source=raw.decode()
def rows(n):
    return [x.strip().removesuffix(',') for x in re.search(r'PRIMGRP\['+str(n)+r'\]:=\[([\s\S]*?)\n\];',source)[1].strip().splitlines() if x.strip()]
AS=['["Alt"]','["Sym"]']
def proj(q):
    return [f'["PSL",2,{q}]',f'["PGL",2,{q}]']+AS
def tail(n):
    return rows(n)[-2:]==AS
def prime(n):
    return tail(n) and all(s.startswith('["Prime",') for s in rows(n)[:-2])
def sd(s):
    pairs=ast.literal_eval(re.search(r',(\[\[\d+,\d+\](?:,\[\d+,\d+\])*\]),\d+,',s)[1])
    return sorted(d for d,m in pairs for _ in range(m))
for n in [108,110,114,14,18,38,6]:
    assert rows(n)==proj(n-1)
for n in [111,115,116,118,39,58]:
    assert rows(n)==AS
for n in [19,29,37,59,109,113]:
    assert prime(n)
assert len(rows(112))==10 and tail(112) and all(sd(s)==[30,81] for s in rows(112)[:-2])
assert len(rows(117))==5 and tail(117) and sd(rows(117)[0])==[12,16,16,24,48]
assert all(sd(s)==[36,80] for s in rows(117)[1:3])
assert len(rows(36))==22 and tail(36)
assert '"PSp(6, 2)"' in rows(36)[9] and sd(rows(36)[9])==[35]
assert all(i==9 or s.startswith('["sets",') or max(sd(s))<=25 for i,s in enumerate(rows(36)[:-2]))
assert len(rows(27))==15 and tail(27) and all('Z(3)^0*' in s for s in rows(27)[:11])
assert all(sd(s)==[10,16] for s in rows(27)[11:13])
assert len(rows(28))==14 and tail(28)
assert all(s.startswith('["sets",') or re.fullmatch(r'\["P(?:SL|GL|SigmaL|GammaL)",2,27\]',s)
           or sd(s)==[27] or max(sd(s))<=15 for s in rows(28)[:-2])
assert len(rows(16))==22 and tail(16) and all('Z(2)^0*' in s for s in rows(16)[:20])
assert [i+1 for i,s in enumerate(rows(16)[:20]) if int(s.split(',')[1])%11520==0]==[11,16]
assert '2^4.PSL(4, 2)' in rows(16)[10] and '2^4.S(6)' in rows(16)[15]
assert len(rows(57))==5 and tail(57) and sd(rows(57)[0])==[6,20,30]
assert rows(57)[1:3]==['["PSL",3,7]','["PGL",3,7]']
assert len(rows(12))==6 and tail(12) and rows(12)[2:]==proj(11)
assert ',"M(11)"' in rows(12)[0] and ',"M(12)"' in rows(12)[1]
assert len(rows(22))==4 and tail(22) and ',"M(22)"' in rows(22)[0] and ',"M(22):2"' in rows(22)[1]
assert len(rows(23))==7 and tail(23) and all(s.startswith('["Prime",') for s in rows(23)[:4])
assert ',"M(23)"' in rows(23)[4]
assert len(rows(8))==7 and rows(8)[3:]==proj(7) and all('Z(2)^0*' in s for s in rows(8)[:3])
assert len(rows(9))==11 and rows(9)[7:]==['["PSL",2,8]','["PGammaL",2,8]']+AS
assert all('Z(3)^0*' in s for s in rows(9)[:7])
assert len(rows(13))==9 and rows(13)[6:]==['["PSL",3,3]']+AS
assert all(s.startswith('["Prime",') for s in rows(13)[:6])
print('All catalogue shape checks passed.')

# Independent exact primitive screen at order 117.
# Parse the two explicit permutation-generator lists, construct every
# ordered-pair orbital, and exhaust rooted embeddings using common
# neighbour counts. Only the degree-36 orbital can be the edge orbital.
n=117
def gens(s):
    ans=[]
    for g in re.split(r'(?<=\)),(?=\()',s[s.rfind(',[')+2:-2]):
        p=list(range(n))
        for c in re.findall(r'\(([^()]*)\)',g):
            a=[int(x)-1 for x in c.split(',')]
            for x,y in zip(a,a[1:]+a[:1]):p[x]=y
        assert sorted(p)==list(range(n))
        ans.append(p)
    return ans
def orbitals(G):
    todo=set(range(n*n))
    result=[]
    while todo:
        v=min(todo)
        todo.remove(v)
        q=[v]
        B=[0]*n
        for x in q:
            i,j=divmod(x,n)
            B[i]|=1<<j
            for g in G:
                y=g[i]*n+g[j]
                if y in todo:
                    todo.remove(y)
                    q.append(y)
        result.append(B)
    return result
order=[0,1,6,2,3,4,5]
T=[sum(((A[i]>>j)&1)<<k for k,j in enumerate(order)) for i in order]
types={}
for m in range(1,128):
    v=verts(m)
    types[m]=(len(v),canon([sum(((T[i]>>j)&1)<<k for k,j in enumerate(v)) for i in v]))
def screen(B):
    full=(1<<n)-1
    selected=[]
    inter=[0]*128
    inter[0]=full
    values={}
    nodes=[0]*8
    def rec(d,used):
        nodes[d]+=1
        if d==7:
            raise AssertionError(('surviving placement',selected))
        candidates=full^used
        for i,v in enumerate(selected):
            candidates&=B[v] if T[i]>>d&1 else full^B[v]
        # The group is transitive on the ordered edge orbital.
        if d==0:candidates&=1
        if d==1:candidates&=-candidates
        while candidates:
            bit=candidates&-candidates
            candidates^=bit
            v=bit.bit_length()-1
            added=[]
            ok=True
            a=1<<d
            for m in range(a,2*a):
                inter[m]=inter[m^a]&B[v]
                c=inter[m].bit_count()
                key=types[m]
                if key not in values:
                    values[key]=c
                    added.append(key)
                elif values[key]!=c:
                    ok=False
                    break
            if ok:
                selected.append(v)
                rec(d+1,used|bit)
                selected.pop()
            for key in added:del values[key]
    rec(0,0)
    return nodes
for i in [1,2]:
    O=orbitals(gens(rows(117)[i]))
    assert sorted(B[0].bit_count() for B in O)==[1,36,80]
    B=next(B for B in O if B[0].bit_count()==36)
    assert all(B[u].bit_count()==36 and not B[u]>>u&1 for u in range(n))
    assert all((B[u]>>v&1)==(B[v]>>u&1) for u,v in combinations(range(n),2))
    nodes=screen(B)
    assert nodes==[1,1,1,60,720,3600,4320,0]
    print('Primitive degree 117 entry',i+1,'nodes',nodes)
print('All finite checks for the exclusions 108--118 passed.')
