#!/usr/bin/env python3
"""Exhaustive independent marked-orbit regression and pinned source test."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path
import sys
if "--production" in sys.argv:
    # order44_indexed loads the frozen tester before the new reduction.
    import order44_indexed as W
    R=W.CDC
else:
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"eppa-tester"))
    import exact_clique_double_crown as R

HOST="k{eCKA@_C?o?_@_?O?K??_?E??C??K??A??@~~~w??????@^~~b^~~bn~~Lb~~rX^~xz@~~fkJ~{~WB~{~WD~x~k?^}^z?J~N~W?N{~|_@^f~z??^f~z??nN~|_?Br~~W?@X~~z??@f~~k??G~~~W???~~~W??C"
COMPLEMENT="k~~~~~~~~~~}~z~v~v~z~}~~v~~^~}~~}~~~_??C???N~~~O??MO??MC??JX??AuC??e{O?AZoO?GvwO?GvwC?GZ~@?AE~oC?_v~_OAB^}?OGE~~?OGE~~?CGB^~w@A?v~}?C_E~~{?Q?Z~~o?W?v~~w?W?v~~w"

def brute(b,comp):
    # Independent exact automorphism group of the small graph via all
    # coordinate permutations, side exchanges and independent fibre flips.
    # Pair orbits provide a necessary filter only; test all partial
    # isomorphisms on the survivors via explicit ordered-tuple orbits.
    n=4*b
    A=[[int(i!=j and ((((i//(2*b)==j//(2*b) and i//2%b==j//2%b) or (i//(2*b)!=j//(2*b) and i//2%b!=j//2%b)))!=comp)) for j in range(n)] for i in range(n)]
    gens=[]
    for i in range(2*b):
        p=list(range(n));p[2*i],p[2*i+1]=p[2*i+1],p[2*i];gens.append(p)
    for i in range(b-1):
        p=list(range(n))
        for s in range(2):
            for t in range(2):
                a=2*b*s+2*i+t;p[a],p[a+2]=p[a+2],p[a]
        gens.append(p)
    gens.append([(v+2*b)%n for v in range(n)])
    assert all(A[i][j]==A[g[i]][g[j]] for g in gens for i in range(n) for j in range(n))
    # Enumerate the entire small automorphism group independently using
    # the explicit permutations; verify all orbit-invariant pair conditions
    # on every subset. Then test EVERY partial isomorphism of each maximal
    # candidate orbit against explicit ambient permutations using bitsets.
    I=tuple(range(n));autos=[I];known={I}
    for p in autos:
        for g in gens:
            q=tuple(g[v] for v in p)
            if q not in known:known.add(q);autos.append(q)
    assert len(autos)==2*__import__('math').factorial(b)*2**(2*b)
    ids={}
    for i,j in combinations(range(n),2):
        k=(i,j)
        if k in ids:continue
        for p in autos:ids[tuple(sorted((p[i],p[j])))]=k
    good=set()
    for k in range(1,n+1):
        for V in combinations(range(n),k):
            m=sum(1<<v for v in V)
            if k>1 and any((m^(1<<v)) not in good for v in V):continue
            typ={}
            for i,j in combinations(V,2):
                a=A[i][j];x=ids[i,j]
                if a in typ and typ[a]!=x:break
                typ[a]=x
            else:good.add(m)
    maxima={m for m in good if not any((m|(1<<v)) in good for v in range(n) if not m>>v&1)}
    exact=R.solve(R.encode(A));assert exact is not None
    assert len(maxima)==exact["labelled_maxima"]
    unseen=set(maxima);orbits=[]
    while unseen:
        m=unseen.pop();q=[m]
        for u in q:
            for g in gens:
                v=sum(1<<g[i] for i in range(n) if u>>i&1)
                if v in unseen:unseen.remove(v);q.append(v)
        orbits.append(set(q))
    masks=[[0]*n for _ in range(n)]
    for k,p in enumerate(autos):
        for i,j in enumerate(p):masks[i][j]|=1<<k
    allmask=(1<<len(autos))-1
    for O in orbits:
        V=[i for i in range(n) if min(O)>>i&1]
        def check(k,domain,image,available,possible):
            if k==len(V):return
            x=V[k]
            check(k+1,domain,image,available,possible)
            for y in available:
                if all(A[x][u]==A[y][v] for u,v in zip(domain,image)):
                    extensions=possible&masks[x][y]
                    assert extensions,"partial isomorphism fails to extend"
                    check(k+1,domain+[x],image+[y],available-{y},extensions)
        check(0,[],[],set(V),allmask)
    elected=[sum(1<<v for v in w["selected_vertices"]) for w in exact["witnesses"]]
    assert all(sum(m in O for m in elected)==1 for O in orbits)
    assert len(elected)==len(orbits)
    print("CLIQUE_DOUBLE_CROWN_EXHAUSTIVE",b,comp,len(maxima),len(orbits),flush=True)

def production():
    import build_eppa_catalogue as C
    from benchmarks.profile_complement_pairs import marked_keys,equal_orbits
    import order44_indexed as W
    assert (HOST,COMPLEMENT)==(W.ORDER44_CLIQUE_CROWN_HOST,W.ORDER44_CLIQUE_CROWN_COMPLEMENT)
    for b in (3,4):
        A=R.model(b)
        for comp in (False,True):
            B=[[int(i!=j and not A[i][j]) for j in range(len(A))] for i in range(len(A))] if comp else A
            code=R.encode(B)
            direct=C.solve_connected(code,90,"eppa",Fraction(0),family_shortcuts=False)
            model=R.solve(code)
            assert direct["status"]=="complete"
            assert equal_orbits(code,direct["witnesses"],model["witnesses"])
    g=C.index([HOST,COMPLEMENT])
    assert [x["graph6"] for x in g]==[HOST,COMPLEMENT]
    rows=W.exact_clique_double_crown_group(g)
    assert all(r["status"]=="complete" and r["method"]=="exact-clique-double-crown" and r["computed_from"]==HOST for r in rows)
    assert all(Counter(len(w["selected_vertices"]) for w in r["witnesses"])==Counter({22:1,11:5,4:1}) for r in rows)
    print("ORDER44_CLIQUE_DOUBLE_CROWN_VERIFIED",flush=True)

if __name__=="__main__":
    for b in (3,4):
        for comp in (False,True):brute(b,comp)
    for code,comp in [(HOST,False),(COMPLEMENT,True)]:
        model=R.solve(code)
        assert model and model["crown_size"]==11 and model["complement"]==comp
        assert model["labelled_maxima"]==4190221
        assert Counter(len(w["selected_vertices"]) for w in model["witnesses"])==Counter({22:1,11:5,4:1})
        A=R.decode(code);i,j=next((i,j) for i in range(44) for j in range(i) if A[i][j]);A[i][j]=A[j][i]=0
        assert R.solve(R.encode(A)) is None
    if "--production" in sys.argv:production()
