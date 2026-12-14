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
    R=W.DC
else:
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"eppa-tester"))
    import exact_double_crown as R

HOST="ksaCCA?_C?O?_?_?O?C??_?A??C??C??A??????????N~~r^~~e^~}]N~~NB~~No^~x}@~}^wB~{~oB~r~o@~x~w?^x~}?B~N~o?Nr~~??^f~}??]^~}??NN~~??BN~~o??X~~}???^~~w???~~~o??B~~~????"
COMPLEMENT="k~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~}???W??@G??FG??Fa??Dw_?@^A??R{G?@NwG?C^wG?C^{A?CN~?_@B~wA?O^~_G@@~~?GCB~~?GCB~~_AC@~~w?`?^~~?B?B~~{?K?N~~w?E?^~~w?E?^~~{"

def brute(b,comp):
    # Independent exact automorphism group of the small graph via all
    # coordinate permutations, side exchanges and independent fibre flips.
    # Pair orbits provide a necessary filter only; test all partial
    # isomorphisms on the survivors via explicit ordered-tuple orbits.
    n=4*b
    A=[[int(i!=j and ((i//(2*b)!=j//(2*b) and i//2%b!=j//2%b)!=comp)) for j in range(n)] for i in range(n)]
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
    # Build explicit ordered-tuple orbits from the proven full ambient
    # automorphism generators; test each induced partial isomorphism.
    tables={}
    def table(k):
        if k in tables:return tables[k]
        unseen=set(permutations(range(n),k));ids={};i=0
        while unseen:
            t=unseen.pop();q=[t];ids[t]=i
            for u in q:
                for g in gens:
                    v=tuple(g[x] for x in u)
                    if v in unseen:unseen.remove(v);ids[v]=i;q.append(v)
            i+=1
        tables[k]=ids;return ids
    p=table(2)
    good=set()
    for k in range(1,n+1):
        # Downward closure means only sets whose immediate subsets
        # already passed can be EPPA. This is exact, not speculative.
        for V in combinations(range(n),k):
            m=sum(1<<v for v in V)
            if k>1 and any((m^(1<<v)) not in good for v in V):continue
            if k>1:
                c={}
                for i,j in combinations(V,2):
                    if A[i][j] in c and c[A[i][j]]!=p[i,j]:break
                    c[A[i][j]]=p[i,j]
                if any(c.get(A[i][j])!=p[i,j] for i,j in combinations(V,2)):continue
            ok=True
            for l in range(1,k+1):
                ids=table(l);seen={}
                for t in permutations(V,l):
                    code=tuple(A[t[i]][t[j]] for j in range(l) for i in range(j))
                    x=ids[t]
                    if code in seen and seen[code]!=x:ok=False;break
                    seen[code]=x
                if not ok:break
            if ok:good.add(m)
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
    elected=[sum(1<<v for v in w["selected_vertices"]) for w in exact["witnesses"]]
    assert all(sum(m in O for m in elected)==1 for O in orbits)
    assert len(elected)==len(orbits)
    print("DOUBLE_CROWN_EXHAUSTIVE",b,comp,len(maxima),len(orbits),flush=True)

def production():
    import build_eppa_catalogue as C
    from benchmarks.profile_complement_pairs import marked_keys,equal_orbits
    import order44_indexed as W
    assert (HOST,COMPLEMENT)==(W.ORDER44_CROWN_HOST,W.ORDER44_CROWN_COMPLEMENT)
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
    rows=W.exact_double_crown_group(g)
    assert all(r["status"]=="complete" and r["method"]=="exact-double-crown" and r["computed_from"]==HOST for r in rows)
    assert all(Counter(len(w["selected_vertices"]) for w in r["witnesses"])==Counter({11:6,4:1,2:1}) for r in rows)
    print("ORDER44_DOUBLE_CROWN_VERIFIED",flush=True)

if __name__=="__main__":
    for b in (3,4):
        for comp in (False,True):brute(b,comp)
    for code,comp in [(HOST,False),(COMPLEMENT,True)]:
        model=R.solve(code)
        assert model and model["crown_size"]==11 and model["complement"]==comp
        assert model["labelled_maxima"]==4194458
        assert Counter(len(w["selected_vertices"]) for w in model["witnesses"])==Counter({11:6,4:1,2:1})
        A=R.decode(code);i,j=next((i,j) for i in range(44) for j in range(i) if A[i][j]);A[i][j]=A[j][i]=0
        assert R.solve(R.encode(A)) is None
    if "--production" in sys.argv:production()
