#!/usr/bin/env python3
"""Independent exhaustive maximal marked-orbit and partial-map regression."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path
import random
import sys

if "--production" in sys.argv:
    import order44_indexed as W
    R = W.MC
else:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"eppa-tester"))
    import exact_matched_cocktail as R

HOST="ktm||}~n|~v~n}n|v||}~nn}|~|v~|n~}n~~f~~w???K??@S??BQ??Bg_?@yC??^OO?B|?_?Ny?_?^y?O?^|?C?N~O?_B~q?A?^|g?C@~nO?CB}~O?AB|~g??`|~y??C]~~O??Rn~|???l~~y???v~~x~~~o???"
COMPLEMENT="k~rMEF?oM?W@o?o?w?E?@o?B??M??E??F???o??K???D~~~M~~}Nn~}F|~~@~v~oN~n}?~~nw@~~vo@~~|o?~~~g?N~~u?H~~zoAF~}~?ON~v}@?N~^}A?F}~~A?@}~~p??N^~}O??v~~y???~~~w??A???^~~{"


def brute(b, comp):
    n = 4*b
    # Independent direct definition of adjacency and all coordinate maps.
    A = [[int(i != j and (((i//(2*b)==j//(2*b) and i//2%b!=j//2%b)
             or (i//(2*b)!=j//(2*b) and i%(2*b)==j%(2*b))) != comp))
          for j in range(n)] for i in range(n)]
    G = []
    for pi in permutations(range(b)):
        for f in product(range(2), repeat=b):
            for swap in range(2):
                G.append(tuple(2*b*((i//(2*b))^swap)+2*pi[i//2%b]+((i%2)^f[i//2%b])
                               for i in range(n)))
    assert all(A[i][j]==A[g[i]][g[j]] for g in G for i in range(n) for j in range(n))
    pair_orbit = {}
    for i,j in combinations(range(n),2):
        if (i,j) not in pair_orbit:
            for g in G:
                pair_orbit[tuple(sorted((g[i],g[j])))]=(i,j)
    # All possible sets satisfying the necessary pair-orbit condition.
    candidates = set()
    for k in range(1,n+1):
        for V in combinations(range(n), k):
            mask = sum(1<<v for v in V)
            if k>1 and any(mask^(1<<v) not in candidates for v in V):
                continue
            if all(len({pair_orbit[i,j] for i,j in combinations(V,2) if A[i][j]==e})<=1
                   for e in (0,1)):
                candidates.add(mask)
    maxima={m for m in candidates if not any((m|(1<<v)) in candidates
                                          for v in range(n) if not m>>v&1)}
    model = R.solve(R.encode(A))
    assert model is not None and len(maxima)==model["labelled_maxima"]
    unseen=set(maxima)
    orbits=[]
    while unseen:
        m=min(unseen)
        U=[v for v in range(n) if m>>v&1]
        O={sum(1<<g[v] for v in U) for g in G}
        assert O<=unseen
        unseen-=O
        orbits.append(O)
        # Independently check all partial isomorphisms on an actual maximal
        # candidate using explicit full group, not model's extension rule.
        for k in range(1,len(U)+1):
            for D in combinations(U,k):
                extend={tuple(g[x] for x in D) for g in G}
                sig=tuple(A[i][j] for i,j in combinations(D,2))
                for image in permutations(U,k):
                    if tuple(A[image[i]][image[j]] for i,j in combinations(range(k),2))==sig:
                        assert image in extend, (b,comp,D,image)
    selected=[sum(1<<v for v in w["selected_vertices"]) for w in model["witnesses"]]
    assert len(selected)==len(orbits) and all(sum(x in O for x in selected)==1 for O in orbits)
    assert all(R.encode(A,w["selected_vertices"])==w["subgraph_graph6"] for w in model["witnesses"])
    print("MATCHED_COCKTAIL_EXHAUSTIVE",b,comp,len(maxima),len(orbits),flush=True)


def source():
    for code,comp in [(HOST,False),(COMPLEMENT,True)]:
        r=R.solve(code)
        assert r and r["block_count"]==11 and r["complement"]==comp
        assert r["labelled_maxima"]==4190254
        assert Counter(len(w["selected_vertices"]) for w in r["witnesses"])==Counter({22:1,11:5,2:2})
        A=R.decode(code)
        p=list(range(44))
        random.Random(137).shuffle(p)
        B=[[A[p[i]][p[j]] for j in range(44)] for i in range(44)]
        assert R.solve(R.encode(B))["labelled_maxima"]==4190254
        B[0][1]=B[1][0]=1-B[0][1]
        assert R.solve(R.encode(B)) is None


def production():
    import build_eppa_catalogue as C
    from benchmarks.profile_complement_pairs import marked_keys,equal_orbits
    assert (HOST,COMPLEMENT)==(W.ORDER44_MATCHED_COCKTAIL_HOST,W.ORDER44_MATCHED_COCKTAIL_COMPLEMENT)
    for b in (3,4):
        A=R.model(b)
        for comp in (False,True):
            B=[[int(i!=j and (bool(A[i][j]) != comp)) for j in range(len(A))] for i in range(len(A))]
            code=R.encode(B)
            exact=C.solve_connected(code,90,"eppa",Fraction(0),family_shortcuts=False)
            model=R.solve(code)
            assert exact["status"]=="complete" and equal_orbits(code,exact["witnesses"],model["witnesses"])
    g=C.index([HOST,COMPLEMENT])
    assert [x["graph6"] for x in g]==[HOST,COMPLEMENT]
    rows=W.exact_matched_cocktail_group(g)
    assert all(r["status"]=="complete" and r["method"]=="exact-matched-cocktail" and r["computed_from"]==HOST for r in rows)
    assert all(Counter(len(w["selected_vertices"]) for w in r["witnesses"])==Counter({22:1,11:5,2:2}) for r in rows)
    print("ORDER44_MATCHED_COCKTAIL_VERIFIED",flush=True)


if __name__=="__main__":
    for b in (3,4):
        for comp in (False,True):
            brute(b,comp)
    source()
    if "--production" in sys.argv:
        production()
