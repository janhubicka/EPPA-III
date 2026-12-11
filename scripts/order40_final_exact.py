#!/usr/bin/env python3
"""Bounded exact recovery of the two pinned order-40 timeout pairs.

The proof and full adjacency recognizers are in the unchanged frozen
eppa-tester/benchmarks/exact-double-families.md and exact_double_families.py.
This wrapper independently enumerates the pair-invariant upper bound on
both original labels; it does not infer EPPA from pair invariants alone.
"""
import json,sys
from collections import Counter
from itertools import combinations
import networkx as nx
import build_eppa_catalogue as C
import exact_double_families as E
from extend_order import pending_rows
from benchmarks.profile_complement_pairs import equal_orbits,marked_keys

CASES=[
  {
    "shard": 194,
    "hosts": [
      "gtm||}~n|~v}nznvvv|z~m~}v~|^~{~~{???W??I_?@h??FP??NO_?NgG?Fy@?@~OC?N|?G?~y?G@~q?C@~l?@?~nO?GNvy??`|~g?@Fn~O?@M~~O??l~~g??L~~x~~~???",
      "g~rMEF?oM?W@o?o?w?E?@o?B??M??E??E???J~~xv~~Fv~{Nz~wN}~wF~v{@~~^?N~}w?~~}_@~~z?H~~n?O~~^_ON~^wG@~n~A?Fz~{O?N^~x??L~~y??B~~}??A??@~~~"
    ],
    "family": "cocktail-prism",
    "count": 1046570
  },
  {
    "shard": 275,
    "hosts": [
      "g{eCKA@_C?o?_@_?O?K??_?E??C??N~~{??????J~~pn~~F^~xk^~xkn~ruB~{|`^}^k@~x}oJ~N|_B~N|_D}^}o?^f~k?Jr~|_?NN~u?@X~~k??X~~k??b~~u???~~|_?@",
      "g~~~~~~~~~^z~n~^~^~n~z~~^~|~~{??A???^~~y??FG??[G?@ZG?@ZA?@Lw_?R]A?CZ{G?PnoG@B^wG@B^wA@@n~?_OZ~oACB^~_GOL~}?H?Z~~?H?Z~~?B?L~~w?oB^~}"
    ],
    "family": "clique-blown-crown",
    "count": 1046540
  }
]
# All source labels are checked, never just the graph's numerical parameters.
BY_HOST={x["hosts"][0]:x for x in CASES}
def require(ok,msg):
    if not ok:raise ValueError(msg)
def bits(x):
    while x:
        v=x&-x;x-=v;yield v.bit_length()-1

def independent_maxima(H,model):
    """Enumerate maximal cliques for each necessary pair-type choice.
    Prove every such clique is contained in a described maximum, and
    collect all the described maxima encountered. The model theorem
    supplies positivity; the independent enumeration supplies the bound.
    """
    n=len(H);require(n==40 and set(H)==set(range(n)),"wrong audit host")
    A=[sum(1<<v for v in H[u]) for u in range(n)]
    types={}
    for i,j in combinations(range(n),2):
        key=((A[i]>>j)&1,(A[i]&A[j]).bit_count())
        adj=types.setdefault(key,[0]*n);adj[i]|=1<<j;adj[j]|=1<<i
    pairs=model["pairs"];family=model["family"]
    sides=[sum(1<<v for pair in pairs for v in pair[s]) for s in (0,1)]
    blocks=[sum(1<<v for F in P for v in F) for P in pairs]
    maxima=set();full=(1<<n)-1
    def classify(S):
        if any(S&side==S for side in sides):
            return S in sides
        if any(S&b==S for b in blocks):
            if family=="cocktail-prism":
                require(S.bit_count()==2,"invalid mixed prism block")
                return True
            return S in blocks
        require(all((S&b).bit_count()<=1 for b in blocks),"unexplained maximal clique")
        return S.bit_count()==len(blocks)
    def visit(R,P,X,B):
        if not P:
            if not X and classify(R):maxima.add(R)
            return
        u=max(bits(P|X),key=lambda v:(B[v]&P).bit_count())
        todo=P&~B[u]
        while todo:
            v=todo&-todo;todo-=v;i=v.bit_length()-1
            visit(R|v,P&B[i],X&B[i],B)
            P-=v;X|=v
    for (e,x),G in types.items():
        if not e:continue
        for (f,y),K in types.items():
            if f:continue
            visit(0,full,0,[a|b for a,b in zip(G,K)])
    # Independently verify no representative admits even a necessary
    # one-vertex extension under any pair-type choice.
    for S in model["selections"]:
        mask=sum(1<<v for v in S)
        require(mask in maxima,"representative absent from upper bound")
        for (e,x),G in types.items():
            if not e:continue
            for (f,y),K in types.items():
                if f:continue
                B=[a|b for a,b in zip(G,K)]
                if not all((mask&~(1<<v))&~B[v]==0 for v in S):continue
                common=full^mask
                for v in S:common &= B[v]
                require(not common,"representative not maximal in pair upper bound")
    return maxima

def regression(family):
    m=3;n=4*m;G=nx.Graph();G.add_nodes_from(range(n))
    for u,v in combinations(G,2):
        s,i,j=u//(2*m),(u//2)%m,u%2
        t,k,l=v//(2*m),(v//2)%m,v%2
        want=((i!=k) if s==t else (i,j)==(k,l)) if family=="cocktail-prism" else ((s==t and i==k) or (s!=t and i!=k))
        if want:G.add_edge(u,v)
    for H in (G,nx.complement(G)):
        code=C.g6(H);r=E.solve(H,audit=True)
        require(r is not None and r["method"]=="exact-"+family,"small structural regression")
        direct=C.solve_connected(code,10,"eppa",family_shortcuts=False)
        require(direct["status"]=="complete" and equal_orbits(code,r["witnesses"],direct["witnesses"]),"small generic orbit mismatch")
    G.remove_edge(*next(iter(G.edges())))
    require(E.solve(G) is None,"near miss accepted")

def recover(group):
    rep=group[0]["graph6"];case=BY_HOST.get(rep)
    require(case is not None and [x["graph6"] for x in group]==case["hosts"],"unrecognized source pair")
    family=case["family"];regression(family)
    results=[]
    for x in group:
        code=x["graph6"];H=C.read(code);r=E.solve(H)
        require(r is not None and r["method"]=="exact-"+family,"full recognition failed")
        model=r["recognition"]
        require(len(model["pairs"])==10 and all(len(F)==2 for p in model["pairs"] for F in p),"wrong family dimensions")
        actual=independent_maxima(H,model)
        require(len(actual)==case["count"],"independent upper-bound count mismatch")
        expected=E.maximal_masks(model)
        require(actual==expected,"labelled upper-bound mismatch")
        del actual,expected
        sizes=Counter(len(w["selected_vertices"]) for w in r["witnesses"])
        require(sizes==({20:1,10:5,2:2} if family=="cocktail-prism" else {20:1,10:5,4:1}),"unexpected orbit sizes")
        keys=marked_keys(code,r["witnesses"])
        require(len(keys)==len(r["witnesses"]) and all(v==1 for v in keys.values()),"duplicate marked-host orbits")
        results.append(r)
    rows=pending_rows(group,"complete")
    for x,r,direct in zip(group,rows,results):
        r["method"]=results[0]["method"]
        r["witnesses"]=sorted(C.transport(group[0],x,results[0]["witnesses"]),key=lambda w:(-len(w["selected_vertices"]),w["selected_vertices"]))
        require(equal_orbits(x["graph6"],r["witnesses"],direct["witnesses"]),"complement transport mismatch")
        require(all(C.induced(C.read(x["graph6"]),w["selected_vertices"])==w["subgraph_graph6"] for w in r["witnesses"]),"induced graph mismatch")
    print("ORDER40_EXACT_DOUBLE_FAMILY_VERIFIED",case["shard"],family,case["count"],file=sys.stderr,flush=True)
    return rows
if __name__=="__main__":
    print(json.dumps(recover(json.load(sys.stdin)),separators=(",",":")))
