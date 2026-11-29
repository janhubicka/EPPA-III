#!/usr/bin/env python3
"""Cross-check the proof-based shortcut before any order-36 merge."""
from collections import Counter,defaultdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from types import SimpleNamespace
import sys
import time
import networkx as nx

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import build_eppa_catalogue as C
import exact_triangular as T
import build_obstacles as O
from benchmarks.profile_complement_pairs import equal_orbits,marked_keys

# Both exact original source labellings of the formerly timed-out pair.
SPARSE="c~~~~~?gK`pF`N_noNz@_SIDGcYHCyDA|@_~KEE@OggcaQRGcSVGSKNb@`b?gSShCaQSkPGgpwWKKX_SIITSHCchf@_opeoIDDIl_WKKXn"
DENSE=r"c}reeRbtU[^?nogvqls\kmMa~?DEx{jYyMtkmM\BpvnKZvnTZvmRlzuNF]{BE|zfTZvlXMvnUb}Bvoz}Bvn?~}Bw\N~_|w`~zwOyf~n_{S"

def require(ok,msg):
    if not ok:
        raise ValueError(msg)

def model(m):
    pairs=list(combinations(range(m),2))
    H=nx.empty_graph(len(pairs))
    H.add_edges_from((u,v) for u,v in combinations(range(len(pairs)),2)
                     if set(pairs[u])&set(pairs[v]))
    return H

def independent_triangle_free(n):
    # Independent isomorphism deduplication: WL hashes are only buckets;
    # exact VF2 verifies all possible duplicates. No native canonicalizer.
    types=[nx.empty_graph(1)]
    for k in range(2,n+1):
        buckets=defaultdict(list)
        for F in types:
            for size in range(k):
                for S in combinations(range(k-1),size):
                    if any(F.has_edge(u,v) for u,v in combinations(S,2)):
                        continue
                    G=F.copy()
                    G.add_node(k-1)
                    G.add_edges_from((u,k-1) for u in S)
                    key=(G.number_of_edges(),tuple(sorted(dict(G.degree()).values())),
                         nx.weisfeiler_lehman_graph_hash(G))
                    if not any(nx.is_isomorphic(G,H) for H in buckets[key]):
                        buckets[key].append(G)
        types=[G for bucket in buckets.values() for G in bucket]
    return types

def independent_check():
    types=independent_triangle_free(9)
    require(len(types)==1897,"unexpected independent triangle-free count")
    require(set(T.canonical_codes(map(C.g6,types),C.index))==set(T.triangle_free_codes(9,C.index)),
            "triangle-free canonical lists differ")
    tf=[F for F in types if all(set(F[u])&set(F[v]) for u,v in nx.non_edges(F))]
    require(len(tf)==16,"unexpected maximal triangle-free count")
    extras=[nx.disjoint_union_all([nx.cycle_graph(3),nx.cycle_graph(6)]),
            nx.disjoint_union_all([nx.cycle_graph(3)]*3),
            nx.disjoint_union_all([nx.cycle_graph(3),nx.cycle_graph(5),nx.empty_graph(1)]),
            nx.disjoint_union_all([nx.cycle_graph(3),nx.cycle_graph(4),nx.path_graph(2)])]
    expected=T.canonical_codes(map(C.g6,tf+extras),C.index)
    require(expected==T.maximal_root_codes(9,C.index),"independent maximal root list disagrees")
    return Counter(F.number_of_edges() for F in tf+extras)

def main():
    start=time.monotonic()
    for m in (5,6,7):
        H=model(m)
        for G in (H,nx.complement(H)):
            s=C.g6(G)
            result=T.solve(G,C.index)
            require(result is not None,"failed recognition")
            direct=C.solve_connected(s,30,"eppa",family_shortcuts=False)
            require(direct["status"]=="complete" and equal_orbits(s,result["witnesses"],direct["witnesses"]),
                    f"generic solver disagreement on T({m})")
        G=H.copy()
        G.remove_edge(*next(iter(G.edges())))
        require(T.recognize(G) is None,"false recognition")
    counts=independent_check()
    H,J=C.read(SPARSE),C.read(DENSE)
    require(T.recognize(H)["root_order"]==T.recognize(J)["root_order"]==9,
            "failed to reconstruct actual host labels")
    require(not T.recognize(H)["complement"] and T.recognize(J)["complement"],"wrong orientations")
    groups=list(C.group_hosts(C.index([SPARSE,DENSE]),36))
    require(len(groups)==1,"original labels are not a complementary pair")
    entries=groups[0][1]
    args=SimpleNamespace(threshold=Fraction(0),timeout=30,solver="eppa",
                         skip_disconnected=False,family_shortcuts=True)
    rows=C.solve_group(entries,args)
    for row in rows:
        s=row["host_graph6"]
        direct=T.solve(C.read(s),C.index)["witnesses"]
        require(row["status"]=="complete" and row["method"]=="exact-triangular-line-graph" and
                len(row["witnesses"])==20 and
                Counter(len(w["selected_vertices"]) for w in row["witnesses"])==counts and
                equal_orbits(s,row["witnesses"],direct) and
                len(marked_keys(s,row["witnesses"]))==20,"hard-pair orbit check failed")
    # The structural publication route must agree with the generic
    # dual of maxima on smaller triangular hosts, including complements.
    for m in (5,6,7):
        for G in (model(m),nx.complement(model(m))):
            s=C.g6(G)
            row=dict(host_graph6=s,minimum_vertices=1,
                     generators=C.index([s])[0]["generators"],**T.solve(G,C.index))
            fast=O.run([row])[0]
            slow=O.run([row],structural=False)[0]
            O.cross_check([fast],[slow])
            require(Counter((len(o["selected_vertices"]),o["strict"]) for o in fast["obstacles"])==
                    Counter([(4,True)]+([(6,False)] if m>=7 else [])),
                    "wrong triangular obstacle types")
    for row in rows:
        result=O.run([row])[0]
        require(result["primitive"] and not result["homogeneous"] and
                Counter((len(o["selected_vertices"]),o["strict"]) for o in result["obstacles"])==
                Counter([(4,True),(6,False)]),"hard-pair obstacle check failed")
    print("TRIANGULAR_OBSTACLES_VERIFIED",dict(generic_comparisons=6,hard_pair_hosts=2),flush=True)
    print("TRIANGULAR_EXACT_VERIFIED",dict(orbits=20,sizes=dict(sorted(counts.items())),
          independent_triangle_free_types=1897,generic_comparisons=6,
          elapsed=round(time.monotonic()-start,3)),flush=True)

if __name__=="__main__":
    main()
