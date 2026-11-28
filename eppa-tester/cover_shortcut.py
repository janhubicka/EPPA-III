"""Constructive uniform clique-cover shortcut: existence, NOT enumeration."""
import networkx as nx
import classify_eppa_witness as cew

def find_cover_certificate(H):
    n = len(H)
    if n < 2 or n%2:
        return None
    half = n//2
    if cew.equal_clique_parameters(H) or cew.equal_clique_parameters(nx.complement(H)):
        return None # exact homogeneous-cluster fast path in the solver
    for complement in (False,True):
        A = nx.complement(H) if complement else H
        degrees = set(dict(A.degree()).values())
        if len(degrees) != 1:
            continue
        degree = next(iter(degrees))
        for s in range(1,half+1):
            if half%s:
                continue
            t = half//s
            counts = {"0":0,"1":t,"M":1,"Mbar":t-1}
            for X,Y in cew.generalised_cover_specs():
                if degree != t-1+counts[X]+(s-1)*counts[Y]:
                    continue
                model = cew.generalised_cover_model(s,t,X,Y)
                matcher = nx.algorithms.isomorphism.GraphMatcher(model,A)
                if not matcher.is_isomorphic():
                    continue
                S = sorted(matcher.mapping[v] for v in range(half))
                # Explicit simultaneous block/per-coordinate permutations extend
                # every partial automorphism of the selected s K_t to the host.
                # Rebuild on sorted vertex labels to preserve the embedding.
                B = nx.Graph()
                B.add_nodes_from(S)
                B.add_edges_from((u,v) for u,v in H.edges if u in S and v in S)
                return {"selected_vertices":S,"subgraph_graph6":cew.graph6(B),
                        "cover":{"s":s,"t":t,"X":X,"Y":Y,"complement":complement,
                                 "model_to_host":[matcher.mapping[v] for v in range(n)]}}
    return None
