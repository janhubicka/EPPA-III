"""Exact maximal EPPA selections of T(m)=L(K_m), or its complement.

The structural proof is in benchmarks/exact-triangular.md. The recognition
checks every adjacency. Enumeration is deliberately bounded to 5 <= m <= 9.
No generic solver, group expansion, or conjectural pruning is used here.
"""
from functools import lru_cache
from itertools import combinations
import networkx as nx

def code(H):
    return nx.to_graph6_bytes(H,header=False).decode("ascii").strip()

def graph(s):
    return nx.from_graph6_bytes(s.encode("ascii"))

def recognize(H):
    n=len(H)
    m=next((m for m in range(5,10) if m*(m-1)//2==n),None)
    if m is None or set(H)!=set(range(n)) or H.is_directed() or H.is_multigraph() or nx.number_of_selfloops(H):
        return None
    degrees=set(dict(H.degree()).values())
    for comp in (False,True):
        if degrees!={n-1-2*(m-2) if comp else 2*(m-2)}:
            continue
        G=nx.complement(H) if comp else H
        N=[set(G[u]) for u in range(n)]
        if any(len(N[u]&N[v])!=(m-2 if v in N[u] else 4)
               for u,v in combinations(range(n),2)):
            continue
        stars=sorted(tuple(sorted(Q)) for Q in nx.find_cliques(G) if len(Q)==m-1)
        if len(stars)!=m:
            continue
        pairs=[tuple(i for i,Q in enumerate(stars) if v in Q) for v in range(n)]
        if any(len(p)!=2 for p in pairs) or len(set(pairs))!=n:
            continue
        if any(G.has_edge(u,v)!=bool(set(pairs[u])&set(pairs[v]))
               for u,v in combinations(range(n),2)):
            continue
        return dict(root_order=m,complement=comp,pairs=pairs)
    return None

def canonical_codes(codes,index):
    codes=sorted(set(codes))
    result=set()
    for i in range(0,len(codes),512):
        batch=codes[i:i+512]
        rows=index(batch)
        if [r["graph6"] for r in rows]!=batch:
            raise ValueError("incomplete canonical-index output")
        result.update(r["canonical"] for r in rows)
    return tuple(sorted(result))

@lru_cache(maxsize=16)
def triangle_free_codes(m,index):
    if not 1<=m<=9:
        raise ValueError("triangle-free enumeration outside tested range")
    if m==1:
        return (code(nx.empty_graph(1)),)
    candidates=set()
    for s in triangle_free_codes(m-1,index):
        F=graph(s)
        edges=[(1<<u)|(1<<v) for u,v in F.edges()]
        for mask in range(1<<(m-1)):
            if any(mask&e==e for e in edges):
                continue
            G=F.copy()
            G.add_node(m-1)
            G.add_edges_from((u,m-1) for u in range(m-1) if mask>>u&1)
            candidates.add(code(G))
    return canonical_codes(candidates,index)

def cycle_partitions(n,lo=3):
    if n==0:
        yield ()
    for a in range(lo,n+1):
        for rest in cycle_partitions(n-a,a):
            yield (a,)+rest

def degree_two_candidates(m):
    # A maximal graph of maximum degree <=2 has only cycle components,
    # except possibly a single K1 or K2: two nonadjacent deficient
    # vertices could otherwise be joined.
    for extra in range(3):
        for sizes in cycle_partitions(m-extra):
            G=nx.empty_graph(m)
            start=0
            for size in sizes:
                G.add_edges_from((start+i,start+(i+1)%size) for i in range(size))
                start+=size
            if extra==2:
                G.add_edge(m-2,m-1)
            yield G

def maximal_good(F):
    N={v:set(F[v]) for v in F}
    triangle_free=not any(N[u]&N[v] for u,v in F.edges())
    degree_two=all(len(N[v])<=2 for v in F)
    return (triangle_free or degree_two) and not any(
        (triangle_free and not N[u]&N[v]) or
        (degree_two and len(N[u])<2 and len(N[v])<2)
        for u,v in nx.non_edges(F))

@lru_cache(maxsize=16)
def maximal_root_codes(m,index):
    tf=triangle_free_codes(m,index)
    candidates=[s for s in tf if maximal_good(graph(s))]
    candidates.extend(code(F) for F in degree_two_candidates(m) if maximal_good(F))
    return canonical_codes(candidates,index)

def solve(H,index):
    model=recognize(H)
    if model is None:
        return None
    m=model["root_order"]
    inverse={p:v for v,p in enumerate(model["pairs"])}
    rows=[]
    for s in maximal_root_codes(m,index):
        F=graph(s)
        S=sorted(inverse[tuple(sorted(e))] for e in F.edges())
        A=nx.Graph()
        A.add_nodes_from(S)
        A.add_edges_from(H.subgraph(S).edges())
        rows.append(dict(selected_vertices=S,subgraph_graph6=code(A)))
    return dict(status="complete",method="exact-triangular-line-graph",witnesses=rows)


def root_codes_for_selections(model,rows,index):
    """The exact ambient orbits are the isomorphism types of root graphs."""
    codes=[]
    for row in rows:
        F=nx.empty_graph(model["root_order"])
        F.add_edges_from(model["pairs"][v] for v in row["selected_vertices"])
        codes.append(code(F))
    unique=canonical_codes(codes,index)
    if len(unique)!=len(rows):
        raise ValueError("duplicate triangular selection orbit")
    return unique

def obstacles(H,model,index):
    """Exact minimal obstructions, without expanding positive subset orbits.

    A root containing a triangle and a star contains either a triangle
    with a pendant edge (paw), or a disjoint triangle and claw. The first
    induced line-graph type is strict, and the second has a positive
    realization by two disjoint triangles. This also works in complements.
    """
    inverse={p:v for v,p in enumerate(model["pairs"])}
    def labels(edges):
        return [inverse[tuple(sorted(e))] for e in edges]
    def induced_code(S):
        G=nx.Graph()
        G.add_nodes_from(sorted(S))
        G.add_edges_from(H.subgraph(S).edges())
        return code(G)
    triangle=[(0,1),(0,2),(1,2)]
    pairs=[(triangle,[(0,1),(0,2),(0,3)],None)]
    if model["root_order"]>=7:
        pairs.append((triangle,[(3,4),(3,5),(3,6)],
                      triangle+[(3,4),(3,5),(4,5)]))
    rows=[]
    for source,target,positive in pairs:
        U,V=labels(source),labels(target)
        S=sorted(set(U)|set(V))
        s=induced_code(S)
        c=canonical_codes([s],index)[0]
        row=dict(selected_vertices=S,subgraph_graph6=s,canonical_graph6=c,
                 strict=positive is None,
                 partial_automorphism=[list(p) for p in zip(U,V)])
        if positive is not None:
            row["positive_vertices"]=sorted(labels(positive))
        rows.append(row)
    return rows
