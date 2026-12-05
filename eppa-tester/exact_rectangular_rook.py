"""Exact maximal EPPA selections for K_a square K_b, 2 <= a < b.

For a<b, the two types of edges have different common-neighbour counts
(a-2 and b-2), hence cannot occur together in an EPPA selection. If there
are only row edges, every column is used at most once. Conversely all
such selections are EPPA: adjacency is precisely equality of row, and
any partial isomorphism induces a partial row bijection, together with a
partial column bijection. Complete both independently to permutations.
The same reasoning applies to column edges. Independent sets are included
in the first class, hence are not additional maximal selections.

A row-type selection is maximal iff it uses all b columns. A column-type
selection is maximal iff it uses all a rows and has a column edge
(otherwise it extends to a full b-column transversal). Aut(H)=S_a x S_b:
the row and column equivalences are invariant, and the coordinate
permutations realize all such automorphisms. Orbits of full transversals
are determined by integer partitions of the number of used coordinates,
with at most the number of available blocks. Complementation preserves
the group, all maximal selections, and the partition description.

The recognition below checks every original labelled pair against the
model, rather than relying on degree or common-neighbour parameters.
"""
from itertools import combinations
import networkx as nx

ORDER39_HOST="f{e[{}^f{~r~f~f~r~y_?K?DG?QG?iC?l@?VOGDy?_ng@A~O@D~O?d~g?I~y?@n~I?B??c?I?HC?Q?XA?P?[__GONGCAABx?OOG^c?`?P~G?a?R~G?Q?J~c?D?B~w"

def recognize(H):
    n=len(H)
    if n<6 or set(H)!=set(range(n)) or len(set(dict(H.degree()).values()))!=1:
        return None
    d=H.degree(0)
    N={v:set(H[v]) for v in H}
    counts={len(N[u]&N[v]) for u,v in H.edges}
    if len(counts)!=2:return None
    a,b=sorted(x+2 for x in counts)
    if not 2<=a<b or a*b!=n or d!=a+b-2:return None
    R=nx.Graph();R.add_nodes_from(H)
    R.add_edges_from((u,v) for u,v in H.edges if len(N[u]&N[v])==b-2)
    rows=sorted((sorted(B) for B in nx.connected_components(R)),key=lambda B:B[0])
    if len(rows)!=a or any(len(B)!=b for B in rows):return None
    cols=[]
    for v in rows[0]:
        col=[v]
        for row in rows[1:]:
            match=N[v]&set(row)
            if len(match)!=1:return None
            col.append(next(iter(match)))
        cols.append(col)
    lab={v:(i,j) for j,col in enumerate(cols) for i,v in enumerate(col)}
    if set(lab)!=set(H):return None
    for u,v in combinations(H,2):
        i,j=lab[u];k,l=lab[v]
        if H.has_edge(u,v)!=(i==k or j==l):return None
    return a,b,cols

def partitions(n,cap,upper=None):
    if n==0:
        yield ()
    elif cap>0:
        for i in range(min(n,n if upper is None else upper),1-1,-1):
            for tail in partitions(n-i,cap-1,i):
                yield (i,)+tail

def solve(H):
    for complement in (False,True):
        G=nx.complement(H) if complement else H
        rec=recognize(G)
        if rec is None:continue
        a,b,cols=rec
        sels=[]
        for parts in partitions(b,a):
            r=[i for i,k in enumerate(parts) for _ in range(k)]
            sels.append(sorted(cols[j][i] for j,i in enumerate(r)))
        for parts in partitions(a,b):
            if parts[0]==1:continue # independent, extends to larger transversal
            c=[j for j,k in enumerate(parts) for _ in range(k)]
            sels.append(sorted(cols[j][i] for i,j in enumerate(c)))
        witnesses=[]
        for S in sorted(sels,key=lambda S:(-len(S),S)):
            F=nx.Graph();F.add_nodes_from(S);F.add_edges_from(H.subgraph(S).edges)
            witnesses.append(dict(selected_vertices=S,subgraph_graph6=nx.to_graph6_bytes(F,header=False).decode("ascii").strip()))
        return dict(status="complete",method="exact-rectangular-rook",witnesses=witnesses,
                    dimensions=[a,b],complement=complement,
                    labelled_maxima=a**b+b**a-__import__('math').prod(range(b-a+1,b+1)))
    return None

def solve_group(g,cap):
    # This targeted recovery never handles any other source group.
    import build_eppa_catalogue as C
    from extend_order import pending_rows
    if len(g)!=2 or g[0]["graph6"]!=ORDER39_HOST:
        raise ValueError("unexpected recovery source group")
    result=solve(C.read(g[0]["graph6"]))
    if result is None or result["dimensions"]!=[3,13] or result["complement"]:
        raise ValueError("pinned host does not have the certified rectangular-rook model")
    rows=pending_rows(g,"complete")
    for x,r in zip(g,rows):
        r["method"]=result["method"]
        r["witnesses"]=sorted(C.transport(g[0],x,result["witnesses"]),
                              key=lambda w:(-len(w["selected_vertices"]),w["selected_vertices"]))
        direct=solve(C.read(x["graph6"]))
        if direct is None or direct["dimensions"]!=[3,13]:
            raise ValueError("complement recognition failed")
        from benchmarks.profile_complement_pairs import equal_orbits,marked_keys
        if not equal_orbits(x["graph6"],r["witnesses"],direct["witnesses"]) or len(marked_keys(x["graph6"],r["witnesses"]))!=23:
            raise ValueError("independent marked orbit check failed")
    return rows
