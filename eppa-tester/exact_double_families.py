"""Exact maximal EPPA orbits for cocktail-party prisms and clique-blown crowns.

No theorem-case labels are assumed. The recognizers check the entire adjacency
matrix against an explicit model. See the mathematical proof in the benchmark
note; complementing preserves all EPPA selections and the ambient group.
"""
from collections import defaultdict
from itertools import combinations, product
import networkx as nx

# Pinned original order-36 source labels identified by workflow 46329095270.
# The full structural recognizer must still succeed; the labels are only a cheap dispatch gate.
ORDER36_CROWN_CODES = frozenset(["c{eCKA@_C?o?_@_?O?K??_?F~~w?????D~~b^~wz~{uN~rX^}]o^}]on{~WB~Nu@^f}o@}^z?Jr~u?Br~u?Df~z??X~}o?G~~u??B~~W?@","c~~~~~~~v|~n}~|~|~}~~n~}??C??B~~|??MO?B`??lc?AuC?HnC?Hn@?GvwOAL}@?`n{CAE~oCGL~wCGL~w@GE~~?Q@n~o@_L~~_E?v~}"])

# Last unresolved order-36 pair, pinned by diagnostic run 46359487278.
# The gate never substitutes for the full adjacency recognition.
ORDER36_PRISM_CODES = frozenset(["ctm||}~n|~Vznnn^v^|n~j~}^~w??B??DO?BQ??yG?FgO?^OO?~OG?~gA?^y?OF}O@?~l?AB|y?AFvy?@Fn|??Rn~O?Av~y??L~~f~~o??","c~rMEF?oM?W@o?o?w?E?@o?B??K??@^~{z~}Nn~`~^{F~^oN~n_N~z_F~~O@~~k@N~v_O~|}A@~n{G@}~{O?|~}O?L~~g??~~}??G??^~~"])
# Final persistent order-42 pair: the m=7, t=3 uniform clique blow-up
# of the crown. Dispatch remains pinned to these two original source labels;
# recognize() still checks every adjacency before the exact formula is used.
ORDER42_CROWN_CODES = frozenset(["i~aK[A@_[?O@_B_?O?K?B_?A??K??^~~~~~~???????_??B^~{F^~{Fn~}Bz~{[w^~bfD~}M[Z~b{wB~b{wD~p}[B^b~f?B{^{w?np~r_B[^~f??[^~f??mN~r_?W^~{w??B~~f??CN~}[??W","i~~~~z{}~v]~|}z~|~u~~v~y~~|~~s??A???_??B~~~n~~}O?@{O?@{G??}@??rfG?E[w_?Xr__BBfw_BBfwO@`r{A@_[~wOKBf~@?oM^{@E?[~~@E?[~~?b?M^~_F?Bf~~?w?[~~wB_@r~~_"])

ORDER36_DOUBLE_FAMILIES = {**{s: (ORDER36_CROWN_CODES, "exact-clique-blown-crown") for s in ORDER36_CROWN_CODES},
                           **{s: (ORDER36_PRISM_CODES, "exact-cocktail-prism") for s in ORDER36_PRISM_CODES}}


def cocktail_prism(H):
    """Return pairs of paired fibres in the two sides, or None."""
    n=len(H)
    if n%4 or n<12 or set(dict(H.degree()).values())!={n//2-1}:
        return None
    m=n//4
    N={v:set(H[v]) for v in H}
    I=nx.Graph();I.add_nodes_from(H)
    I.add_edges_from((u,v) for u,v in H.edges if N[u]&N[v])
    sides=sorted((sorted(S) for S in nx.connected_components(I)),key=lambda S:S[0])
    if len(sides)!=2 or any(len(S)!=2*m for S in sides):return None
    A,B=map(set,sides);partners={}
    for a in A:
        cross=N[a]&B
        if len(cross)!=1:return None
        partners[a]=next(iter(cross))
    if set(partners.values())!=B:return None
    pairs=[];used=set()
    for a in sorted(A):
        if a in used:continue
        miss=A-N[a]-{a}
        if len(miss)!=1:return None
        b=next(iter(miss))
        if b in used or a in N[b] or A-N[b]-{b}!={a}:return None
        pairs.append(((a,b),(partners[a],partners[b])))
        used.update((a,b))
    if len(pairs)!=m:return None
    label={v:(s,i,j) for i,P in enumerate(pairs) for s,F in enumerate(P) for j,v in enumerate(F)}
    if set(label)!=set(H):return None
    for u,v in combinations(H,2):
        s,i,j=label[u];t,k,l=label[v]
        want=(i!=k) if s==t else (i,j)==(k,l)
        if H.has_edge(u,v)!=want:return None
    return pairs


def blown_crown(H):
    """Recognize K_{m,m} minus matching, with equal complete twin fibres."""
    classes=defaultdict(list)
    for v in H:classes[frozenset(H[v])|{v}].append(v)
    F=sorted((tuple(sorted(S)) for S in classes.values()))
    if len(F)<6 or len(F)%2 or len({len(S) for S in F})!=1 or len(F[0])<2:return None
    m=len(F)//2
    Q=nx.Graph();Q.add_nodes_from(range(2*m))
    Q.add_edges_from((i,j) for i,j in combinations(Q,2) if H.has_edge(F[i][0],F[j][0]))
    if not nx.is_connected(Q) or not nx.is_bipartite(Q):return None
    color=nx.bipartite.color(Q)
    A=sorted(i for i in Q if color[i]==color[0]);B=set(Q)-set(A)
    if len(A)!=m or len(B)!=m:return None
    pairs=[];used=set()
    for i in A:
        miss=B-set(Q[i])
        if len(miss)!=1:return None
        j=next(iter(miss))
        if j in used:return None
        used.add(j);pairs.append((F[i],F[j]))
    label={v:(s,i) for i,P in enumerate(pairs) for s,block in enumerate(P) for v in block}
    if set(label)!=set(H):return None
    for u,v in combinations(H,2):
        s,i=label[u];t,j=label[v]
        want=(s==t and i==j) or (s!=t and i!=j)
        if H.has_edge(u,v)!=want:return None
    return pairs


def representatives(family,pairs):
    m=len(pairs)
    side=sorted(v for P in pairs for v in P[0])
    rows=[side]
    if family=="cocktail-prism":
        rows += [[pairs[0][0][0],pairs[0][1][0]], [pairs[0][0][0],pairs[0][1][1]]]
    else:
        rows += [list(pairs[0][0]+pairs[0][1])]
    rows += [[P[0 if i<k else 1][0] for i,P in enumerate(pairs)] for k in range(1,m//2+1)]
    return sorted((sorted(S) for S in rows),key=lambda S:(-len(S),S))


def recognize(H):
    for complement in (False,True):
        G=nx.complement(H) if complement else H
        for family,fn in (("cocktail-prism",cocktail_prism),("clique-blown-crown",blown_crown)):
            pairs=fn(G)
            if pairs is not None:
                return {"family":family,"complement":complement,"pairs":pairs,
                        "selections":representatives(family,pairs)}
    return None


def maximal_masks(model):
    """Expand the constructive orbit description; used only for bounded audits."""
    P=model["pairs"];family=model["family"];m=len(P)
    def mask(S):return sum(1<<v for v in S)
    out={mask(v for F in P for v in F[s]) for s in (0,1)}
    for A,B in P:
        if family=="cocktail-prism":out.update(mask((a,b)) for a in A for b in B)
        else:out.add(mask(A+B))
    for choices in product(*(tuple((s,v) for s,F in enumerate(pair) for v in F) for pair in P)):
        if len({s for s,v in choices})==2:out.add(mask(v for s,v in choices))
    return out


def pair_invariant_maxima(H):
    """Independent exhaustive upper bound using only adjacency and common neighbours.

    Any EPPA set is homogeneous in the common-neighbour count of edges and,
    separately, nonedges. For every choice of counts enumerate maximal cliques
    of the graph of admissible pairs. Keep only globally maximal sets. This
    never calls a solver for EPPA and does not use the structural model.
    """
    n=len(H);assert set(H)==set(range(n)) and n<=42
    N={v:set(H[v]) for v in H}
    types={(u,v):(H.has_edge(u,v),len(N[u]&N[v])) for u,v in combinations(H,2)}
    edge=sorted({c for (a,c) in types.values() if a}) or [None]
    nonedge=sorted({c for (a,c) in types.values() if not a}) or [None]
    adjacency=[];candidates=set();full=(1<<n)-1
    for e,f in product(edge,nonedge):
        G=nx.Graph();G.add_nodes_from(H)
        G.add_edges_from((u,v) for (u,v),(a,c) in types.items() if c==(e if a else f))
        adjacency.append([sum(1<<w for w in G[v]) for v in range(n)])
        candidates.update(sum(1<<v for v in S) for S in nx.find_cliques(G))
    result=set()
    for mask in candidates:
        vertices=[v for v in range(n) if mask>>v&1]
        extendible=False
        for adj in adjacency:
            if not all((mask&~(1<<v))&~adj[v]==0 for v in vertices):continue
            common=full^mask
            for v in vertices:
                common &= adj[v]
                if not common:break
            if common:extendible=True;break
        if not extendible:result.add(mask)
    return result


def solve(H,*,audit=False):
    model=recognize(H)
    if model is None:return None
    if audit:
        expected=maximal_masks(model);actual=pair_invariant_maxima(H)
        if expected!=actual:raise ValueError(f"pair-invariant audit disagrees: {len(expected-actual)} missing, {len(actual-expected)} extra")
        model["pair_invariant_maximal_sets"]=len(actual)
    witnesses=[]
    for S in model["selections"]:
        G=nx.Graph();G.add_nodes_from(S);G.add_edges_from(H.subgraph(S).edges)
        witnesses.append({"selected_vertices":S,"subgraph_graph6":nx.to_graph6_bytes(G,header=False).decode("ascii").strip()})
    return {"status":"complete","method":"exact-"+model["family"],"witnesses":witnesses,"recognition":model}
