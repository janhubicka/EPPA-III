"""Exact maximal EPPA selections for generalized cocktail prisms.

The host has vertices ``(side,index,coordinate)``.  Vertices in the same
side are adjacent exactly when their indices differ; vertices in opposite
sides are adjacent exactly when both index and coordinate agree.  The
recognizer reconstructs this model and checks every adjacency.  It is
restricted in the census integration to the two pinned original order-42
source labels below.
"""

from itertools import combinations
import networkx as nx


ORDER42_CODES = frozenset({
    "itm||}}ndzvmm~m~U~|n}j~}n~s~~{~~w??????B??@i??FQ??NP??NgO?FyA?@~OG?Nx?O?~a?O@}y?G@}x?A?}~O?ONnq?@@z~g?AFn}O?AM~~O?@M~~G??U~~y??Bn~}N~~w???~~~O???",
    "i~~~FFbwF?{Bw?w?{?^??w?F_?^??F??F_?Bo??D???b^~~D~~~Fv~}Bv~~G~v~oF|~}C^~^w?~|~oG~~vo?^~vw@F~~u??~~|o?b~~n?BF~z}?WF~^}@_B|~~B??z~~r??B~~~_?@_??^~~w",
})


def graph6(H):
    return nx.to_graph6_bytes(H, header=False).decode("ascii").strip()


def _recognize_orientation(H):
    n = len(H)
    if (set(H) != set(range(n)) or H.is_directed() or H.is_multigraph()
            or nx.number_of_selfloops(H) or n < 12):
        return None
    N = {v: set(H[v]) for v in H}
    intrinsic = nx.Graph()
    intrinsic.add_nodes_from(H)
    intrinsic.add_edges_from((u, v) for u, v in H.edges
                             if N[u] & N[v])
    sides = sorted((tuple(sorted(S)) for S in nx.connected_components(intrinsic)),
                   key=lambda S: S[0])
    if len(sides) != 2 or len(sides[0]) != len(sides[1]):
        return None
    A, B = map(set, sides)
    partner = {}
    for a in A:
        cross = N[a] & B
        if len(cross) != 1:
            return None
        partner[a] = next(iter(cross))
    if set(partner.values()) != B:
        return None
    classes = {}
    for a in A:
        fibre = frozenset(A - N[a])
        classes.setdefault(fibre, set()).add(a)
    fibres = sorted((tuple(sorted(F)) for F, members in classes.items()
                     if F == frozenset(members)))
    if not fibres or sum(map(len, fibres)) != len(A):
        return None
    sizes = {len(F) for F in fibres}
    if len(sizes) != 1:
        return None
    t = sizes.pop()
    m = len(fibres)
    if t < 2 or m < 3 or 2 * m * t != n:
        return None
    paired = [(F, tuple(partner[a] for a in F)) for F in fibres]
    if len({frozenset(G) for _, G in paired}) != m:
        return None
    label = {v: (side, i, j)
             for i, pair in enumerate(paired)
             for side, fibre in enumerate(pair)
             for j, v in enumerate(fibre)}
    if set(label) != set(H):
        return None
    for u, v in combinations(H, 2):
        side, i, j = label[u]
        other, k, ell = label[v]
        wanted = (i != k) if side == other else (i, j) == (k, ell)
        if H.has_edge(u, v) != wanted:
            return None
    return dict(indices=m, coordinates=t, paired_fibres=paired, labels=label)


def recognize(H):
    """Return the fully checked model in either orientation, or ``None``."""
    if (set(H) != set(range(len(H))) or H.is_directed() or H.is_multigraph()
            or nx.number_of_selfloops(H)):
        return None
    for complement in (False, True):
        G = nx.complement(H) if complement else H
        model = _recognize_orientation(G)
        if model is not None:
            model["complement"] = complement
            return model
    return None


def maximal_selections(model):
    P = model["paired_fibres"]
    m = model["indices"]
    rows = [sorted(v for pair in P for v in pair[0])]
    rows += [[P[0][0][0], P[0][1][0]],
             [P[0][0][0], P[0][1][1]]]
    rows += [[pair[0 if i < k else 1][0] for i, pair in enumerate(P)]
             for k in range(1, m // 2 + 1)]
    result = sorted((sorted(S) for S in rows), key=lambda S: (-len(S), S))
    if len(result) != len({tuple(S) for S in result}):
        raise ValueError("duplicate generalized-prism orbit")
    return result


def solve(H, index=None):
    model = recognize(H)
    if model is None:
        return None
    witnesses = []
    for S in maximal_selections(model):
        G = nx.Graph()
        G.add_nodes_from(S)
        G.add_edges_from(H.subgraph(S).edges)
        witnesses.append(dict(selected_vertices=S, subgraph_graph6=graph6(G)))
    return dict(status="complete", method="exact-generalized-cocktail-prism",
                witnesses=witnesses,
                recognition={k: v for k, v in model.items() if k != "labels"})
