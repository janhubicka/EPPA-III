"""Exact maximal EPPA selections for generalized double cocktail prisms.

The host has vertices (side,index,coordinate). Vertices in the same side are
adjacent exactly when their indices differ. Vertices in opposite sides are
adjacent exactly when their indices agree and their coordinates differ. The
recognizer reconstructs this model and checks every adjacency. It is
restricted in the census integration to the two pinned original order-42
source labels below.
"""

from itertools import combinations
import networkx as nx


ORDER42_CODES = frozenset({
    "ise[{}^fs}Rvfmf^rnsv~e~yV~{n~s^~}N~}???B_?Am??EY?@FY??fK_ABzG?O}W_OF|a?_^rAG?~zAC?~x_o?^~WI?F~r?o?~}K?oB~fW?WF{~W?EFr~k??rf~z??Bf~~V~~{???~~~o???",
    "i~~~FFbwF?{Bw?w?{?^??w?F_?^??F??F_?B_???f~~br~}F{~{F~f{B~}]?~~{_F~~SC^~{oW~~V`?~~N`C^|^p?F~N{OG~V~c?B{~}O@FV~|??FN~|??`^~~???N~~o?@O??F~~{_??^~~w",
})


def graph6(H):
    return nx.to_graph6_bytes(H, header=False).decode("ascii").strip()


def _fibres(side, neighbours):
    classes = {}
    for v in side:
        fibre = frozenset(side - neighbours[v])
        classes.setdefault(fibre, set()).add(v)
    fibres = sorted((tuple(sorted(F)) for F, members in classes.items()
                     if F == frozenset(members)))
    if not fibres or sum(map(len, fibres)) != len(side):
        return None
    sizes = {len(F) for F in fibres}
    if len(sizes) != 1:
        return None
    return fibres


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
    af = _fibres(A, N)
    bf = _fibres(B, N)
    if af is None or bf is None or {len(F) for F in af + bf} != {len(af[0])}:
        return None
    t = len(af[0])
    m = len(af)
    if t < 3 or m < 3 or len(bf) != m or 2 * m * t != n:
        return None
    bsets = {frozenset(F): F for F in bf}
    paired = []
    used = set()
    for F in af:
        cross = set().union(*(N[a] & B for a in F))
        G = bsets.get(frozenset(cross))
        if G is None or frozenset(G) in used:
            return None
        partner = []
        for a in F:
            missing = set(G) - N[a]
            if len(N[a] & B) != t - 1 or len(missing) != 1:
                return None
            partner.append(next(iter(missing)))
        if len(set(partner)) != t:
            return None
        used.add(frozenset(G))
        paired.append((F, tuple(partner)))
    if used != set(bsets):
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
        wanted = (i != k) if side == other else i == k and j != ell
        if H.has_edge(u, v) != wanted:
            return None
    return dict(indices=m, coordinates=t, paired_fibres=paired, labels=label)


def recognize(H):
    """Return the fully checked model in either orientation, or None."""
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
    rows.append([P[0][0][0], P[0][1][0]])
    rows.append([P[0][0][0], P[0][0][1], P[0][1][2]])
    rows += [[pair[0 if i < k else 1][0] for i, pair in enumerate(P)]
             for k in range(1, m // 2 + 1)]
    result = sorted((sorted(S) for S in rows), key=lambda S: (-len(S), S))
    if len(result) != len({tuple(S) for S in result}):
        raise ValueError("duplicate generalized-double-prism orbit")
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
    return dict(status="complete",
                method="exact-generalized-double-cocktail-prism",
                witnesses=witnesses,
                recognition={k: v for k, v in model.items() if k != "labels"})
