"""Exact maximal EPPA selections of rectangular rook graphs.

For ``R(a,b)=K_a square K_b=L(K_{a,b})`` with ``2 <= a < b``, every
ambient automorphism preserves the two clique types.  A selected set is EPPA
exactly when it contains no row edge and column edge simultaneously.  In the
root bipartite graph this says that one side has maximum degree at most one.

Consequently the maximal selections are:

* one selected cell in every column, up to the row-fibre partition of ``b``;
* one selected cell in every row with a repeated column, up to the
  column-fibre partition of ``a``.

Recognition reconstructs both clique systems and then checks every adjacency.
The same selections apply to the complement because partial automorphisms and
the ambient automorphism group are unchanged by complementation.
"""

from itertools import combinations
import networkx as nx


def code(H):
    return nx.to_graph6_bytes(H, header=False).decode("ascii").strip()


def partitions(n, at_most, hi=None):
    """Non-increasing positive partitions of n with at most ``at_most`` parts."""
    if n == 0:
        yield ()
        return
    if at_most == 0:
        return
    hi = min(n, n if hi is None else hi)
    for first in range(hi, 0, -1):
        for rest in partitions(n - first, at_most - 1, first):
            yield (first,) + rest


def recognize(H):
    n = len(H)
    if (set(H) != set(range(n)) or H.is_directed() or H.is_multigraph()
            or nx.number_of_selfloops(H)):
        return None
    factors = [(a, n // a) for a in range(2, int(n ** 0.5) + 1)
               if n % a == 0 and a < n // a]
    for a, b in factors:
        rook_degree = a + b - 2
        for comp in (False, True):
            wanted = n - 1 - rook_degree if comp else rook_degree
            if set(dict(H.degree()).values()) != {wanted}:
                continue
            G = nx.complement(H) if comp else H
            cliques = [tuple(sorted(Q)) for Q in nx.find_cliques(G)]
            rows = sorted(Q for Q in cliques if len(Q) == b)
            cols = sorted(Q for Q in cliques if len(Q) == a)
            if (len(rows) != a or len(cols) != b
                    or len(cliques) != a + b):
                continue
            coords = []
            ok = True
            for v in range(n):
                rr = [i for i, Q in enumerate(rows) if v in Q]
                cc = [j for j, Q in enumerate(cols) if v in Q]
                if len(rr) != 1 or len(cc) != 1:
                    ok = False
                    break
                coords.append((rr[0], cc[0]))
            if not ok or len(set(coords)) != n:
                continue
            if any(G.has_edge(u, v) != (coords[u][0] == coords[v][0]
                                        or coords[u][1] == coords[v][1])
                   for u, v in combinations(range(n), 2)):
                continue
            cells = {p: v for v, p in enumerate(coords)}
            if len(cells) != a * b:
                continue
            return dict(rows=a, columns=b, complement=comp,
                        coordinates=coords, cells=cells)
    return None


def maximal_selections(model):
    a, b, cell = model["rows"], model["columns"], model["cells"]
    result = []
    # One cell in every column.  Orbits are row-fibre partitions of b.
    for part in partitions(b, a):
        selected = []
        col = 0
        for row, count in enumerate(part):
            selected.extend(cell[row, j] for j in range(col, col + count))
            col += count
        result.append(tuple(sorted(selected)))
    # One cell in every row.  The all-singleton partition is a matching and
    # is extendible in the preceding family, so only repeated columns are
    # globally maximal.
    for part in partitions(a, b):
        if part[0] < 2:
            continue
        selected = []
        row = 0
        for col, count in enumerate(part):
            selected.extend(cell[i, col] for i in range(row, row + count))
            row += count
        result.append(tuple(sorted(selected)))
    if len(result) != len(set(result)):
        raise ValueError("duplicate rook selection orbit")
    return result


def solve(H, index=None):
    model = recognize(H)
    if model is None:
        return None
    rows = []
    for selected in maximal_selections(model):
        A = nx.Graph()
        A.add_nodes_from(selected)
        A.add_edges_from(H.subgraph(selected).edges)
        rows.append(dict(selected_vertices=list(selected),
                         subgraph_graph6=code(A)))
    return dict(status="complete", method="exact-rectangular-rook",
                witnesses=rows)
