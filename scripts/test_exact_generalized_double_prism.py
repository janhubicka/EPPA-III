#!/usr/bin/env python3
"""Independent regressions for generalized double cocktail prisms."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
from types import SimpleNamespace
import os
import sys
import networkx as nx

tester = (Path(os.environ["FROZEN_EPPA"]) / "eppa-tester"
          if "FROZEN_EPPA" in os.environ
          else Path(__file__).resolve().parents[1] / "eppa-tester")
sys.path.insert(0, str(tester))
import build_eppa_catalogue as C
from benchmarks.profile_complement_pairs import equal_orbits
import exact_generalized_double_prism as E


def model(m, t):
    G = nx.Graph()
    G.add_nodes_from(range(2 * m * t))
    for u, v in combinations(G, 2):
        side, r = divmod(u, m * t)
        i, j = divmod(r, t)
        other, r = divmod(v, m * t)
        k, ell = divmod(r, t)
        if ((i != k) if side == other else i == k and j != ell):
            G.add_edge(u, v)
    return G


def necessary_maxima(H):
    """Independent pair-orbit upper bound on all EPPA maxima."""
    n = len(H)
    N = {v: set(H[v]) for v in H}
    kinds = {(u, v): (H.has_edge(u, v), len(N[u] & N[v]))
             for u, v in combinations(H, 2)}
    edge = sorted({c for (a, c) in kinds.values() if a}) or [None]
    nonedge = sorted({c for (a, c) in kinds.values() if not a}) or [None]
    candidates = set()
    admissible = []
    full = (1 << n) - 1
    for e, f in product(edge, nonedge):
        G = nx.Graph()
        G.add_nodes_from(H)
        G.add_edges_from((u, v) for (u, v), (a, c) in kinds.items()
                         if c == (e if a else f))
        admissible.append([sum(1 << w for w in G[v]) for v in H])
        candidates.update(sum(1 << v for v in Q) for Q in nx.find_cliques(G))
    result = set()
    for mask in candidates:
        vertices = [v for v in H if mask >> v & 1]
        extendible = False
        for adj in admissible:
            if not all((mask & ~(1 << v)) & ~adj[v] == 0 for v in vertices):
                continue
            common = full ^ mask
            for v in vertices:
                common &= adj[v]
            if common:
                extendible = True
                break
        if not extendible:
            result.add(mask)
    return result


def structural_masks(M):
    P = M["paired_fibres"]
    out = {sum(1 << v for pair in P for v in pair[s]) for s in (0, 1)}
    for A, B in P:
        out.update((1 << a) | (1 << b) for a, b in zip(A, B))
        for sides in product((0, 1), repeat=len(A)):
            if len(set(sides)) == 2:
                out.add(sum(1 << (A[j] if side == 0 else B[j])
                            for j, side in enumerate(sides)))
    for choices in product(*(tuple((s, v) for s, F in enumerate(pair)
                                     for v in F) for pair in P)):
        if len({s for s, _ in choices}) == 2:
            out.add(sum(1 << v for _, v in choices))
    return out


def small_generic_comparison():
    for H in (model(3, 3), nx.complement(model(3, 3))):
        exact = E.solve(H)
        direct = C.solve_connected(C.g6(H), 90, "eppa",
                                   family_shortcuts=False)
        assert direct["status"] == "complete", direct
        assert equal_orbits(C.g6(H), exact["witnesses"],
                            direct["witnesses"])


def source_regression():
    expected_count = (2 + 7 * 3 + 7 * (2 ** 3 - 2)
                      + 6 ** 7 - 2 * 3 ** 7)
    for code in sorted(E.ORDER42_CODES):
        H = C.read(code)
        M = E.recognize(H)
        assert M and (M["indices"], M["coordinates"]) == (7, 3)
        exact = E.solve(H)
        assert exact["method"] == "exact-generalized-double-cocktail-prism"
        sizes = Counter(map(len, (w["selected_vertices"]
                                 for w in exact["witnesses"])))
        assert sizes == {21: 1, 7: 3, 3: 1, 2: 1}
        structural = structural_masks(M)
        assert len(structural) == expected_count == 275627
        assert necessary_maxima(H) == structural
    entries = list(C.group_hosts(C.index(sorted(E.ORDER42_CODES)), 42))
    assert len(entries) == 1 and len(entries[0][1]) == 2
    group = entries[0][1]
    args = SimpleNamespace(threshold=Fraction(0), timeout=1, solver="eppa",
                           skip_disconnected=False, family_shortcuts=True)
    rows = C.solve_group(group, args)
    assert all(r["status"] == "complete" and
               r["method"] == "exact-generalized-double-cocktail-prism"
               for r in rows)
    direct = E.solve(C.read(group[0]["graph6"]))["witnesses"]
    transported = C.transport(group[0], group[1], direct)
    assert equal_orbits(group[1]["graph6"], rows[1]["witnesses"],
                        transported)


def near_miss_rejection():
    G = model(3, 3)
    assert E.recognize(G)
    for u, v in combinations(G, 2):
        H = G.copy()
        if H.has_edge(u, v):
            H.remove_edge(u, v)
        else:
            H.add_edge(u, v)
        assert E.recognize(H) is None


if __name__ == "__main__":
    small_generic_comparison()
    source_regression()
    near_miss_rejection()
    print("EXACT_GENERALIZED_DOUBLE_PRISM_REGRESSION_PASSED")
