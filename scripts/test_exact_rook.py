#!/usr/bin/env python3
"""Independent exhaustive and source-specific tests for exact_rook."""

import itertools
import networkx as nx
import exact_rook as R


SOURCE = ("i{e[{}^f{~r~f~f~r~{~~S??o?IO?QG?TA?JOOAy@?VgA@^OAA~O@A~g?"
          "P^y?AV~O?I~|??Z~xO?K?@G?I?Ca?C_BGO@C?x@?GOFcA?__^GA@?_~G@@?"
          "O~c?O_C^x?AG?f~G?H?A~{_?S?F~w")


def rook(a, b):
    G = nx.Graph()
    G.add_nodes_from(range(a * b))
    for u, v in itertools.combinations(G, 2):
        if divmod(u, b)[0] == divmod(v, b)[0] or u % b == v % b:
            G.add_edge(u, v)
    return G


def ambient_maps(a, b):
    for pr in itertools.permutations(range(a)):
        for pc in itertools.permutations(range(b)):
            yield {i * b + j: pr[i] * b + pc[j]
                   for i in range(a) for j in range(b)}


def extends(partial, ambient):
    return any(all(p[u] == v for u, v in partial.items()) for p in ambient)


def eppa_bruteforce(G, selected, ambient):
    selected = tuple(sorted(selected))
    for k in range(len(selected) + 1):
        for domain in itertools.combinations(selected, k):
            for image in itertools.combinations(selected, k):
                for target in itertools.permutations(image):
                    f = dict(zip(domain, target))
                    if all(G.has_edge(u, v) == G.has_edge(f[u], f[v])
                           for u, v in itertools.combinations(domain, 2)):
                        if not extends(f, ambient):
                            return False
    return True


def images(S, ambient):
    return {tuple(sorted(p[v] for v in S)) for p in ambient}


def exhaustive_small(comp=False):
    a, b = 2, 3
    base = rook(a, b)
    G = nx.complement(base) if comp else base
    ambient = list(ambient_maps(a, b))
    good = set()
    for mask in range(1 << len(G)):
        S = tuple(v for v in G if mask >> v & 1)
        if eppa_bruteforce(G, S, ambient):
            good.add(S)
    maximal = {S for S in good if not any(
        tuple(sorted(S + (v,))) in good for v in G if v not in S)}
    result = R.solve(G)
    assert result and result["status"] == "complete"
    reps = {tuple(x["selected_vertices"]) for x in result["witnesses"]}
    assert len(reps) == 3
    assert all(S in maximal for S in reps)
    assert all(any(S in images(T, ambient) for T in reps) for S in maximal)


def source_regression():
    G = nx.from_graph6_bytes(SOURCE.encode("ascii"))
    model = R.recognize(G)
    assert model and (model["rows"], model["columns"], model["complement"]) == (3, 14, False)
    assert len({tuple(x) for x in model["coordinates"]}) == 42
    result = R.solve(G)
    assert result["method"] == "exact-rectangular-rook"
    assert len(result["witnesses"]) == 26
    comp = nx.complement(G)
    cm = R.recognize(comp)
    assert cm and (cm["rows"], cm["columns"], cm["complement"]) == (3, 14, True)
    assert [x["selected_vertices"] for x in R.solve(comp)["witnesses"]] == [
        x["selected_vertices"] for x in result["witnesses"]]
    # Exact maximality under the proved row/column criterion.
    coords = model["coordinates"]
    def good(S):
        rows = [coords[v][0] for v in S]
        cols = [coords[v][1] for v in S]
        return len(rows) == len(set(rows)) or len(cols) == len(set(cols))
    for row in result["witnesses"]:
        S = tuple(row["selected_vertices"])
        assert good(S)
        assert all(not good(S + (v,)) for v in G if v not in S)


def near_miss_rejection():
    G = rook(3, 4)
    assert R.recognize(G)
    for u, v in itertools.combinations(G, 2):
        H = G.copy()
        if H.has_edge(u, v):
            H.remove_edge(u, v)
        else:
            H.add_edge(u, v)
        assert R.recognize(H) is None


if __name__ == "__main__":
    exhaustive_small(False)
    exhaustive_small(True)
    source_regression()
    near_miss_rejection()
    print("exact rook reduction: exhaustive and source regressions passed")
