#!/usr/bin/env python3
"""Unit tests for classify_eppa_witness.py across all cases of Theorem 1.2."""
from __future__ import annotations

import itertools
import sys
import tempfile
from pathlib import Path
import networkx as nx

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

import classify_eppa_witness as C


def has(cases, prefix):
    return any(x.startswith(prefix) or prefix in x for x in cases)


def induced_copy(H, nodes):
    return C.normalise(H.subgraph(nodes).copy())


def shrikhande():
    G = nx.Graph()
    V = list(itertools.product(range(4), repeat=2))
    G.add_nodes_from(V)
    S = {(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)}
    for x, y in itertools.combinations(V, 2):
        if ((y[0] - x[0]) % 4, (y[1] - x[1]) % 4) in S or ((x[0] - y[0]) % 4, (x[1] - y[1]) % 4) in S:
            G.add_edge(x, y)
    return C.normalise(G)


def main():
    # Case 1
    H = nx.cycle_graph(5)
    G = induced_copy(H, [0, 1, 2])
    assert has(C.classify_pair(H, G), "Case 1:")

    # Case 2
    H = C.triangular(5)
    G = nx.cycle_graph(5)
    assert C.is_induced_subgraph(H, G)
    assert has(C.classify_pair(H, G), "Case 2:")
    assert not has(C.classify_pair(H, H), "Case 2:")

    # Case 3(a), including a complete multipartite homogeneous graph.
    G = nx.complement(C.union_of_equal_cliques(3, 2))
    H = nx.disjoint_union(G, G)
    assert has(C.classify_pair(H, G), "Case 3(a): H=2G")
    H = C.taylor_double(G)
    assert has(C.classify_pair(H, G), "Case 3(a): H is Taylor double")

    # Case 3(b): Definition 1.6 (maximal cliques in G and H\G; entry 1 allowed)
    # vs optional pre-revision literal maximality-in-H check.
    G = C.union_of_equal_cliques(2, 3)
    H = C.generalised_cover_model(2, 3, "M", "0")
    assert has(C.classify_pair(H, G), "Case 3(b):")
    H_fused = C.generalised_cover_model(2, 3, "1", "0")
    assert has(C.classify_pair(H_fused, G, literal_maximal_cliques=False), "Case 3(b):")
    assert not has(C.classify_pair(H_fused, G, literal_maximal_cliques=True), "Case 3(b):")

    # The shortcut and both classifier paths share the same exact recognizer.
    # Relabel the hosts before testing the returned model-to-host maps.
    from witness_io import verify_cover_certificate
    for s,t in [(1,3),(2,2),(2,3),(3,1)]:
        for X,Y in C.generalised_cover_specs():
            model = C.generalised_cover_model(s,t,X,Y)
            n = len(model)
            for complement in (False,True):
                A = nx.complement(model) if complement else model
                A = nx.relabel_nodes(A,{i:n-1-i for i in range(n)})
                matches = list(C.iter_generalised_cover_matches(A))
                correct = [m for m in matches if
                           (m["s"],m["t"],m["X"],m["Y"],m["complement"]) ==
                           (s,t,X,Y,complement)]
                assert correct, (s,t,X,Y,complement)
                for match in matches:
                    S = sorted(match["model_to_host"][:match["s"]*match["t"]])
                    verify_cover_certificate(A,{"cover":match,"selected_vertices":S})
                assert has(C.classify_outer_graph(A),"Case 3(b):")
    assert not list(C.iter_generalised_cover_matches(nx.path_graph(4)))

    # Case 3(c)
    G = nx.disjoint_union(nx.complete_graph(1), nx.complete_graph(2))
    H = C.two_cliques_with_matching(3)
    assert has(C.classify_pair(H, G), "Case 3(c):")
    assert not has(C.classify_outer_graph(C.two_cliques_with_matching(2)), "Case 3(c)")

    # Sporadic fixed pairs.
    C5 = nx.cycle_graph(5)
    R3 = C.rook(3)
    pairs = [
        ("4(a)", C.wagner_graph(), nx.disjoint_union(nx.complete_graph(2), nx.complete_graph(2))),
        ("4(b)", C.normalise(nx.cartesian_product(C5, nx.complete_graph(2))), C5),
        ("4(c)", nx.complement(C.clique_extension(C5)), C5),
        ("4(d)", C.normalise(nx.cartesian_product(R3, nx.complete_graph(2))), R3),
        ("4(e)", C.r3_union_complement_matching(), R3),
        ("4(f)", nx.complement(C.clique_extension(R3)), R3),
        ("4(g)", nx.icosahedral_graph(), nx.disjoint_union(C5, nx.empty_graph(1))),
        ("4(j)", C.johnson(6, 3), nx.petersen_graph()),
    ]
    for num, H, G in pairs:
        cases = C.classify_pair(H, G)
        assert has(cases, f"Case {num}:"), (num, cases, C.is_induced_subgraph(H, G))

    T = C.load_templates()
    for key, num, H in [("R4", "4(h)", C.rook(4)), ("Clebsch", "4(i)", C.clebsch_graph()), ("Schlaefli", "4(k)", C.schlaefli_graph())]:
        G = T[key][0]
        cases = C.classify_pair(H, G)
        assert has(cases, f"Case {num}:"), (key, cases)

    # Exact graph identity: Shrikhande has R4 parameters but is not R4.
    S = shrikhande()
    assert C.is_srg(S) == (16, 6, 2, 2)
    assert not has(C.classify_outer_graph(S), "Case 4(h):")
    assert has(C.classify_outer_graph(C.rook(4)), "Case 4(h):")

    # Transitivity and complement orientation are enforced.
    assert not C.classify_outer_graph(nx.path_graph(4))
    comp_cases = C.classify_pair(
        nx.complement(C.wagner_graph()),
        nx.complement(nx.disjoint_union(nx.complete_graph(2), nx.complete_graph(2))),
    )
    assert has(comp_cases, "Complement orientation of [Case 4(a):")

    # Native solver metadata .txt loader
    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as tf:
        tf.write("Label: imprimitive, homogeneous-subgraph\nEdges: 2\nDegrees: 1 1 1 1\n")
        tf.write("Graph6: CQ\nGraphEdges: 12\nGraphDegrees: 3 3 3 3 3 3 3 3\nGraphGraph6: GhdHKc\n")
        tpath = Path(tf.name)
    try:
        H_txt, Gs_txt = C.load_graph(str(tpath))
        assert len(Gs_txt) == 1
        assert has(C.classify_pair(H_txt, Gs_txt[0]), "Case 4(a):")
    finally:
        tpath.unlink(missing_ok=True)

    print("All classifier tests passed.")


if __name__ == "__main__":
    main()

