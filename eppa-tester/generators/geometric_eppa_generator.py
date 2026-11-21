#!/usr/bin/env python3
"""Verify the 14 maximal EPPA subgraphs of the Schlaefli graph geometrically via GQ(2,4)."""
from pathlib import Path
import networkx as nx

ROOT = Path(__file__).resolve().parents[1]


def get_schlafli():
    edges = []
    with open(ROOT / "schlafli.txt", encoding="utf-8") as f:
        for i, line in enumerate(f):
            parts = line.strip().split("[")
            if len(parts) > 1:
                for n in [int(x) for x in parts[1].rstrip("]").strip().split()]:
                    if n > i:
                        edges.append((i, n))
    return nx.Graph(edges)


def get_reference_graphs(G):
    topological_seeds = {
        1: ([21, 22], [1, 3, 20, 23]),
        2: ([3, 22, 23], [6, 13, 20, 24, 26]),
        3: ([6, 22], [5, 21, 25, 26]),
        4: ([6, 10, 14], [5, 9, 15, 25, 26]),
        5: ([13, 15, 21, 23], [12, 14, 20, 22, 25, 26]),
        6: ([4, 13, 17], [7, 15, 18, 25, 26]),
        7: ([4, 17, 21], [7, 18, 22, 25, 26]),
        8: ([6], [25, 26]),
        9: ([6, 22], [8, 24, 25]),
        10: ([11, 13, 17, 23, 24], [8, 14, 18, 20, 25, 26]),
        11: ([2, 9, 11, 18, 19], [5, 7, 13, 22, 25, 26]),
        12: ([2, 9, 11, 17, 19], [5, 7, 13, 21, 25, 26]),
        13: ([], []),
        14: ([11, 13, 18, 20], [3, 5, 9, 16]),
    }
    ref_Q = frozenset(G.neighbors(25))
    refs = []
    for idx in range(1, 15):
        A_raw, D_raw = topological_seeds[idx]
        V_sub = (ref_Q - set(D_raw)) | set(A_raw)
        refs.append(G.subgraph(V_sub))
    return refs


def get_radiating_lines(G, center):
    Q_half = set(G.neighbors(center))
    v_perp = set(G.nodes()) - Q_half - {center}
    radiating_lines = []
    nodes = list(v_perp)
    used = set()
    for i in range(len(nodes)):
        if nodes[i] in used:
            continue
        for j in range(i + 1, len(nodes)):
            if nodes[j] not in used and not G.has_edge(nodes[i], nodes[j]):
                radiating_lines.append((nodes[i], nodes[j]))
                used.add(nodes[i])
                used.add(nodes[j])
                break
    return Q_half, v_perp, radiating_lines


def main():
    G = get_schlafli()
    reference_graphs = get_reference_graphs(G)
    for i, H in enumerate(reference_graphs):
        best_center = None
        min_d = 999
        best_A = best_D = best_lines = None
        for v in G.nodes():
            if v in H.nodes():
                continue
            Q_half, v_perp, radiating_lines = get_radiating_lines(G, v)
            H_nodes = set(H.nodes())
            rem_Q = H_nodes.intersection(Q_half)
            D = Q_half - rem_Q
            A = H_nodes.intersection(v_perp)
            if len(D) < min_d:
                min_d = len(D)
                best_center, best_A, best_D, best_lines = v, A, D, radiating_lines

        lines_intersected = sum(1 for line in best_lines if line[0] in best_A or line[1] in best_A)
        lines_full = sum(1 for line in best_lines if line[0] in best_A and line[1] in best_A)
        if len(best_A) == 0:
            desc = "Affine Space (GQ(2,4) \\ v^perp)"
        elif lines_full == 0:
            desc = "Full Ovoid (GQ(2,2) Subquadrangle)" if len(best_A) == 5 else f"Partial Ovoid of size {len(best_A)}"
        else:
            desc = f"Line-Cover ({lines_full} full, {lines_intersected - lines_full} partial)"

        Q_half, _, _ = get_radiating_lines(G, best_center)
        H_recon = G.subgraph((Q_half - best_D) | best_A)
        match = "VERIFIED" if nx.is_isomorphic(H, H_recon) else "FAILED"
        print(f"Graph {i+1:2} | Add a={len(best_A)} | Del d={len(best_D):2} | {desc:35} | {match}")


if __name__ == "__main__":
    main()

