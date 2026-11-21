#!/usr/bin/env python3
"""Generate candidate Schlaefli EPPA subgraphs from local orbit-stabilizer geometry and cross-check."""
import itertools
from pathlib import Path
import networkx as nx

ROOT = Path(__file__).resolve().parents[1]


def main():
    edges = []
    with open(ROOT / "schlafli.txt", encoding="utf-8") as f:
        for i, line in enumerate(f):
            parts = line.strip().split("[")
            if len(parts) > 1:
                for n in [int(x) for x in parts[1].rstrip("]").strip().split()]:
                    if n > i:
                        edges.append((i, n))
    G = nx.Graph(edges)

    v0 = 26
    Q_half = set(G.neighbors(v0))
    T5 = set(G.nodes()) - Q_half - {v0}

    G_local = G.subgraph(Q_half | T5)
    local_autos = list(nx.isomorphism.GraphMatcher(G_local, G_local).isomorphisms_iter())
    print(f"Found {len(local_autos)} local automorphisms.")

    T5_list = list(T5)
    subset_orbits = []
    seen = set()
    for k in range(11):
        for combo in itertools.combinations(T5_list, k):
            subset = frozenset(combo)
            if subset in seen:
                continue
            orbit = {frozenset(m[u] for u in subset) for m in local_autos}
            subset_orbits.append(subset)
            seen.update(orbit)

    candidate_graphs = []
    for A in subset_orbits:
        if not A:
            continue
        S_A = [m for m in local_autos if frozenset(m[u] for u in A) == A]
        Q_orbits = []
        q_seen = set()
        for q in Q_half:
            if q in q_seen:
                continue
            orbit_q = {m[q] for m in S_A}
            Q_orbits.append(frozenset(orbit_q))
            q_seen.update(orbit_q)
        if len(Q_orbits) > 8:
            continue
        for k in range(len(Q_orbits) + 1):
            for combo in itertools.combinations(Q_orbits, k):
                D = set().union(*combo)
                nodes = (Q_half - D) | set(A)
                if len(nodes) >= 14:
                    candidate_graphs.append(G.subgraph(nodes))

    unique_candidates = []
    for cand in candidate_graphs:
        if not any(
            cand.number_of_nodes() == exist.number_of_nodes()
            and cand.number_of_edges() == exist.number_of_edges()
            and nx.is_isomorphic(cand, exist)
            for exist in unique_candidates
        ):
            unique_candidates.append(cand)
    print(f"Generated {len(unique_candidates)} unique candidate subgraphs.")

    mapping = {}
    with open(ROOT / "cp-schlafli.sh", encoding="utf-8") as f:
        for line in f:
            if line.startswith("cp ") and "schlafli-" in line:
                parts = line.strip().split()
                idx_str = parts[2].split("schlafli-")[1].split(".svg")[0]
                if idx_str.isdigit():
                    mapping[int(idx_str)] = ROOT / parts[1].replace(".svg", ".txt")

    matched = set()
    for idx in range(1, 15):
        fname = mapping[idx]
        if not fname.exists():
            print(f"Note: {fname.name} not yet generated; run ./cp-schlafli.sh first.")
            return
        g6 = next(line.split(":", 1)[1].strip() for line in open(fname) if line.startswith("Graph6:"))
        known = nx.from_graph6_bytes(g6.encode("ascii"))
        for cand in unique_candidates:
            if cand.number_of_nodes() == len(known) and cand.number_of_edges() == known.number_of_edges():
                if nx.is_isomorphic(cand, known):
                    matched.add(idx)
                    break
    print(f"Matched known subgraphs: {sorted(matched)} ({len(matched)} / 14)")


if __name__ == "__main__":
    main()

