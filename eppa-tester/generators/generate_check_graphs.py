#!/usr/bin/env python3
"""Generate candidate primitive rank-3 EPPA test graphs into data/check/."""
import itertools
import math
from pathlib import Path
import networkx as nx

ROOT = Path(__file__).resolve().parents[1]
OUT_DIR = ROOT / "data" / "check"


def write_graph(G, name):
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    G = nx.convert_node_labels_to_integers(G)
    n = G.number_of_nodes()
    with open(OUT_DIR / f"{name}.txt", "w", encoding="utf-8") as f:
        for i in range(n):
            nbrs_str = " ".join(map(str, sorted(G.neighbors(i))))
            angle = 2 * math.pi * i / n
            x = 100.0 + 90.0 * math.cos(angle)
            y = 100.0 + 90.0 * math.sin(angle)
            f.write(f"{x:.3f} {y:.3f} [ {nbrs_str} ]\n")
    print(f"Generated {name}.txt ({n} vertices, {G.number_of_edges()} edges)")


def johnson_graph(v, k):
    nodes = list(itertools.combinations(range(v), k))
    G = nx.Graph()
    G.add_nodes_from(nodes)
    for i, u in enumerate(nodes):
        for v_node in nodes[i + 1 :]:
            if len(set(u) & set(v_node)) == k - 1:
                G.add_edge(u, v_node)
    return G


def prime_paley(p):
    G = nx.Graph()
    G.add_nodes_from(range(p))
    squares = {(x * x) % p for x in range(1, p)}
    for i in range(p):
        for j in range(i + 1, p):
            if ((i - j) % p) in squares:
                G.add_edge(i, j)
    return G


def paley_49():
    elements = [(a, b) for a in range(7) for b in range(7)]

    def mul(u, v):
        return ((u[0] * v[0] - u[1] * v[1]) % 7, (u[0] * v[1] + u[1] * v[0]) % 7)

    squares = {mul(e, e) for e in elements if e != (0, 0)}
    G = nx.Graph()
    G.add_nodes_from(elements)
    for i, u in enumerate(elements):
        for v in elements[i + 1 :]:
            if ((u[0] - v[0]) % 7, (u[1] - v[1]) % 7) in squares:
                G.add_edge(u, v)
    return G


def halved_n_cube(n):
    nodes = [x for x in itertools.product([0, 1], repeat=n) if sum(x) % 2 == 0]
    G = nx.Graph()
    G.add_nodes_from(nodes)
    for i, u in enumerate(nodes):
        for v in nodes[i + 1 :]:
            if sum(1 for a, b in zip(u, v) if a != b) == 2:
                G.add_edge(u, v)
    return G


def grassmann_pg32():
    lines = sorted({frozenset([a, b, a ^ b]) for a in range(1, 16) for b in range(a + 1, 16)}, key=sorted)
    G = nx.Graph()
    G.add_nodes_from(lines)
    for i, u in enumerate(lines):
        for v in lines[i + 1 :]:
            if len(u & v) == 1:
                G.add_edge(u, v)
    return G


if __name__ == "__main__":
    for n in (6, 7, 8):
        write_graph(nx.line_graph(nx.complete_bipartite_graph(n, n)), f"lattice_R{n}")
    write_graph(johnson_graph(7, 3), "johnson_J7_3")
    write_graph(johnson_graph(8, 3), "johnson_J8_3")
    for p in (37, 41, 61, 71):
        write_graph(prime_paley(p), f"paley_{p}")
    write_graph(paley_49(), "paley_49")
    write_graph(halved_n_cube(7), "halved_7_cube")
    write_graph(nx.hoffman_singleton_graph(), "hoffman_singleton")
    write_graph(grassmann_pg32(), "grassmann_pg32")

