"""Byte-for-byte agreement with the independent NetworkX graph6 encoder."""
import itertools
import random
import sys
import time
from pathlib import Path
import networkx as nx
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from graph6_selection import Graph6Selection


def g6(G):
    return nx.to_graph6_bytes(G, header=False).decode('ascii').strip()


def reference(H, S):
    G = nx.Graph()
    G.add_nodes_from(S)
    G.add_edges_from(H.subgraph(S).edges)
    return g6(G)


def main():
    tested = 0
    for H in nx.graph_atlas_g():
        n = len(H)
        if not 1 <= n <= 6:
            continue
        decoder = Graph6Selection(g6(H))
        for k in range(1, n + 1):
            for S in itertools.combinations(range(n), k):
                assert decoder.induced(S) == reference(H, S)
                tested += 1
    rng = random.Random(3601)
    for n in (1, 5, 29, 32, 34, 36, 62, 63, 64, 65, 128):
        for density in (0, .2, .5, .8, 1):
            H = nx.gnp_random_graph(n, density, seed=rng.randrange(2**32))
            decoder = Graph6Selection(g6(H))
            for k in {1, min(n, 2), min(n, 6), n//2 or 1, max(1, n-1), n}:
                for _ in range(4):
                    S = sorted(rng.sample(range(n), k))
                    assert decoder.induced(S) == reference(H, S)
                    tested += 1
    for code in ('', '?', 'A', 'A?', 'A@', 'A??', '~~~?', '~???', 'B\u00e9', 'A!'):
        # A? is the valid empty graph on two vertices.
        if code == 'A?':
            continue
        try:
            Graph6Selection(code)
        except (ValueError, UnicodeError):
            pass
        else:
            raise AssertionError(('accepted invalid code', code))
    decoder = Graph6Selection('A?')
    for selection in ([], [0, 0], [1, 0], [-1], [2], [False]):
        try:
            decoder.induced(selection)
        except ValueError:
            pass
        else:
            raise AssertionError(('accepted invalid selection', selection))
    print(f'Graph6 restriction: {tested:,} exact NetworkX comparisons passed.')

    # Diagnostic microbenchmark of verification, not solver throughput.
    samples = []
    for i in range(1000):
        H = nx.gnp_random_graph(36, .45, seed=i)
        S = [sorted(rng.sample(range(36), k)) for k in (2, 3, 4, 5, 6, 8, 9, 12)]
        samples.append((g6(H), S))
    t = time.perf_counter()
    expected = []
    for code, sels in samples:
        H = nx.from_graph6_bytes(code.encode())
        expected.append([reference(H, s) for s in sels])
    old = time.perf_counter()-t
    t = time.perf_counter()
    actual = []
    for code, sels in samples:
        decoder = Graph6Selection(code)
        actual.append([decoder.induced(s) for s in sels])
    new = time.perf_counter()-t
    assert actual == expected
    print(f'1000 hosts, 8000 restrictions: NetworkX {old:.4f}s, direct {new:.4f}s; ratio {old/new:.2f}x.')


if __name__ == '__main__':
    main()
