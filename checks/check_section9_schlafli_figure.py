#!/usr/bin/env python3
"""Audit the intended Schlaefli figure from its actual tester input.

Uses the structural uniform-five criterion. Checks all minimal supports
of mixed five-cliques, not all EPPA selections or partial automorphisms.
The archived manuscript PDF itself is not an input to this check.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys


MODEL_ISO = (0, 7, 1, 6, 21, 26, 22, 25, 5, 4, 3, 2, 17, 18,
             19, 20, 13, 14, 15, 16, 11, 10, 9, 8, 12, 23, 24)
PAIRS = list(combinations(range(6), 2))


def model_adj(a, b):
    if a == b:
        return False
    if a < 12 and b < 12:
        return a // 6 == b // 6 or a % 6 == b % 6
    if min(a, b) < 12:
        return min(a, b) % 6 not in PAIRS[max(a, b) - 12]
    return len(set(PAIRS[a - 12]) & set(PAIRS[b - 12])) == 1


def vertices(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b


def read_graph(path):
    lines = [line for line in path.read_text().splitlines() if line.strip()]
    assert len(lines) == 27
    adj = [0] * len(lines)
    for i, line in enumerate(lines):
        for j in map(int, line.split('[', 1)[1].split(']', 1)[0].split()):
            assert 0 <= j < len(lines) and i != j
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    assert sorted(MODEL_ISO) == list(range(27))
    assert all(bool(adj[i] & (1 << j)) == model_adj(MODEL_ISO[i], MODEL_ISO[j])
               for i in range(27) for j in range(27))
    return adj


def five_cliques(adj):
    full = (1 << len(adj)) - 1
    def visit(s, remaining, common, k):
        if k == 5:
            yield s, bool(common)
            return
        while remaining:
            b = remaining & -remaining
            remaining ^= b
            i = b.bit_length() - 1
            yield from visit(s | b, remaining & adj[i], common & adj[i], k + 1)
    return list(visit(0, full, full, 0))


def is_x(adj, s, extendable, nonextendable):
    for u in extendable:
        if s & u != u:
            continue
        v = s ^ u
        if v not in nonextendable:
            continue
        left = [adj[i] & v for i in vertices(u)]
        right = [adj[i] & u for i in vertices(v)]
        if sorted(t.bit_count() for t in left) != [0, 0, 2, 2, 2]:
            continue
        if sorted(t.bit_count() for t in right) != [0, 1, 1, 1, 3]:
            continue
        centre = next(t for t in right if t.bit_count() == 3)
        singles = [t for t in right if t.bit_count() == 1]
        if len(set(singles)) == 3 and all(t & centre == t for t in singles):
            return True
    return False


def main(path):
    adj = read_graph(path)
    print('Tester-to-double-six isomorphism: 729 adjacency checks passed.')
    cliques = five_cliques(adj)
    extendable = {s for s, ext in cliques if ext}
    nonextendable = {s for s, ext in cliques if not ext}
    assert (len(extendable), len(nonextendable)) == (432, 216)
    print('Five-cliques: 432 extendable, 216 nonextendable.')
    unions = {k: set() for k in range(6, 11)}
    for u in extendable:
        for v in nonextendable:
            s = u | v
            unions[s.bit_count()].add(s)
    minimal = []
    counts = Counter()
    for k in range(6, 11):
        new = [s for s in unions[k] if not any(s & t == t for t in minimal)]
        counts[k] = len(new)
        for s in new:
            if k == 6:
                assert sum((adj[i] & s).bit_count() for i in vertices(s)) == 28
            else:
                assert k == 10 and is_x(adj, s, extendable, nonextendable)
        minimal.extend(new)
    assert dict(counts) == {6: 2160, 7: 0, 8: 0, 9: 0, 10: 4320}
    print('Minimal mixed supports by order:', dict(counts))
    print('All six-point supports are O6; all ten-point supports are X.')
    print('This identifies the intended second BFS failure class, not an archived PDF.')


if __name__ == '__main__':
    default = Path(__file__).resolve().parents[1] / 'eppa-tester' / 'schlafli.txt'
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else default)
