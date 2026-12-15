"""Exact maximal EPPA selections for two matched cocktail-party graphs.

Vertices (side,index,bit), with two sides, b>=3 indices and two bits.
Edges: same side, distinct indices, or opposite sides with equal index
and bit. The former edges have 2b-4 common neighbours; matching edges
have none. The former recover the two connected sides, and each side's
nonedges recover index pairs. The matching identifies the two sides'
labels. Thus the full automorphism group is a simultaneous permutation
of indices, independent simultaneous bit flips and global side swap.

There are two edge orbits I (internal) and M (matching), and three
nonedge orbits A (within-side same index), B (opposite-side same index,
different bit), C (opposite-side different index). EPPA demands at most
one orbit per adjacency type (partial isomorphisms on two vertices).

* A matching edge M cannot have a third vertex: a different index gives
  I, and the remaining two vertices of its index give both A and B.
  A B pair similarly cannot have a third: another index gives C, the
  remaining two vertices of its index give both A and B. These pairs
  extend all partial maps by the indicated automorphism group.
* A subset lying in one side extends to the whole side. The whole side
  is EPPA because equality of index is precisely nonadjacency of
  distinct vertices there, and any partial isomorphism induces a
  partial permutation of indices and compatible bit flips. It is
  maximal, as adjoining a vertex from the other side gives M and I.
* Otherwise a mixed-side subset not containing M or B has only cross
  nonedges C. It cannot contain A, so it uses distinct indices, with
  each side a clique. Every partial isomorphism preserves or globally
  swaps the side classes on its domain, and its index and bit maps
  extend to a simultaneous index permutation and simultaneous flips.
  It is maximal exactly when every index is used. The marked orbits
  are determined by the smaller of its two positive side sizes.

These cases exhaust all subsets (singletons extend). The full-side
orbit, floor(b/2) mixed-side orbits, matched-edge and matched-nonedge
orbits are distinct and exhaustive. Labelled maxima number
2 + 4*b + 4**b - 2*2**b. Complementation preserves all conclusions.
Recognition checks every labelled pair against the model.
"""
from itertools import combinations
from exact_double_crown import encode, decode


def recognize(A):
    n = len(A)
    if n < 12 or n % 4:
        return None
    b = n // 4
    N = [{j for j, x in enumerate(row) if x} for row in A]
    if any(len(row) != 2*b-1 for row in N):
        return None
    L = {0}
    todo = [0]
    for u in todo:
        for v in N[u]:
            if len(N[u] & N[v]) == 2*b-4 and v not in L:
                L.add(v)
                todo.append(v)
    R = set(range(n)) - L
    if len(L) != 2*b:
        return None
    left, right, used = [], [], set()
    for u in sorted(L):
        if u in used:
            continue
        V = L - N[u] - {u}
        if len(V) != 1:
            return None
        v, = V
        if v in used or len(N[u] & R) != 1 or len(N[v] & R) != 1:
            return None
        x, = N[u] & R
        y, = N[v] & R
        left.append([u,v])
        right.append([x,y])
        used.update([u,v])
    F = [left,right]
    lab = {v:(s,i,t) for s in range(2) for i,p in enumerate(F[s]) for t,v in enumerate(p)}
    if len(left) != b or len(lab) != n:
        return None
    for u,v in combinations(range(n),2):
        s,i,t = lab[u]
        z,j,r = lab[v]
        if A[u][v] != int((s == z and i != j) or (s != z and i == j and t == r)):
            return None
    return F


def solve(code):
    A = decode(code)
    n = len(A)
    for comp in (False, True):
        B = [[int(i != j and not A[i][j]) for j in range(n)] for i in range(n)] if comp else A
        F = recognize(B)
        if F is None:
            continue
        b = len(F[0])
        sels = [[v for p in F[0] for v in p]]
        sels += [[F[0 if i < a else 1][i][0] for i in range(b)] for a in range(1,b//2+1)]
        sels += [[F[0][0][0],F[1][0][0]],[F[0][0][0],F[1][0][1]]]
        sels = sorted(map(sorted,sels),key=lambda S:(-len(S),S))
        return dict(status="complete",method="exact-matched-cocktail",block_count=b,complement=comp,
                    labelled_maxima=2+4*b+4**b-2*2**b,
                    witnesses=[dict(selected_vertices=S,subgraph_graph6=encode(A,S)) for S in sels])
    return None


def model(b):
    def coords(v):
        return v//(2*b),v//2%b,v%2
    def adj(u,v):
        s,i,t=coords(u)
        z,j,r=coords(v)
        return int((s == z and i != j) or (s != z and i == j and t == r))
    return [[adj(u,v) for v in range(4*b)] for u in range(4*b)]
