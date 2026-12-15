"""Exact maximal EPPA selections in the clique double of a crown.

Vertices (side,index,bit), b >= 3. Each fibre is a clique of size two;
between fibres edges join opposite sides at unequal indices. Closed
neighbourhood equality identifies the fibres (the crown quotient is
twin-free). Its connected bipartition and missing cross matching give
the full automorphism group: simultaneous index permutations, global
side exchange, and independent flips in each fibre.

The edge pair orbits are a same-fibre pair T and opposite sides at
different indices X. The nonedge orbits are same side at different
indices S and opposite sides at the same index M. A witness cannot mix
two pair orbits of one adjacency type.

If a selection contains T it cannot contain X. Hence it lies in a
single side, or uses both sides at just one common index (any distinct
cross indices give X). The full side and the two full matched fibres
are EPPA: their induced graphs are disjoint unions of equal cliques,
and partial isomorphisms extend via index permutations and fibre flips
in the first case, or side exchange and flips in the second.
Both are maximal: additional vertices give incompatible pair orbits.
The full side has S as well as T since b>=3. The two matched fibres
have T and M, so any outside vertex gives X and S.

Without T, there is at most one vertex per fibre. If M occurs, a third
vertex gives S as well, and the matched pair extends to both full
fibres. Otherwise all indices are distinct, and the induced graph is
complete bipartite (or independent if all vertices are on one side).
Any partial isomorphism respects or swaps the occupied side classes
on its domain, and extends by a simultaneous permutation of indices
and independent fibre flips. One-side selections extend to the full
side. Mixed selections are maximal precisely when all b indices are
used: adding a second vertex of a fibre introduces T beside X, adding
an opposite vertex of an occupied index introduces M beside S if
there is a same-side pair. For b>=3 at least one side contains two;
even when the opposite vertex joins the singleton's index, a same-side
pair already exists. The mixed transversals give floor(b/2) orbits
determined by the smaller side size. Complementation preserves
all partial isomorphisms. Recognition checks every adjacency.
"""
from itertools import combinations
from exact_double_crown import encode, decode, recognize as recognize_independent

def recognize(A):
    # Delete only the edges within exact closed-neighbourhood classes.
    n=len(A)
    if n<12 or n%4:return None
    classes={}
    for i,row in enumerate(A):
        classes.setdefault(tuple(1 if i==j else x for j,x in enumerate(row)),[]).append(i)
    if len(classes)!=n//2 or any(len(f)!=2 for f in classes.values()):return None
    B=[row[:] for row in A]
    for u,v in classes.values():B[u][v]=B[v][u]=0
    F=recognize_independent(B)
    if F is None:return None
    labels={v:(s,i) for s in range(2) for i,f in enumerate(F[s]) for v in f}
    if len(labels)!=n:return None
    for u,v in combinations(range(n),2):
        s,i=labels[u];t,j=labels[v]
        if A[u][v]!=int((s==t and i==j) or (s!=t and i!=j)):return None
    return F

def solve(code):
    A=decode(code);n=len(A)
    for comp in (False,True):
        B=[[int(i!=j and not A[i][j]) for j in range(n)] for i in range(n)] if comp else A
        F=recognize(B)
        if F is None:continue
        b=len(F[0])
        sels=[[v for f in F[0] for v in f],F[0][0]+F[1][0]]
        sels += [[F[0 if i<a else 1][i][0] for i in range(b)] for a in range(1,b//2+1)]
        sels=sorted(map(sorted,sels),key=lambda S:(-len(S),S))
        return dict(status="complete",method="exact-clique-double-crown",crown_size=b,complement=comp,
                    labelled_maxima=2+b+4**b-2*2**b,
                    witnesses=[dict(selected_vertices=S,subgraph_graph6=encode(A,S)) for S in sels])
    return None

def model(b):
    return [[int(u!=v and ((u//(2*b)==v//(2*b) and u//2%b==v//2%b) or (u//(2*b)!=v//(2*b) and u//2%b!=v//2%b))) for v in range(4*b)] for u in range(4*b)]
