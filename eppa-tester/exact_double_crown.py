"""Exact maximal EPPA selections for the independent double of a crown.

Let vertices be (side, index, twin), side,twin in {0,1}, index in [b],
b>=3. Edges join opposite sides with distinct indices. The twin fibres
are precisely the open-neighbourhood classes. The connected quotient is
a crown, so its bipartition and missing cross matching are invariant.
Its automorphisms are simultaneous index permutations and side exchange;
each fibre independently admits a twin exchange. These generate the
full ambient automorphism group.

The three nonedge orbits are same fibre, opposite sides with the same
index, and same side with different indices. Every selection admitting
extension of all partial isomorphisms can use at most one nonedge orbit.

* If it uses a same-fibre pair, all other vertices must lie in a
  single opposite-side fibre with a different index (otherwise a
  different nonedge orbit occurs). The unique maximal type is two
  full adjacent fibres. It induces K_2,2, and all partial isomorphisms
  extend by side exchange, index permutations and independent flips.
* A matched opposite-side nonedge cannot coexist with a third vertex
  without a different nonedge orbit. It is maximal and EPPA.
* Otherwise every index occurs at most once. The selection induces a
  complete bipartite graph or independent set. Every partial
  isomorphism respects or swaps the side partition on its domain
  (if one side only is used, choose a compatible global side exchange);
  distinct indices can be mapped by a single index permutation.
  Independent flips finish the extension. These transversals are
  maximal exactly when they use every index. The marked orbits are
  distinguished by the smaller side size, 0..floor(b/2).

A clique can be extended into a pair of full adjacent fibres, so
there are no extra maximal types. Complementation preserves all
partial isomorphisms and ambient automorphisms. Recognition checks
every source-labelled pair, not merely parameters.
"""
from itertools import combinations

def encode(A,S=None):
    if S is None:S=list(range(len(A)))
    n=len(S)
    if not 0<=n<63:raise ValueError("unsupported graph6 order")
    bits=[int(A[S[i]][S[j]]) for j in range(n) for i in range(j)]
    bits.extend([0]*((-len(bits))%6))
    return chr(n+63)+''.join(chr(63+sum(v<<(5-k) for k,v in enumerate(bits[i:i+6]))) for i in range(0,len(bits),6))

def decode(code):
    if not code or not 63<=ord(code[0])<126 or any(not 63<=ord(v)<=126 for v in code):
        raise ValueError("unsupported graph6 code")
    n=ord(code[0])-63
    if len(code)!=1+(n*(n-1)//2+5)//6:raise ValueError("graph6 length")
    A=[[0]*n for _ in range(n)]
    k=0
    for j in range(n):
        for i in range(j):
            A[i][j]=A[j][i]=((ord(code[1+k//6])-63)>>(5-k%6))&1
            k+=1
    if encode(A)!=code:raise ValueError("graph6 padding")
    return A

def recognize(A):
    n=len(A)
    if n<12 or n%4:return None
    b=n//4
    classes={}
    for i,row in enumerate(A):classes.setdefault(tuple(row),[]).append(i)
    fibres=list(classes.values())
    if len(fibres)!=2*b or any(len(f)!=2 for f in fibres):return None
    Q=[[A[f[0]][g[0]] for g in fibres] for f in fibres]
    sides={0:0};todo=[0]
    for i in todo:
        for j,e in enumerate(Q[i]):
            if not e:continue
            if j in sides:
                if sides[j]==sides[i]:return None
            else:sides[j]=1-sides[i];todo.append(j)
    if len(sides)!=2*b:return None
    L=[i for i in sides if sides[i]==0];R=[i for i in sides if sides[i]==1]
    if len(L)!=b or len(R)!=b:return None
    matches=[[j for j in R if not Q[i][j]] for i in L]
    if any(len(m)!=1 for m in matches) or len({m[0] for m in matches})!=b:return None
    F=[[fibres[i] for i in L],[fibres[m[0]] for m in matches]]
    labels={v:(s,i) for s in range(2) for i in range(b) for v in F[s][i]}
    if len(labels)!=n:return None
    for u,v in combinations(range(n),2):
        s,i=labels[u];t,j=labels[v]
        if A[u][v]!=int(s!=t and i!=j):return None
    return F

def solve(code):
    A=decode(code);n=len(A)
    for comp in (False,True):
        B=[[int(i!=j and not A[i][j]) for j in range(n)] for i in range(n)] if comp else A
        F=recognize(B)
        if F is None:continue
        b=len(F[0])
        sels=[sorted(F[0][i][0] if i<a else F[1][i][0] for i in range(b)) for a in range(b//2+1)]
        sels += [sorted([F[0][0][0],F[1][0][0]]),sorted(F[0][0]+F[1][1])]
        return dict(status="complete",method="exact-double-crown",crown_size=b,complement=comp,
                    labelled_maxima=4**b+b*(b-1)+4*b,
                    witnesses=[dict(selected_vertices=S,subgraph_graph6=encode(A,S)) for S in sorted(sels,key=lambda S:(-len(S),S))])
    return None

def model(b):
    n=4*b
    return [[int(u//(2*b)!=v//(2*b) and (u%(2*b))//2!=(v%(2*b))//2) for v in range(n)] for u in range(n)]
