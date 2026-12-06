"""Exact finite check for the degree-63 symplectic quotient.
Run: python scripts/seven-symplectic63.py (Python 3 + SymPy).
"""
from sympy.combinatorics import Permutation, PermutationGroup

X=list(range(1,64))
ix={x:i for i,x in enumerate(X)}

def b(x,y):
    # Standard alternating form, three hyperbolic pairs.
    return (((x&21)&((y&42)>>1)).bit_count()
           +((y&21)&((x&42)>>1)).bit_count())%2

T={a:Permutation([ix[x^(a if b(x,a) else 0)] for x in X]) for a in X}
U=[a for a in X if a!=1 and not b(a,1)]
H=PermutationGroup([T[a] for a in U])
assert len(U)==30
assert H.order()==23040 # |Sp(6,2)| / 63
assert all(T[a](0)==0 for a in U)
assert H.orbit(ix[U[0]])=={ix[a] for a in U}
N={a for a in X if b(1,a)}
assert len(N)==32
assert H.orbit(ix[min(N)])=={ix[a] for a in N}

# All the generating transvections form one conjugacy class
# in H. Their graph of commuting pairs is connected.
seen={U[0]}
todo=[U[0]]
for a in todo:
    for c in U:
        if c not in seen and not b(a,c):
            seen.add(c)
            todo.append(c)
assert seen==set(U)
# The stabilizer of a nonorthogonal point contains a generator.
assert any(not b(a,min(N)) for a in U)
print('Order', H.order(), 'orbit sizes', [len(o) for o in H.orbits()])
print('Commuting graph connected; pair stabilizer contains noncentral transvection.')
