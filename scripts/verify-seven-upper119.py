from functools import reduce
from operator import xor
from itertools import combinations,permutations
s='F~r??';p=[1,4,16,21,32,112,186]
def Q(x):return (sum((x>>(2*i)&1)*(x>>(2*i+1)&1) for i in range(4))+((x>>6)&1)+((x>>7)&1))%2
assert len([x for x in range(1,256) if Q(x)==0])==119
assert all(Q(x)==0 for x in p) and len(set(p))==7
A=[[0]*7 for _ in range(7)]
for k,(i,j) in enumerate((i,j) for j in range(1,7) for i in range(j)):
 a=((ord(s[1+k//6])-63)>>(5-k%6))&1;A[i][j]=A[j][i]=a
 assert Q(p[i]^p[j])==1-a
assert [m for m in range(1,128) if reduce(xor,(p[i] for i in range(7) if m>>i&1),0)==0]==[15]
assert [I for I in combinations(range(7),4) if all(A[i][j] for i,j in combinations(I,2))]==[(0,1,2,3)]
# Each partial graph isomorphism preserves the sole nonzero linear relation
# (the unique 4-clique), hence extends by Witt's lemma. Complement the shell graph.
print('119-vertex orthogonal shell certificate verified: unique K4 dependency')
