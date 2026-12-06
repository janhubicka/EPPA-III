"""Pinned PrimGrp verification for the order-99 exclusion.
The accompanying proof uses the transversal and pointwise-block lemmas.
"""
import itertools,re,hashlib,sys
from pathlib import Path
from sympy.combinatorics import Permutation,PermutationGroup
raw=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(raw).hexdigest()=="4cb4d4e71f7949c267f06e97dacfbab3164888b69e770551adfc85fc64c5647d"
source=raw.decode()
def rows(n):return [x.removesuffix(',') for x in re.search(r'PRIMGRP\['+str(n)+r'\]:=\[([\s\S]*?)\n\];',source)[1].strip().splitlines()]
assert rows(99)==['["Alt"]','["Sym"]']
assert rows(33)==['["PSL",2,32]','["PGammaL",2,32]','["Alt"]','["Sym"]']
assert len(rows(9))==11 and rows(9)[-4:]==['["PSL",2,8]','["PGammaL",2,8]','["Alt"]','["Sym"]']
assert all('Z(3)^0*' in r for r in rows(9)[:7])
assert len(rows(11))==8 and rows(11)[-2:]==['["Alt"]','["Sym"]']
assert all(x.startswith('["Prime"') for x in rows(11)[:4])
for line,order in zip(rows(11)[4:6],[660,7920]):
 g=line[line.rfind(',[')+2:-2]
 # The generator list contains a comma separating the two permutations.
 def perm(s):
  p=list(range(11))
  for c in re.findall(r'\(([^()]*)\)',s):
   a=[int(i)-1 for i in c.split(',')]
   for x,y in zip(a,a[1:]+a[:1]):p[x]=y
  return Permutation(p)
 gens=[perm(x) for x in re.split(r'(?<=\)),(?=\()',g)]
 P=PermutationGroup(gens);assert P.order()==order
 maxfix=max(sum(x(i)==i for i in range(11)) for x in P.generate_schreier_sims() if not x.is_Identity)
 assert maxfix<5
 print(order,'maximum fixed points',maxfix)
print('Primitive order 99 and quotient degrees 9,11,33 verified.')

for n in [34,51,99,106]:
 assert rows(n)==['["Alt"]','["Sym"]']
for n in [53,101,103,107]:
 assert rows(n)[-2:]==['["Alt"]','["Sym"]'] and all(x.startswith('["Prime"') for x in rows(n)[:-2])
assert rows(104)==['["PSL",2,103]','["PGL",2,103]','["Alt"]','["Sym"]']
assert rows(20)==['["PSL",2,19]','["PGL",2,19]','["Alt"]','["Sym"]']
assert len(rows(17))==10 and all(x.startswith('["Prime"') for x in rows(17)[:5]) and rows(17)[-2:]==['["Alt"]','["Sym"]']
assert len(rows(26))==7 and all('2,25' in x for x in rows(26)[:-2])
assert len(rows(25))==28 and all('Z(5)^0*' in x for x in rows(25)[:22]) and all('["4c"' in x for x in rows(25)[22:26])
assert len(rows(10))==9 and rows(10)[:2]==['["sets",["Alt",5],2]','["sets",["Sym",5],2]']
assert len(rows(8))==7 and all('Z(2)^0*' in x for x in rows(8)[:3])
assert len(rows(13))==9 and rows(13)[-3:]==['["PSL",3,3]','["Alt"]','["Sym"]']
assert len(rows(15))==6 and rows(15)[1:3]==['["sets",["Alt",6],2]','["sets",["Sym",6],2]']
print('Additional order 100--107 catalogue cases verified.')
