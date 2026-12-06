import importlib.util,itertools,random
from pathlib import Path
def load(name):
 spec=importlib.util.spec_from_file_location(name,Path(__file__).with_name(name+'.py'));m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
b2=load('six-block2-lifts');b3=load('six-block3-lifts');b5=load('six-block5-lifts')
rng=random.Random(42)
for p in [2,3,5]:
 for n in range(1,6):
  for trial in range(20):
   rows=[[rng.randrange(p) for _ in range(n)] for _ in range(rng.randrange(8))]
   expected={v for v in itertools.product(range(p),repeat=n) if all(sum(x*y for x,y in zip(v,r))%p==0 for r in rows)}
   if p==2:
    actual={tuple(x>>i&1 for i in range(n)) for x in b2.combinations_xor(b2.kernel([sum(x<<i for i,x in enumerate(r)) for r in rows],n))}
   elif p==3:
    a=[(sum((x==1)<<i for i,x in enumerate(r)),sum((x==2)<<i for i,x in enumerate(r))) for r in rows]
    vals,_=b3.kernel3(a,n);actual={tuple((x>>i&1)+2*(y>>i&1) for i in range(n)) for x,y in vals}
   else: vals,_=b5.kernel(rows,n,p);actual={tuple(x) for x in vals}
   assert actual==expected,(p,n,rows)
for q in [4,8,16,25,27]:
 a,m,_=b2.field(q)
 for x,y,z in itertools.product(range(q),repeat=3):
  assert a(a(x,y),z)==a(x,a(y,z))
  assert m(m(x,y),z)==m(x,m(y,z))
  assert m(x,a(y,z))==a(m(x,y),m(x,z))
print('300 brute-force linear-space tests and all finite-field identities passed')
