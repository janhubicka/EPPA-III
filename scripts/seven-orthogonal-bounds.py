import json,collections,sys
from pathlib import Path
from importlib.util import spec_from_file_location,module_from_spec
p=Path(__file__).with_name('seven-quadratic-bounds.py');spec=spec_from_file_location('quad',p);q=module_from_spec(spec);spec.loader.exec_module(q)
def upper(mask):
 best=None
 for comp in [0,1]:
  A=q.adj(mask^(((1<<21)-1) if comp else 0))
  rad=[x for x in range(128) if all(not q.parity(a&x) for a in A)]
  r=7-(len(rad).bit_length()-1)
  if r<4:continue
  groups=collections.defaultdict(set)
  for s in range(1,128):
   vs=[i for i in range(7) if s>>i&1];groups[len(vs),q.canon(len(vs),q.submask(A,vs))].add(s)
  orbs={s:S for S in groups.values() for s in S}
  for K in q.spaces(rad):
   if any(x.bit_count() in [1,2] for x in K):continue
   if any(not orbs[x]<=K for x in K if x):continue
   d=7-(len(K).bit_length()-1);ambient=2*d-r
   for c in [0,1]:
    def Q(x):return q.q(A,x)^(c*q.parity(x))
    if any(Q(x) for x in K):continue
    if any(Q(x) for x in rad):eps=[1,-1]
    else:eps=[1 if sum(1-2*Q(x) for x in range(128))>0 else -1]
    for e in eps:
     order=2**(ambient-1)+(1-2*c)*e*2**(ambient//2-1)-(1-c)
     cand={'order':order,'complement':bool(comp),'mode':'orthogonal-shell','rank':r,'kernel':sorted(K),'ambient':ambient,'sign':e,'qvalue':c}
     if best is None or order<best['order']:best=cand
 return best
out=[]
for z in json.load(open(sys.argv[1])):
 u=upper(z['mask']);z['orthogonal']=u;out.append(z)
def order(z):return min(z['algebraic']['order'],(z['certificate'] or {'order':999})['order'],(z['orthogonal'] or {'order':999})['order'])
hist=collections.Counter(order(z) for z in out)
print('combined',sorted(hist.items()))
print('hardest',[(z['graph6'],z['orthogonal']) for z in out if order(z)==max(hist)])
Path(sys.argv[2]).write_text(json.dumps(out))
