"""Independent exact group comparison on the faithful original-vertex action."""
import collections, functools, json, statistics, sys
from sympy.combinatorics import Permutation, PermutationGroup
METHODS=['nauty','nautyCanon','dejavu','dejavuStrong']
@functools.lru_cache(maxsize=8192)
def exact_order(gens):
    if not gens:return 1
    return int(PermutationGroup([Permutation(list(g)) for g in gens]).order())
def quantile(xs,q):
    a=sorted(xs);return a[round(q*(len(a)-1))]
rows=collections.defaultdict(list)
for line in open(sys.argv[1]):
    r=json.loads(line);rows[r['id']].append(r)
assert rows and all(len(rs)==3 and {r['repeat'] for r in rs}=={0,1,2} for rs in rows.values())
by=collections.defaultdict(list)
for id,rs in rows.items():
    kind,n,_=id.split('-');n=int(n)
    records=[]
    for r in rs:
        ref=exact_order(tuple(tuple(g) for g in r['nauty']['gens']))
        assert exact_order(tuple(tuple(g) for g in r['nautyCanon']['gens']))==ref
        for method in METHODS:
            a=r[method];a['order']=exact_order(tuple(tuple(g) for g in a.pop('gens')))
            # Every generator was checked against all graph edges and colours
            # in C++; order equality now proves equality of the generated groups.
            assert a['order']<=ref and ref%a['order']==0,(id,method,ref,a['order'])
            a['equal']=a['order']==ref
            if a['det'] and not a['limited']:assert a['equal'],(id,method,ref,a['order'])
        records.append(r)
    by[(kind,n)].append(records);by[(kind,0)].append(records)
result=[]
for (kind,n),cases in sorted(by.items()):
    out={'kind':kind,'order':n,'cases':len(cases),'runs':3*len(cases),'methods':{}}
    for method in METHODS:
        med=[statistics.median(r[method]['us'] for r in rs) for rs in cases]
        base=[statistics.median(r['nauty']['us'] for r in rs) for rs in cases]
        det=sum(r[method]['det'] and not r[method]['limited'] for rs in cases for r in rs)
        hybrid=[statistics.median(r[method]['us']+(0 if r[method]['det'] and not r[method]['limited'] else r['nauty']['us']) for r in rs) for rs in cases]
        out['methods'][method]={'medianUs':statistics.median(med),'p95Us':quantile(med,.95),'totalMedianUs':sum(med),'speedupVsNauty':sum(base)/sum(med),'deterministicRuns':det,'equalRuns':sum(r[method]['equal'] for rs in cases for r in rs),'limitedRuns':sum(r[method]['limited'] for rs in cases for r in rs),'hybridSpeedupVsNauty':sum(base)/sum(hybrid)}
    result.append(out)
report={'schema':'eppa-dejavu-benchmark-v1','dejavu':'2.1 (89365be6a1c080f5795a4d8e7bfd5b8133cdaaef)','repeats':3,'errorBound':40,'source':'independently verified complete semantic archives, deterministic population and action sample','results':result}
with open(sys.argv[2],'w') as f:json.dump(report,f,indent=2);f.write('\n')
print('DEJAVU_BENCHMARK_VERIFIED',json.dumps(report,separators=(',',':')))
