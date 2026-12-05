"""Same audited order-41 complement-group sample on each runner.
No census checkpoint is written. Compare the maximal orbit lists exactly
under the old certified full automorphism action, not just maximum size.
"""
import argparse, concurrent.futures, gzip, hashlib, json, os, platform, statistics, sys, time
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--solver',type=Path,required=True);p.add_argument('--source',type=Path,required=True);p.add_argument('--out',type=Path,required=True);p.add_argument('--threads',type=int,nargs='+',default=[2]);p.add_argument('--sample',type=int,default=1024);a=p.parse_args()
sys.path.insert(0,str(a.solver.resolve()))
import odd_census as D
import build_eppa_catalogue as C
from fractions import Fraction
from types import SimpleNamespace
summary=json.loads((a.source/'summary.json').read_text());assert summary['complete'] and summary['complete_graphs']==52488
rows=[]
for f in sorted(a.source.glob('shard*.jsonl.gz')):
    original=[json.loads(l) for l in gzip.open(f,'rt')]
    k=0
    while k<len(original):
        r=original[k];size=1 if r['complement_graph6']==r['host_graph6'] else 2
        group=original[k:k+size];assert len(group)==size;rows.append(group);k+=size
assert len(rows)==26272
# Stratify by degree/order of the source and include every self-complementary class.
indices={i*(len(rows)-1)//(a.sample-1) for i in range(a.sample)} | {i for i,g in enumerate(rows) if len(g)==1}
selected=[rows[i] for i in sorted(indices)];reference={r['host_graph6']:r for g in selected for r in g};codes=list(reference)
t=time.perf_counter();entries=[]
for k in range(0,len(codes),512):entries.extend(C.index(codes[k:k+512]))
groups=[g for _,g in C.group_hosts(entries,41)];index_seconds=time.perf_counter()-t
assert len(groups)==len(selected) and sum(map(len,groups))==len(codes)
manifest=hashlib.sha256(('\n'.join(codes)+'\n').encode()).hexdigest()
def rep(S,gens):return min(C.orbit(sum(1<<v for v in S),gens))
def verify(new):
    assert new['status']=='complete',new
    old=reference[new['host_graph6']];assert old['order']==new['order'] and old['edges']==new['edges'] and old['connected']==new['connected']
    gens=old['generators'];expected=[rep(w['selected_vertices'],gens) for w in old['witnesses']];actual=[rep(w['selected_vertices'],gens) for w in new['witnesses']]
    assert sorted(expected)==sorted(actual),(new['host_graph6'],expected,actual)
report={'platform':platform.platform(),'machine':platform.machine(),'cpu_count':os.cpu_count(),'groups':len(groups),'graphs':len(codes),'input_sha256':manifest,'index_seconds':index_seconds,'runs':[]}
for threads in a.threads:
    assert 1<=threads<=8
    start=time.perf_counter()
    with concurrent.futures.ThreadPoolExecutor(max_workers=threads) as pool:
        result=list(pool.map(lambda g:D.solve(g,90),groups))
    seconds=time.perf_counter()-start
    for g in result:
        for row in g:verify(row)
    report['runs'].append({'threads':threads,'seconds':seconds,'graphs_per_second':len(codes)/seconds,'all_orbits_verified':True})
    print('RUNNER_BENCHMARK',json.dumps(report['runs'][-1]),flush=True)
a.out.write_text(json.dumps(report,indent=2)+'\n');print('RUNNER_BENCHMARK_VERIFIED',json.dumps(report),flush=True)
