"""Strictly limited orchestration adaptation of the immutable odd-census worker.
The native solver, exact source checks, EPPA routines and record validation
are left unchanged. Only source SHA admission, disjoint stride, worker count
and CLI part range are generalized. Both workers and merge run this patch.
"""
import argparse, ast, json, re
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--frozen',type=Path,required=True);p.add_argument('--preflight',type=Path,required=True);p.add_argument('--order',type=int,choices=[43,45,47],required=True);a=p.parse_args()
r=json.loads(a.preflight.read_text());counts={43:99880,45:399420,47:364724}
assert r['schema']=='eppa-odd-preflight-v1' and r['order']==a.order and r['source_graphs']==counts[a.order] and r['independent_regressions']=='passed' and r['census_started'] is False
assert re.fullmatch('[0-9a-f]{64}',r['archive_sha256'])
path=a.frozen/'eppa-tester/odd_census.py';s=path.read_text()
line=next(l for l in s.splitlines() if l.startswith('PINNED_SHA='));mapping=ast.literal_eval(line.split('=',1)[1]);assert set(mapping)=={39,41};mapping[a.order]=r['archive_sha256']
def once(x,y,num=1):
    global s
    assert s.count(x)==num,(x,s.count(x));s=s.replace(x,y)
once(line,'PINNED_SHA='+repr(mapping))
once('r["runners"]==2,"two workers required"','2<=r["runners"]<=8,"worker count outside bounded range"')
once('def tasks(gs,done,attempted,part,cap):','def tasks(gs,done,attempted,part,cap,runners=2):')
once('range(part,len(gs),2)','range(part,len(gs),runners)')
once('todo=tasks(gs,done,attempted,part,spec["pairs_per_runner"])','todo=tasks(gs,done,attempted,part,spec["pairs_per_runner"],spec["runners"])',2)
once('for part in range(2):','for part in range(spec["runners"]):')
once('choices=(0,1))','choices=range(8))')
once('require(a.part is not None,"missing worker part")','require(a.part is not None and a.part<spec["runners"],"missing or invalid worker part")')
compile(s,str(path),'exec');path.write_text(s)
print('FROZEN_PARALLEL_ORCHESTRATION',a.order,r['archive_sha256'])
