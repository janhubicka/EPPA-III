#!/usr/bin/env python3
"""Bounded order-49 solver pilot and independent release readback.

Only selected, globally pinned source-mask ordinals are solved. The existing
odd-order solver and record validator handle one-record self-complementary
groups. No Git checkpoints, fabricated rows, or Pages writes.
"""
import argparse, gzip, hashlib, json, os, time, zipfile
from collections import Counter, defaultdict
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
import build_eppa_catalogue as C
import odd_census as O
import order32_pilot as P

MASK_SHA = "c56d76c05a57ff62a56e1b80c4c09b29aaf7cc8bde40a57595937f506b907aef"
CANONICAL_SHA = "17a8d98701e27e6da9e809286057b281915cdfafee6604996a8b5e3f2fcf23ab"
SOLVER = "1d2b46c74aae8343dac3fc66bebd38a9e78d2cba"
FULL = (1 << 24) - 1
P.N = 49

def check(ok, msg):
    if not ok:
        raise ValueError(msg)

def sha(b): return hashlib.sha256(b).hexdigest()
def json_bytes(x): return (json.dumps(x, sort_keys=True, separators=(",", ":"))+"\n").encode("ascii")
def lines(rows): return b"".join(json_bytes(r) for r in rows)

def read_source(path):
    raw = path.read_bytes()
    check(sha(raw) == MASK_SHA, "wrong source mask stream")
    specs = []
    for line in raw.splitlines():
        g,a,b = line.decode("ascii").split()
        a,b = int(a),int(b)
        check(g in ("C","E") and 0 <= a <= b <= FULL and a.bit_count()+b.bit_count()==24,
              "bad mask group")
        specs.append((g,a,b))
    check(len(specs)==408410 and sum(a==b for g,a,b in specs)==90
          and len(set(specs))==len(specs), "bad source coverage")
    return specs

def read_request(path):
    raw=path.read_bytes(); q=json.loads(raw)
    check(q==dict(schema="eppa-order49-pilot-request-v1",order=49,pass_number=1,
          frozen_solver=SOLVER,source_mask_sha256=MASK_SHA,
          canonical_pairs_sha256=CANONICAL_SHA,source_graphs=816730,source_work_units=408410,
          source_singletons=90,groups=128,singletons=8,seconds=600,host_timeout=90,
          threads=2,release_tag="order49-pilot-checkpoint-v1",
          prior_regression_run=51133178258,solve_authorized=True,
          raw_git_storage=False,pages_write=False), "wrong or stale pilot request")
    return q,raw

def plan(specs,q):
    # Stratify the real source across degrees instead of testing only easy
    # low-degree examples. Interleave selected singleton and proper groups.
    buckets=defaultdict(list); singles=[]
    for i,(_,a,b) in enumerate(specs):
        if a==b: singles.append(i)
        else: buckets[min(a.bit_count(),b.bit_count())].append(i)
    key=lambda i: hashlib.sha256(("order49-pilot-v1:"+str(i)).encode()).digest()
    singles=sorted(singles,key=key)[:q["singletons"]]
    for v in buckets.values(): v.sort(key=key)
    positions={d:0 for d in buckets}; proper=[]
    while len(proper)<q["groups"]-len(singles):
        for d in sorted(buckets):
            if positions[d]<len(buckets[d]) and len(proper)<q["groups"]-len(singles):
                proper.append(buckets[d][positions[d]]);positions[d]+=1
    # Start with a singleton and spread the rest through the proper pairs.
    chosen=[]
    for j,i in enumerate(proper):
        if j%15==0 and singles: chosen.append(singles.pop(0))
        chosen.append(i)
    chosen+=singles
    check(len(chosen)==q["groups"] and len(set(chosen))==len(chosen)
          and sum(specs[i][1]==specs[i][2] for i in chosen)==q["singletons"],"bad pilot plan")
    return chosen

def neg(v): return ((7-v//7)%7)*7+(7-v%7)%7
rep={};k=0
for v in range(1,49):
    if v<neg(v): rep[v]=rep[neg(v)]=k;k+=1
check(k==24,"wrong inverse-pair table")
def positions(g):
    out=[]
    for j in range(1,49):
        for i in range(j):
            if g=="C": d=j-i;z=min(d,49-d)-1
            else: d=((j//7-i//7)%7)*7+(j%7-i%7)%7;z=rep[d]
            out.append(z)
    return out
bits={g:positions(g) for g in ("C","E")}
def g6(g,mask):
    p=bits[g]
    return "p"+"".join(chr(63+sum(1<<(5-j) for j,z in enumerate(p[i:i+6]) if mask>>z&1))
                       for i in range(0,len(p),6))

def index_groups(specs,ordinals):
    codes=[]; lengths=[]
    for i in ordinals:
        g,a,b=specs[i]
        codes.extend(g6(g,z) for z in ((a,) if a==b else (a,b)))
        lengths.append(1 if a==b else 2)
    native=C.index(codes);result=[];off=0;seen=set()
    for i,n in zip(ordinals,lengths):
        group=native[off:off+n];off+=n
        g,a,b=specs[i]
        for x,m in zip(group,(a,) if n==1 else (a,b)):
            P.checked_index(x,2*m.bit_count())
            check(x["edges"]==49*m.bit_count() and
                  sorted(x["lab"])==list(range(49)) and
                  sorted(x["complement_lab"])==list(range(49)), "wrong native index")
            check(x["canonical"] not in seen,"duplicate canonical class")
            seen.add(x["canonical"])
        check(group[0]["canonical"]==group[-1]["complement_canonical"]
              and group[-1]["canonical"]==group[0]["complement_canonical"]
              and (group[0]["canonical"]==group[-1]["canonical"])==(n==1),
              "wrong source complement group")
        # Use the frozen production ordering: sparse, then canonical, then label.
        grouped=list(C.group_hosts(group,49))
        check(len(grouped)==1 and len(grouped[0][1])==n,"wrong production grouping")
        result.append(dict(ordinal=i,rows=grouped[0][1]))
    check(off==len(native),"index coverage")
    return result

def validate_records(groups,records):
    cache={}
    for r in records:
        check(r["host_graph6"] not in cache,"duplicate result label")
        cache[r["host_graph6"]]=r
    check(set(cache)=={x["graph6"] for g in groups for x in g["rows"]},"result coverage")
    statuses=Counter(); group_statuses=Counter()
    for g in groups:
        state=O.group_state(g["rows"],cache)
        check(state in O.STATUSES,"missing group state")
        group_statuses[state]+=1;statuses[state]+=len(g["rows"])
    return dict(statuses),dict(group_statuses)

def packed(raw): return gzip.compress(raw,compresslevel=5,mtime=0)
def descriptor(b,raw):
    return dict(bytes=len(b),sha256=sha(b),raw_bytes=len(raw),raw_sha256=sha(raw))

def solve(q,qraw,specs,archive):
    ordinals=plan(specs,q); indexed=index_groups(specs,ordinals)
    start=time.monotonic(); deadline=start+q["seconds"]
    submitted=0; finished={}
    with ThreadPoolExecutor(max_workers=q["threads"]) as pool:
        active={}
        def fill():
            nonlocal submitted
            while len(active)<q["threads"] and submitted<len(indexed):
                remaining=deadline-time.monotonic()
                if remaining<0.25: return
                i=submitted;submitted+=1
                active[pool.submit(O.solve,indexed[i]["rows"],min(q["host_timeout"],remaining))]=i
        fill()
        while active:
            ready,_=wait(active,return_when=FIRST_COMPLETED)
            for future in ready: finished[active.pop(future)]=future.result()
            fill()
    check(sorted(finished)==list(range(submitted)) and submitted>0,"non-prefix pilot")
    groups=indexed[:submitted];records=[r for i in range(submitted) for r in finished[i]]
    statuses,group_statuses=validate_records(groups,records)
    raw=lines(records);idx=lines(groups);rawz=packed(raw);idxz=packed(idx)
    manifest=dict(schema="eppa-order49-pilot-checkpoint-v1",order=49,pass_number=1,
        source_mask_sha256=MASK_SHA,canonical_pairs_sha256=CANONICAL_SHA,
        frozen_solver=SOLVER,solver_sha256=sha((C.HERE/"eppa").read_bytes()),
        index_binary_sha256=sha((C.HERE/"graph-index").read_bytes()),
        request_sha256=sha(qraw),run_id=int(os.environ["GITHUB_RUN_ID"]),head_sha=os.environ["GITHUB_SHA"],
        planned_ordinals=ordinals,attempted_ordinals=ordinals[:submitted],
        attempted_groups=submitted,stored_graphs=len(records),
        complete_graphs=statuses.get("complete",0),complete_groups=group_statuses.get("complete",0),
        statuses=statuses,group_statuses=group_statuses,
        singleton_groups=sum(len(g["rows"])==1 for g in groups),
        elapsed_seconds=round(time.monotonic()-start,3),complete=False,
        files={"results.jsonl.gz":descriptor(rawz,raw),"source-groups.jsonl.gz":descriptor(idxz,idx)})
    with zipfile.ZipFile(archive,"x",compression=zipfile.ZIP_DEFLATED) as z:
        for name,data in {"manifest.json":json_bytes(manifest),"request.json":qraw,
            "results.jsonl.gz":rawz,"source-groups.jsonl.gz":idxz}.items():
            info=zipfile.ZipInfo(name,date_time=(1980,1,1,0,0,0));info.compress_type=zipfile.ZIP_DEFLATED
            z.writestr(info,data,compresslevel=6)
    print("ORDER49_SOLVER_PILOT",json.dumps({k:manifest[k] for k in ("attempted_groups","stored_graphs","complete_graphs","complete_groups","statuses","singleton_groups","elapsed_seconds")}),flush=True)

def restore(q,qraw,specs,archive):
    with zipfile.ZipFile(archive) as z:
        check(set(z.namelist())=={"manifest.json","request.json","results.jsonl.gz","source-groups.jsonl.gz"}
              and len(z.namelist())==4 and z.testzip() is None,"archive inventory")
        m=json.loads(z.read("manifest.json"))
        check(m["schema"]=="eppa-order49-pilot-checkpoint-v1" and m["order"]==49
              and m["pass_number"]==1 and m["complete"] is False
              and m["source_mask_sha256"]==MASK_SHA and m["canonical_pairs_sha256"]==CANONICAL_SHA
              and m["frozen_solver"]==SOLVER and m["request_sha256"]==sha(qraw)
              and z.read("request.json")==qraw and m["run_id"]==int(os.environ["GITHUB_RUN_ID"])
              and m["head_sha"]==os.environ["GITHUB_SHA"],"checkpoint provenance")
        check(all(len(m[k])==64 and all(c in "0123456789abcdef" for c in m[k])
                  for k in ("solver_sha256","index_binary_sha256")),"missing binary digests")
        actual={}
        for name in ("results.jsonl.gz","source-groups.jsonl.gz"):
            b=z.read(name); raw=gzip.decompress(b)
            check(descriptor(b,raw)==m["files"][name],"packed/raw checksum mismatch")
            actual[name]=[json.loads(line) for line in raw.splitlines()]
        ordinals=plan(specs,q); n=m["attempted_groups"]
        check(0<n<=len(ordinals) and m["planned_ordinals"]==ordinals
              and m["attempted_ordinals"]==ordinals[:n],"invalid checkpoint ordinals")
        groups=index_groups(specs,ordinals[:n])
        check(actual["source-groups.jsonl.gz"]==groups,"source/index round-trip mismatch")
        rows=actual["results.jsonl.gz"];stats,gstats=validate_records(groups,rows)
        check(stats==m["statuses"] and gstats==m["group_statuses"] and len(rows)==m["stored_graphs"]
              and stats.get("complete",0)==m["complete_graphs"]
              and gstats.get("complete",0)==m["complete_groups"]
              and sum(len(g["rows"])==1 for g in groups)==m["singleton_groups"],"checkpoint counts")
    receipt=dict(schema="eppa-order49-pilot-restore-v1",run_id=m["run_id"],head_sha=m["head_sha"],
        archive_bytes=archive.stat().st_size,archive_sha256=sha(archive.read_bytes()),
        exact_packed_raw_metadata=True,exact_source_labels=True,complements_checked=True,
        attempted_groups=m["attempted_groups"],complete_groups=m["complete_groups"],
        stored_graphs=m["stored_graphs"],complete_graphs=m["complete_graphs"],
        statuses=stats,singleton_groups=m["singleton_groups"],solver_sha256=m["solver_sha256"],
        file_inventory=m["files"])
    print("ORDER49_CHECKPOINT_RESTORED",json.dumps(receipt,sort_keys=True),flush=True)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode",choices=("solve","restore"))
    p.add_argument("--request",type=Path,required=True)
    p.add_argument("--pairs",type=Path,required=True)
    p.add_argument("--archive",type=Path,required=True)
    a=p.parse_args()
    q,qraw=read_request(a.request);specs=read_source(a.pairs)
    if a.mode=="solve": solve(q,qraw,specs,a.archive)
    else: restore(q,qraw,specs,a.archive)
if __name__=="__main__": main()
