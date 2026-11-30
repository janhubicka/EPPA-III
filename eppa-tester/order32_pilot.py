#!/usr/bin/env python3
"""Bounded degree-paired order-32 census, using original source labellings.

A pilot can request a reproducibly shuffled prefix of each valency.
Result files contain only attempted pairs, and never claim that a missing
graph is a negative result. The compressed shards can grow on later passes.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from fractions import Fraction
import gzip, hashlib, json, math, os, re, subprocess, tarfile, time, urllib.request
from pathlib import Path
from types import SimpleNamespace
import build_eppa_catalogue as C
from extend_order import pending_rows, validate_cached
from graph6_selection import Graph6Selection

N=32
MD5="16a56f498afa4fb9cd63a7e8d9e0f297"
COUNTS=[1,1,4,17,80,313,993,2603,5874,11716,20752,32896,47316,61849,73810,80476]
assert 2*sum(COUNTS)==C.COUNTS[N]==677402
SOURCE="https://zenodo.org/records/4010122/files/alltrans32.tar"
SHARD=512
class Budget(Exception): pass

def digest_file(path,algorithm="sha256"):
    h=hashlib.new(algorithm)
    with path.open("rb") as f:
        for chunk in iter(lambda:f.read(1<<20),b""):h.update(chunk)
    return h.hexdigest()

def fetch(path,*,max_bytes=50_000_000):
    if path.exists() and digest_file(path,"md5")==MD5:return
    path.parent.mkdir(parents=True,exist_ok=True)
    tmp=path.with_suffix(".part")
    for url in (SOURCE+"?download=1",f"https://zenodo.org/api/records/4010122/files/alltrans{N}.tar/content"):
        try:
            with urllib.request.urlopen(urllib.request.Request(url,headers={"User-Agent":"EPPA-III bounded order32/1"}),timeout=45) as r,tmp.open("wb") as f:
                total=0
                for chunk in iter(lambda:r.read(1<<20),b""):
                    total+=len(chunk)
                    if total>max_bytes:raise ValueError("unexpected archive size")
                    f.write(chunk)
            if digest_file(tmp,"md5")!=MD5:raise ValueError("archive checksum mismatch")
            os.replace(tmp,path);return
        except Exception as e:print("source download attempt:",e,flush=True)
    raise RuntimeError("unable to obtain checksum-pinned source archive")

def source_codes(path):
    """Validate complete source counts without building all graph objects."""
    by={}
    with tarfile.open(path,"r:*") as tar:
        for m in tar.getmembers():
            match=re.fullmatch(r"alltrans32_k=(\d+)(\.gz)?",Path(m.name).name)
            if not m.isfile() or not match:continue
            d=int(match[1])
            if d not in range(N) or d in by:raise ValueError("duplicate/invalid valency member")
            raw=tar.extractfile(m).read()
            if match[2]:raw=gzip.decompress(raw)
            codes=[s.strip().removeprefix(b">>graph6<<") for s in raw.splitlines() if s.strip() and s.strip()!=b">>graph6<<"]
            if len(codes)!=COUNTS[min(d,31-d)] or len(set(codes))!=len(codes):raise ValueError(f"wrong valency count: {d}")
            if any(len(s)!=84 or s[:1]!=b"_" or any(c<63 or c>126 for c in s) or (s[-1]-63)&3 for s in codes):raise ValueError("invalid graph6 source line")
            by[d]=[s.decode("ascii") for s in codes]
    if set(by)!=set(range(N)):raise ValueError("missing valency member")
    return by

def rank_codes(codes):
    # Stable across Python versions, source order and future larger prefixes.
    return sorted(codes,key=lambda s:(hashlib.sha256(s.encode("ascii")).digest(),s))

def indexed_batches(codes,deadline):
    for i in range(0,len(codes),512):
        remaining=deadline-time.monotonic()
        if remaining<0.5:raise Budget()
        part=codes[i:i+512]
        try:
            p=subprocess.run([str(C.HERE/"graph-index")],input="\n".join(part)+"\n",text=True,
                capture_output=True,check=True,timeout=min(30,remaining))
        except subprocess.TimeoutExpired:raise Budget()
        rows=[json.loads(s) for s in p.stdout.splitlines()]
        if [x["graph6"] for x in rows]!=part:raise ValueError("native index order mismatch")
        yield from rows

def checked_index(x,d):
    if x["edges"]!=N*d//2 or len(x["lab"])!=N:raise ValueError("wrong valency")
    seen={0};todo=[0]
    for v in todo:
        for g in x["generators"]:
            if g[v] not in seen:seen.add(g[v]);todo.append(g[v])
    if len(seen)!=N:raise ValueError("nontransitive source graph")

def match_groups(sparse,dense,d,deadline):
    indexed={}
    for x in indexed_batches(sparse,deadline):
        checked_index(x,d)
        if x["canonical"] in indexed:raise ValueError("duplicate sparse isomorphism class")
        indexed[x["canonical"]]=x
    partners={}
    for x in indexed_batches(dense,deadline):
        k=x["complement_canonical"]
        if k in indexed:
            if k in partners:raise ValueError("duplicate dense complement")
            checked_index(x,N-1-d);partners[k]=x
    if set(partners)!=set(indexed):raise ValueError("complement missing from source")
    # Retain the exact original labellings of both graphs.
    by_code={}
    for k,x in indexed.items():
        y=partners[k]
        if y["canonical"]!=x["complement_canonical"]:raise ValueError("wrong complement")
        by_code[x["graph6"]]=[x,y]
    return [by_code[s] for s in sparse]

def read_saved(root,d,rank):
    directory=root/f"degree{d:02d}";directory.mkdir(parents=True,exist_ok=True)
    cache={}
    for path in sorted(directory.glob("shard*.jsonl.gz")):
        with gzip.open(path,"rt",encoding="ascii") as f:
            for line in f:
                r=json.loads(line)
                if r["computed_from"] not in rank:raise ValueError("saved source is not in pinned census")
                cache[r["host_graph6"]]=r
    journal=directory/"journal.jsonl"
    if journal.exists():
        for line in journal.read_text(encoding="ascii").splitlines():
            try:r=json.loads(line)
            except ValueError:continue
            if r["computed_from"] not in rank:raise ValueError("invalid journal source")
            cache[r["host_graph6"]]=r
    return directory,journal,cache

def compact(directory,journal,cache,rank):
    shards={}
    for r in cache.values():shards.setdefault(rank[r["computed_from"]]//SHARD,[]).append(r)
    for j,rows in shards.items():
        path=directory/f"shard{j:04d}.jsonl.gz";tmp=path.with_suffix(".tmp")
        raw="".join(json.dumps(r,separators=(",",":"))+"\n" for r in sorted(rows,key=lambda r:(rank[r["computed_from"]],r["host_graph6"]))).encode("ascii")
        with tmp.open("wb") as f:
            with gzip.GzipFile(filename="",mode="wb",fileobj=f,mtime=0,compresslevel=5) as gz:gz.write(raw)
        os.replace(tmp,path)
    journal.unlink(missing_ok=True)

def complete_sources(cache):
    by={}
    for r in cache.values():by.setdefault(r["computed_from"],[]).append(r)
    complete=set()
    for s,rows in by.items():
        if len(rows)!=2 or any(r["status"]!="complete" or r.get("minimum_vertices")!=1 or not r.get("witnesses") for r in rows):continue
        a,b=rows
        if a["complement_graph6"]!=b["host_graph6"] or b["complement_graph6"]!=a["host_graph6"]:raise ValueError("broken saved complement pair")
        if sorted(len(w["selected_vertices"]) for w in a["witnesses"])!=sorted(len(w["selected_vertices"]) for w in b["witnesses"]):raise ValueError("inconsistent saved maxima")
        for r in rows:
            H=Graph6Selection(r["host_graph6"]);seen=set()
            if H.order!=r["order"]:raise ValueError("wrong saved host order")
            for w in r["witnesses"]:
                S=w["selected_vertices"]
                if H.induced(S)!=w["subgraph_graph6"] or tuple(S) in seen:raise ValueError("invalid saved selection")
                seen.add(tuple(S))
        complete.add(s)
    return complete

def run_degree(root,by,d,limit,deadline,jobs,timeout):
    start=time.monotonic();ranked=rank_codes(by[d]);rank={s:i for i,s in enumerate(ranked)}
    directory,journal,cache=read_saved(root,d,rank)
    before=complete_sources(cache)
    requested=ranked[:min(limit or len(ranked),len(ranked))]
    todo=[s for s in requested if s not in before]
    # First attempt pending sources; then retry earlier failures.
    attempted_before={r["computed_from"] for r in cache.values()}
    # Solve the diagnosed order-36 crown first; its exact shortcut is regression-gated.
    # Keep the existing order for all other sources.
    todo.sort(key=lambda s:(s not in C.exact_double_families.ORDER36_CROWN_CODES,s in attempted_before,rank[s]))
    index_time=0;attempts=0;state="complete"
    try:
        if todo:
            tick=time.monotonic()
            groups=match_groups(todo,by[N-1-d],d,deadline)
            index_time=time.monotonic()-tick
            print(f"degree {d}: paired {len(groups)} original source graphs in {index_time:.2f}s",flush=True)
            def solve(g,cap):
                args=SimpleNamespace(threshold=Fraction(0),timeout=cap,solver="eppa",skip_disconnected=False,family_shortcuts=True)
                rows=C.safe_group(g,args)
                if len(rows)!=2 or any("computed_from" not in r for r in rows):
                    why="; ".join(r.get("error","unexpected result") for r in rows)
                    rows=pending_rows(g,"error")
                    for r in rows:r["error"]=why
                return rows
            with journal.open("a",encoding="ascii") as out,ThreadPoolExecutor(max_workers=jobs) as pool:
                active={};it=iter(groups)
                def fill():
                    while len(active)<jobs:
                        remaining=deadline-time.monotonic()
                        if remaining<0.25:return
                        g=next(it,None)
                        if g is None:return
                        active[pool.submit(solve,g,min(timeout,remaining))]=g
                fill()
                while active:
                    done,_=wait(active,return_when=FIRST_COMPLETED)
                    for f in done:
                        g=active.pop(f);rows=f.result();attempts+=1
                        # Every completed pair is saved before launching another.
                        for r in rows:
                            cache[r["host_graph6"]]=r
                            out.write(json.dumps(r,separators=(",",":"))+"\n")
                        out.flush()
                        if attempts%250==0:print(f"degree {d}: {attempts} new pairs",flush=True)
                    fill()
    except Budget:
        state="index_budget"
        if not index_time:index_time=time.monotonic()-start
    finally:
        compact(directory,journal,cache,rank)
    after=complete_sources(cache)
    statuses=Counter(r["status"] for r in cache.values())
    summary={"degree":d,"complement_degree":N-1-d,"source_pairs":len(ranked),"requested_pairs":len(requested),
             "complete_pairs":len(after),"complete_before":len(before),"attempted_this_pass":attempts,
             "stored_graphs":len(cache),"statuses":dict(statuses),"complete":len(after)==len(ranked),
             "request_complete":all(s in after for s in requested),"phase":state,
             "index_seconds":round(index_time,3),"elapsed_seconds":round(time.monotonic()-start,3)}
    (directory/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")
    print(json.dumps(summary),flush=True)
    return summary

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--request",type=Path,required=True);p.add_argument("--archive",type=Path,required=True)
    p.add_argument("--output",type=Path,required=True);p.add_argument("--seconds",type=int,default=240)
    p.add_argument("--host-timeout",type=float,default=3);p.add_argument("--jobs",type=int,default=2)
    a=p.parse_args()
    if not 1<=a.jobs<=4 or not 1<=a.seconds<=300 or not math.isfinite(a.host_timeout) or not 0<a.host_timeout<=90:p.error("invalid budget")
    spec=json.loads(a.request.read_text())
    requested=spec["strata"]
    if not requested or len({r["degree"] for r in requested})!=len(requested) or any(type(r["degree"]) is not int or r["degree"] not in range(16) or type(r["limit"]) is not int or r["limit"]<0 or r["limit"]>COUNTS[r["degree"]] for r in requested):
        p.error("invalid stratum request")
    fetch(a.archive);start=time.monotonic();deadline=start+a.seconds
    by=source_codes(a.archive);a.output.mkdir(parents=True,exist_ok=True)
    print("Verified order-32 archive and all 32 valency counts",flush=True)
    for r in requested:
        if deadline-time.monotonic()<1:break
        run_degree(a.output,by,r["degree"],r["limit"],deadline,a.jobs,a.host_timeout)
    rows=[json.loads(p.read_text()) for p in sorted(a.output.glob("degree*/summary.json"))]
    done=sum(r["complete_pairs"] for r in rows)
    summary={"schema":"eppa-order32-sharded-v1","order":N,"archive_md5":MD5,
      "source_graphs":C.COUNTS[N],"source_pairs":sum(COUNTS),"complete_graphs":2*done,"complete_pairs":done,
      "complete":done==sum(COUNTS),"strata":rows,"requested_strata":requested,
      "budget_seconds":a.seconds,"elapsed_seconds":round(time.monotonic()-start,3),
      "solver_sha256":digest_file(C.HERE/"eppa"),"sampling":"sha256-ranked original sparse graph6 prefix","shard_pairs":SHARD}
    (a.output/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")
    print("ORDER32",json.dumps(summary),flush=True)
if __name__=="__main__":main()
