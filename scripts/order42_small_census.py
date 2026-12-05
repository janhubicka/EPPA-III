#!/usr/bin/env python3
"""Small-stratum first stage: bounded frozen exact solves and independent merge.

Only strata with at most 32768 pairs are admitted here. Larger strata need
persistent source pairing/index shards, not repeated scanning of millions.
"""
import argparse,json,shutil,time
from collections import Counter
from pathlib import Path
import order42_source as S
import order32_pilot as P
import merge_order32_parallel as M
import odd_census as O
import build_eppa_catalogue as C

SCHEMA="eppa-order42-sharded-v1"
require=S.require

def read(p):return json.loads(p.read_text())
def write(p,x):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2)+"\n")

def setup(a):
    c=S.load_certificate(a.certificate,a.archive)
    counts=[r["count"] for r in c["degrees"][:21]]
    P.N=42;P.MD5=S.MD5;P.COUNTS=counts
    q=read(a.request)
    require(q["order"]==42 and q["mode"]=="small-strata" and q["runners"]==2,"wrong request")
    require(type(q["pass"]) is int and q["pass"]>=1 and type(q["minimum_checkpoint_graphs"]) is int,"wrong pass")
    require(type(q["seconds"]) is int and 1<=q["seconds"]<=300 and type(q["host_timeout"]) is int and 1<=q["host_timeout"]<=90,"wrong budgets")
    groups=q["degrees"];flat=[d for g in groups for d in g]
    require(len(groups)==2 and len(flat)==len(set(flat)) and all(type(d) is int and 0<=d<21 and 0<counts[d]<=32768 for d in flat),"unsupported/overlapping degree plan")
    require(all(sum(counts[d] for d in g)<=32768 for g in groups),"runner pair budget")
    p=a.root/"summary.json"
    if p.exists():
        old=read(p);require(old["schema"]==SCHEMA and old["source_certificate"]==c and old["pass"]+1==q["pass"] and old["complete_graphs"]==q["minimum_checkpoint_graphs"],"stale checkpoint")
        require(a.base==q["checkpoint"]!="initial","wrong predecessor")
        strata={r["degree"]:r for r in old["strata"]}
        require(len(strata)==len(old["strata"]) and all(r["source_pairs"]==counts[d] and r["complement_degree"]==41-d and 0<=r["complete_pairs"]<=counts[d] for d,r in strata.items()),"bad prior summaries")
        require(2*sum(r["complete_pairs"] for r in strata.values())==old["complete_graphs"],"bad prior total")
    else:
        require(q["pass"]==1 and q["minimum_checkpoint_graphs"]==0 and a.base==q["checkpoint"]=="initial","missing predecessor")
        strata={}
    require(all(not strata.get(d,{}).get("complete") for d in flat),"complete degree requested again")
    return q,c,strata

def worker(a):
    q,c,old=setup(a);degrees=q["degrees"][a.part]
    by=S.selected(a.archive,c,degrees);start=time.monotonic();deadline=start+q["seconds"];rows=[]
    a.results.mkdir(parents=True,exist_ok=True)
    for d in degrees:
        if time.monotonic()>=deadline-1:break
        r=P.run_degree(a.root,by,d,P.COUNTS[d],deadline,2,q["host_timeout"])
        rows.append(r)
        shutil.copytree(a.root/f"degree{d:02d}",a.results/f"degree{d:02d}")
    report=dict(schema=SCHEMA,order=42,base=a.base,part=a.part,request=q,source=c["archive_sha256"],updated=rows,
                solver_sha256=P.digest_file(C.HERE/"eppa"),elapsed_seconds=round(time.monotonic()-start,3))
    write(a.results/"report.json",report);print("ORDER42_WORKER",json.dumps(report),flush=True)

def merge(a):
    q,c,old=setup(a);by=S.selected(a.archive,c,[d for g in q["degrees"] for d in g])
    replacements=[];reports=[]
    for i,ds in enumerate(q["degrees"]):
        part=a.results/f"order42-part-{i}";r=read(part/"report.json");reports.append(r)
        require(r["schema"]==SCHEMA and r["order"]==42 and r["base"]==a.base and r["part"]==i and r["request"]==q and r["source"]==c["archive_sha256"],"wrong worker provenance")
        rows=r["updated"];degrees=[x["degree"] for x in rows]
        require(degrees==ds[:len(degrees)] and {p.name for p in part.iterdir() if p.is_dir()}=={f"degree{d:02d}" for d in degrees},"wrong worker degree coverage")
        for d,s in zip(degrees,rows):
            src=part/f"degree{d:02d}";dst=a.root/f"degree{d:02d}"
            require(read(src/"summary.json")==s and s["source_pairs"]==P.COUNTS[d] and s["requested_pairs"]==P.COUNTS[d] and s["complement_degree"]==41-d,"wrong degree summary")
            before=M.read_degree(dst,d,by);after=M.read_degree(src,d,by)
            require(set(before)<=set(after) and all(after[k]==v for k,v in before.items() if v["status"]=="complete"),"lost or changed completed row")
            done=P.complete_sources(after);statuses=dict(Counter(x["status"] for x in after.values()))
            require(len(done)==s["complete_pairs"]>=s["complete_before"]==old.get(d,{}).get("complete_pairs",0),"nonmonotone coverage")
            require(s["complete"]==s["request_complete"]==(len(done)==P.COUNTS[d]) and s["stored_graphs"]==len(after) and s["statuses"]==statuses and statuses.get("complete",0)==2*len(done),"wrong completed records")
            # Independently recognize the exact labelled complement pairing of
            # every stored group, and verify transported witnesses.
            sparse=sorted({x["computed_from"] for x in after.values()})
            if sparse:
                groups=P.match_groups(sparse,by[41-d],d,time.monotonic()+180)
                for g in groups:require(O.group_state(g,after) is not None,"missing group")
            replacements.append((src,dst,s))
    for src,dst,s in replacements:
        if dst.exists():shutil.rmtree(dst)
        shutil.copytree(src,dst);old[s["degree"]]=s
    strata=[old[d] for d in sorted(old)];n=sum(s["complete_pairs"] for s in strata)
    result=dict(schema=SCHEMA,order=42,archive_md5=S.MD5,source_archive_sha256=c["archive_sha256"],source_graphs=S.TOTAL,source_pairs=S.TOTAL//2,
                source_degree_counts=P.COUNTS,source_certificate=c,complete_graphs=2*n,complete_pairs=n,complete=n==S.TOTAL//2,
                strata=strata,parallel_workers=reports,base_commit=a.base,shard_pairs=P.SHARD,**{"pass":q["pass"]})
    write(a.root/"summary.json",result);print("ORDER42_MERGED",2*n,flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("mode",choices=["worker","merge"])
    for key in ("request","archive","certificate","root","results"):p.add_argument("--"+key,type=Path,required=True)
    p.add_argument("--base",required=True);p.add_argument("--part",type=int,choices=[0,1])
    a=p.parse_args();require(a.mode=="merge" or a.part is not None,"missing worker part")
    (worker if a.mode=="worker" else merge)(a)
