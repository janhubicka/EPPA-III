#!/usr/bin/env python3
"""Persistent, exact source-pair shards and bounded disjoint order-42 census.

The complete original degree streams are indexed once. SQLite enforces a
bijection of exact complementary canonical classes; only original graph6
labellings are written to the immutable index. Subsequent jobs re-index
only their selected shards, and independently check every saved pair.
"""
import argparse,gzip,hashlib,json,sqlite3,tarfile,time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
from fractions import Fraction
from pathlib import Path
from types import SimpleNamespace
import order42_source as S
import order32_pilot as P
import odd_census as O
import build_eppa_catalogue as C
from extend_order import pending_rows

N=42
SHARD=4096
SCHEMA="eppa-order42-sharded-v1"
INDEX_SCHEMA="eppa-order42-pair-index-v1"
require=S.require
P.N=N
def read(p):return json.loads(p.read_text())
def write(p,x):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2)+"\n")
def digest(b):return hashlib.sha256(b).hexdigest()
def shard_name(i):return f"shard{i:04d}.jsonl.gz"
def emit(p,rows):
    p.parent.mkdir(parents=True,exist_ok=True)
    raw=b"".join((json.dumps(r,separators=(",",":"))+"\n").encode("ascii") for r in rows)
    with p.open("wb") as f:
        with gzip.GzipFile(filename="",mode="wb",fileobj=f,mtime=0,compresslevel=5) as z:z.write(raw)
    return dict(file=p.name,raw_sha256=digest(raw),packed_sha256=digest(p.read_bytes()))
def index_rows(codes,d):
    rows=C.index(codes)
    require([x["graph6"] for x in rows]==codes,"native index changed labelling or order")
    for x in rows:
        P.checked_index(x,d)
        require(sorted(x["lab"])==list(range(N)) and sorted(x["complement_lab"])==list(range(N)),"invalid index labels")
    return rows
def degree_stream(tar,item,expected,d):
    m,z=item;raw=tar.extractfile(m);require(raw is not None,"missing degree member")
    f=gzip.GzipFile(fileobj=raw) if z else raw
    sha=hashlib.sha256();count=0;batch=[]
    try:
        for l in f:
            s=l.strip()
            if not s or s==b">>graph6<<":continue
            s=s.removeprefix(b">>graph6<<")
            require(len(s)==145 and s[0]==N+63 and all(63<=c<=126 for c in s) and not ((s[-1]-63)&7),"invalid source graph6")
            sha.update(s+b"\n");count+=1;batch.append(s.decode("ascii"))
            if len(batch)==512:yield batch;batch=[]
        if batch:yield batch
    finally:f.close();raw.close()
    require(dict(degree=d,count=count,sha256=sha.hexdigest())==expected,"source degree stream digest mismatch")
def make_index(archive,cert,d,out,db):
    require(0<=d<N//2,"invalid complementary degree")
    require(not out.exists(),"immutable index already exists")
    counts=cert["degrees"];n=counts[d]["count"]
    require(n==counts[41-d]["count"] and n>0,"wrong index degree size")
    out.mkdir(parents=True)
    with sqlite3.connect(db) as c,tarfile.open(archive,"r:*") as tar:
        c.execute("CREATE TABLE sparse (ord INTEGER PRIMARY KEY,code TEXT UNIQUE NOT NULL,canon TEXT UNIQUE NOT NULL,comp TEXT UNIQUE NOT NULL,dense TEXT UNIQUE)")
        members=S.degree_members(tar);i=0
        for batch in degree_stream(tar,members[d],counts[d],d):
            rows=index_rows(batch,d)
            c.executemany("INSERT INTO sparse(ord,code,canon,comp) VALUES (?,?,?,?)",[(i+j,x["graph6"],x["canonical"],x["complement_canonical"]) for j,x in enumerate(rows)])
            i+=len(rows);c.commit()
            if i%32768==0:print("INDEX42_SPARSE",d,i,flush=True)
        require(i==n,"wrong sparse coverage");i=0
        for batch in degree_stream(tar,members[41-d],counts[41-d],41-d):
            for x in index_rows(batch,41-d):
                r=c.execute("UPDATE sparse SET dense=? WHERE canon=? AND comp=? AND dense IS NULL",(x["graph6"],x["complement_canonical"],x["canonical"]))
                require(r.rowcount==1,"dense source not in unique exact complement bijection")
            i+=len(batch);c.commit()
            if i%32768==0:print("INDEX42_DENSE",d,i,flush=True)
        require(i==n and c.execute("SELECT COUNT(*) FROM sparse WHERE dense IS NOT NULL").fetchone()[0]==n,"incomplete complement pairing")
        shards=[];cur=c.execute("SELECT ord,code,dense FROM sparse ORDER BY ord")
        for j,start in enumerate(range(0,n,SHARD)):
            rows=cur.fetchmany(SHARD);require([r[0] for r in rows]==list(range(start,min(start+SHARD,n))),"bad source ordinal coverage")
            spec=emit(out/shard_name(j),[[r[1],r[2]] for r in rows]);shards.append(dict(id=j,start=start,pairs=len(rows),**spec))
        require(not cur.fetchone(),"extra pairs")
    m=dict(schema=INDEX_SCHEMA,order=N,degree=d,complement_degree=41-d,source_archive_sha256=cert["archive_sha256"],source_degrees=[counts[d],counts[41-d]],pairs=n,shard_pairs=SHARD,shards=shards)
    write(out/"manifest.json",m);print("ORDER42_INDEX_COMPLETE",d,n,len(shards),flush=True)
def index_manifest(root,cert,d):
    m=read(root/"manifest.json");n=cert["degrees"][d]["count"]
    require(m["schema"]==INDEX_SCHEMA and m["order"]==N and m["degree"]==d and m["complement_degree"]==41-d and m["source_archive_sha256"]==cert["archive_sha256"] and m["source_degrees"]==[cert["degrees"][d],cert["degrees"][41-d]] and m["pairs"]==n and m["shard_pairs"]==SHARD,"wrong source index identity")
    require(len(m["shards"])==(n+SHARD-1)//SHARD,"wrong index length")
    for i,r in enumerate(m["shards"]):
        require(r["id"]==i and r["start"]==i*SHARD and r["pairs"]==min(SHARD,n-i*SHARD) and r["file"]==shard_name(i),"wrong index partition")
    return m
def load_pairs(root,m,i):
    spec=m["shards"][i];p=root/spec["file"];packed=p.read_bytes();raw=gzip.decompress(packed)
    require(digest(packed)==spec["packed_sha256"] and digest(raw)==spec["raw_sha256"],"index shard digest mismatch")
    pairs=[json.loads(l) for l in raw.splitlines()]
    require(len(pairs)==spec["pairs"] and all(type(p) is list and len(p)==2 and all(type(x) is str for x in p) for p in pairs),"bad pair shard")
    require(len({x for p in pairs for x in p})==2*len(pairs),"duplicate source in shard")
    return pairs
def exact_groups(pairs,d):
    groups=[]
    for off in range(0,len(pairs),512):
        part=pairs[off:off+512]
        a=index_rows([p[0] for p in part],d);b=index_rows([p[1] for p in part],41-d)
        for x,y in zip(a,b):
            require(x["canonical"]==y["complement_canonical"] and y["canonical"]==x["complement_canonical"],"index contains a wrong complement")
            groups.append([x,y])
    require(len({g[0]["canonical"] for g in groups})==len(groups),"duplicated canonical pair in shard")
    return groups
def load_rows(p):
    if not p.exists():return {}
    rows={}
    with gzip.open(p,"rt",encoding="ascii") as f:
        for l in f:
            r=json.loads(l);code=r["host_graph6"];require(code not in rows,"duplicate result host");rows[code]=r
    return rows
def validate(groups,rows):
    require(set(rows)<={x["graph6"] for g in groups for x in g},"result outside source shard")
    counts=Counter();done=set()
    for g in groups:
        state=O.group_state(g,rows)
        if state is not None:
            counts[state]+=2
            if state=="complete":done.add(g[0]["graph6"])
    require(sum(counts.values())==len(rows),"wrong stored row coverage")
    return done,dict(counts)
def row_summary(i,m,groups,rows):
    done,statuses=validate(groups,rows);n=m["shards"][i]["pairs"]
    return dict(id=i,source_pairs=n,complete_pairs=len(done),stored_graphs=len(rows),statuses=statuses,complete=len(done)==n)
def setup(a):
    q=read(a.request);s=read(a.root/"summary.json")
    require(q["order"]==N and q["mode"]=="indexed" and q["runners"]==2 and q["pass"]==s["pass"]+1 and q["minimum_checkpoint_graphs"]==s["complete_graphs"] and q["checkpoint"]==a.base,"stale request")
    require(s["schema"]==SCHEMA and s["source_graphs"]==S.TOTAL and s["source_archive_sha256"]==s["source_certificate"]["archive_sha256"] and not s["complete"],"wrong checkpoint source")
    require(type(q["seconds"]) is int and 1<=q["seconds"]<=300 and type(q["host_timeout"]) is int and 1<=q["host_timeout"]<=90,"invalid budget")
    d=q["degree"];require(type(d)is int and 11<=d<=20,"wrong degree")
    m=index_manifest(a.index,s["source_certificate"],d);groups=q["parts"];flat=[i for g in groups for i in g]
    require(len(groups)==2 and bool(flat) and len(flat)==len(set(flat)) and all(type(i)is int and 0<=i<len(m["shards"]) for i in flat),"bad disjoint shard assignment")
    require(all(sum(m["shards"][i]["pairs"] for i in g)<=32768 for g in groups),"runner exceeds pair budget")
    folder=a.root/f"degree{d:02d}";p=folder/"summary.json";old=read(p) if p.exists() else dict(schema=INDEX_SCHEMA,degree=d,index_manifest_sha256=digest((a.index/"manifest.json").read_bytes()),shards={})
    require(old["schema"]==INDEX_SCHEMA and old["degree"]==d and old["index_manifest_sha256"]==digest((a.index/"manifest.json").read_bytes()),"changed immutable index")
    prev=next((r for r in s["strata"] if r["degree"]==d),None)
    require(sum(x["complete_pairs"] for x in old["shards"].values())==(prev["complete_pairs"] if prev else 0),"prior degree summary mismatch")
    require(2*sum(r["complete_pairs"] for r in s["strata"])==s["complete_graphs"],"prior total mismatch")
    require(all(not old["shards"].get(str(i),{}).get("complete") for i in flat),"completed shard requested again")
    return q,s,d,m,folder,old
def check_prior(i,m,groups,rows,old):
    info=row_summary(i,m,groups,rows)
    if str(i) in old["shards"]:require(info==old["shards"][str(i)],"prior shard summary mismatch")
    else:require(not rows,"unregistered prior shard")
    return info
def solve_shard(groups,rows,deadline,timeout):
    done,_=validate(groups,rows)
    todo=[g for g in groups if g[0]["graph6"] not in done]
    todo.sort(key=lambda g:g[0]["graph6"] in rows) # unattempted first
    def solve(g,cap):
        args=SimpleNamespace(threshold=Fraction(0),timeout=cap,solver="eppa",skip_disconnected=False,family_shortcuts=True)
        result=C.safe_group(g,args)
        if len(result)!=2 or any("computed_from" not in r for r in result):
            why="; ".join(r.get("error","unexpected result") for r in result)
            result=pending_rows(g,"error")
            for r in result:r["error"]=why
        return result
    with ThreadPoolExecutor(max_workers=2) as pool:
        active={};it=iter(todo)
        def fill():
            while len(active)<2:
                remaining=deadline-time.monotonic()
                if remaining<0.25:return
                g=next(it,None)
                if g is None:return
                active[pool.submit(solve,g,min(timeout,remaining))]=g
        fill()
        while active:
            fins,_=wait(active,return_when=FIRST_COMPLETED)
            for f in fins:
                g=active.pop(f);result=f.result()
                require({r["host_graph6"] for r in result}=={x["graph6"] for x in g},"solver returned wrong host")
                O.group_state(g,{r["host_graph6"]:r for r in result})
                for r in result:rows[r["host_graph6"]]=r
            fill()
def worker(a):
    q,s,d,m,folder,old=setup(a);a.results.mkdir(parents=True,exist_ok=True)
    start=time.monotonic();deadline=start+q["seconds"];updated=[]
    for i in q["parts"][a.part]:
        if deadline-time.monotonic()<1:break
        pairs=load_pairs(a.index,m,i);groups=exact_groups(pairs,d)
        rows=load_rows(folder/shard_name(i));check_prior(i,m,groups,rows,old)
        solve_shard(groups,rows,deadline,q["host_timeout"])
        info=row_summary(i,m,groups,rows)
        emit(a.results/shard_name(i),[rows[x["graph6"]] for g in groups for x in g if x["graph6"] in rows])
        updated.append(info);print("ORDER42_SHARD",d,info,flush=True)
    report=dict(schema=SCHEMA,base=a.base,index_commit=a.index_commit,index_manifest_sha256=old["index_manifest_sha256"],part=a.part,request=q,updated=updated,solver_sha256=P.digest_file(C.HERE/"eppa"),elapsed_seconds=round(time.monotonic()-start,3))
    write(a.results/"report.json",report)
def merge(a):
    q,s,d,m,folder,old=setup(a);replacements=[];reports=[]
    for i,ids in enumerate(q["parts"]):
        part=a.results/f"order42-indexed-part-{i}";r=read(part/"report.json");reports.append(r)
        require(r["schema"]==SCHEMA and r["base"]==a.base and r["index_commit"]==a.index_commit and r["index_manifest_sha256"]==old["index_manifest_sha256"] and r["part"]==i and r["request"]==q,"wrong worker identity")
        updates=r["updated"];got=[x["id"] for x in updates]
        require(got==ids[:len(got)] and {p.name for p in part.glob("*.jsonl.gz")}=={shard_name(j) for j in got},"unexpected worker shards")
        for info in updates:
            j=info["id"];pairs=load_pairs(a.index,m,j);groups=exact_groups(pairs,d)
            before=load_rows(folder/shard_name(j));prior=check_prior(j,m,groups,before,old)
            after=load_rows(part/shard_name(j));require(info==row_summary(j,m,groups,after),"false worker summary")
            require(set(before)<=set(after) and all(after[k]==v for k,v in before.items() if v["status"]=="complete"),"lost or changed completed row")
            require(info["complete_pairs"]>=prior["complete_pairs"],"regressed completion")
            replacements.append((j,part/shard_name(j),info))
    for j,p,info in replacements:
        folder.mkdir(parents=True,exist_ok=True);(folder/shard_name(j)).write_bytes(p.read_bytes());old["shards"][str(j)]=info
    old["index_commit"]=a.index_commit;write(folder/"summary.json",old)
    counts=Counter();n=0;completed=[]
    for key,r in old["shards"].items():
        counts.update(r["statuses"]);n+=r["complete_pairs"]
        if r["complete"]:completed.append(int(key))
    row=dict(degree=d,complement_degree=41-d,source_pairs=m["pairs"],complete_pairs=n,complete=n==m["pairs"],statuses=dict(counts),indexed=True,index_manifest_sha256=old["index_manifest_sha256"],index_commit=a.index_commit,source_shards=len(m["shards"]),complete_shards=sorted(completed))
    strata={r["degree"]:r for r in s["strata"]};strata[d]=row;s["strata"]=[strata[k] for k in sorted(strata)]
    total=sum(r["complete_pairs"] for r in s["strata"]);require(total*2>=s["complete_graphs"] and total<=s["source_pairs"],"invalid new total")
    s.update(complete_graphs=2*total,complete_pairs=total,complete=2*total==S.TOTAL,base_commit=a.base,parallel_workers=reports,large_shard_pairs=SHARD);s["pass"]=q["pass"]
    write(a.root/"summary.json",s);print("ORDER42_INDEXED_MERGED",2*total,flush=True)
if __name__=="__main__":
    p=argparse.ArgumentParser();sub=p.add_subparsers(dest="mode",required=True)
    i=sub.add_parser("index");i.add_argument("--archive",type=Path,required=True);i.add_argument("--certificate",type=Path,required=True);i.add_argument("--degree",type=int,required=True);i.add_argument("--out",type=Path,required=True);i.add_argument("--db",type=Path,required=True)
    for mode in ("worker","merge"):
        a=sub.add_parser(mode)
        for key in ("request","root","index","results"):a.add_argument("--"+key,type=Path,required=True)
        a.add_argument("--base",required=True);a.add_argument("--index-commit",required=True);a.add_argument("--part",type=int,choices=[0,1])
    a=p.parse_args()
    if a.mode=="index":
        cert=S.load_certificate(a.certificate,a.archive)
        require(11<=a.degree<=20 and cert["degrees"][a.degree]["count"]>32768,"only large census strata")
        make_index(a.archive,cert,a.degree,a.out,a.db)
    else:
        require(a.mode=="merge" or a.part is not None,"missing worker part")
        (worker if a.mode=="worker" else merge)(a)
