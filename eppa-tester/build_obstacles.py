#!/usr/bin/env python3
"""Exact obstruction sidecars from complete, unthresholded maximal EPPA orbits."""
import argparse, json, subprocess, tempfile, hashlib, re
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import networkx as nx
from build_eppa_catalogue import index,read,induced
from witness_io import read_witnesses,validate_obstacle_records
import exact_triangular as T
from regression_catalogue import compare
from search_obstacles import run_host
HERE=Path(__file__).resolve().parent
def mask(S):return sum(1<<v for v in S)
def run(rows,*,structural=True):
    parts=[];ordinary=[];by={}
    for r in rows:
        if r["status"]!="complete" or r["minimum_vertices"]!=1:
            raise ValueError("obstacles require a complete unthresholded catalogue")
        H=read(r["host_graph6"])
        for w in r["witnesses"]:
            S=w["selected_vertices"]
            if sorted(set(S))!=S or not S or min(S)<0 or max(S)>=len(H) or induced(H,S)!=w["subgraph_graph6"]:
                raise ValueError("invalid maximal selection")
        if structural and r.get("method")=="exact-triangular-line-graph":
            by[r["host_graph6"]]=triangular_host(r,H)
            continue
        ordinary.append(r)
        parts.append(" ".join(map(str,[r["host_graph6"],len(r["generators"]),*(v for p in r["generators"] for v in p),len(r["witnesses"]),*(mask(w["selected_vertices"]) for w in r["witnesses"])])))
    if parts:
        p=subprocess.run([str(HERE/"obstacle-index")],input="\n".join(parts)+"\n",text=True,capture_output=True,check=True)
        result=[json.loads(s) for s in p.stdout.splitlines()]
        if [r["host_graph6"] for r in ordinary]!=[r["host_graph6"] for r in result]:
            raise ValueError("obstruction index coverage mismatch")
        by.update((r["host_graph6"],r) for r in result)
    if len(by)!=len(rows):
        raise ValueError("duplicate or missing obstacle host")
    result=[by[r["host_graph6"]] for r in rows]
    for r in result:
        H=read(r["host_graph6"]);seen=set()
        for o in r["obstacles"]:
            S=o["selected_vertices"]
            if tuple(S) in seen or induced(H,S)!=o["subgraph_graph6"]:
                raise ValueError("invalid obstruction embedding")
            seen.add(tuple(S))
    return result
def host_facts(H,gens,witnesses):
    n=len(H)
    primitive=True
    for v in range(1,n):
        p=list(range(n))
        def root(x):
            while p[x]!=x:p[x]=p[p[x]];x=p[x]
            return x
        todo=[(0,v)];seen=set(todo);components=n
        for u,w in todo:
            a,b=root(u),root(w)
            if a!=b:p[a]=b;components-=1
            if components==1:break
            for g in gens:
                x=(g[u],g[w])
                if x not in seen:seen.add(x);todo.append(x)
        if components>1:primitive=False;break
    return {"connected":nx.is_connected(H),"coconnected":nx.is_connected(nx.complement(H)),
            "primitive":primitive,"homogeneous":any(len(w["selected_vertices"])==n for w in witnesses)}

def triangular_host(r,H):
    model=T.recognize(H)
    if model is None:
        raise ValueError("triangular-method record does not recognize its host")
    # Validate all original selections, then compare the complete root
    # isomorphism list, including multiplicities, before using the theorem.
    for w in r["witnesses"]:
        S=w["selected_vertices"]
        if sorted(set(S))!=S or not S or min(S)<0 or max(S)>=len(H) or induced(H,S)!=w["subgraph_graph6"]:
            raise ValueError("invalid triangular maximal selection")
    if T.root_codes_for_selections(model,r["witnesses"],index)!=T.maximal_root_codes(model["root_order"],index):
        raise ValueError("incomplete triangular maximal orbit catalogue")
    obstacles=T.obstacles(H,model,index)
    validate_obstacle_records(dict(status="complete",obstacles_status="complete",obstacles=obstacles),H)
    return {"host_graph6":r["host_graph6"],**host_facts(H,r["generators"],r["witnesses"]),
            "obstacles":obstacles}

def native_host(r,timeout,checkpoint=None,solver_digest=None):
    code=r["host_graph6"];H=read(code)
    if r["status"]!="complete" or r["minimum_vertices"]!=1:
        raise ValueError("comparison requires an unthresholded complete host")
    if r.get("method")=="exact-triangular-line-graph":
        return triangular_host(r,H)
    if checkpoint is not None:
        result=run_host(code,checkpoint,timeout,resume=True,solver_digest=solver_digest)
        if result["status"]!="complete":raise RuntimeError(f"{code}: {result}")
        data,_,_=read_witnesses(checkpoint/result["path"])
    else:
        with tempfile.TemporaryDirectory(prefix="eppa-obstacles-") as tmp:
            tmp=Path(tmp)
            result=run_host(code,tmp,timeout,solver_digest=solver_digest)
            if result["status"]!="complete":raise RuntimeError(f"{code}: {result}")
            data,_,_=read_witnesses(tmp/result["path"])
    diff=compare(code,r["witnesses"],data["witnesses"])
    if diff:raise ValueError(f"{code}: maximal witness discrepancy: {diff}")
    return {"host_graph6":code,**host_facts(H,r["generators"],data["witnesses"]),
            "obstacles":data["obstacles"]}

def cross_check(native,dual):
    if len(native)!=len(dual):raise ValueError("native/dual coverage mismatch")
    for a,b in zip(native,dual):
        code=a["host_graph6"]
        if code!=b["host_graph6"] or any(a[k]!=b[k] for k in ("connected","coconnected","primitive","homogeneous")):
            raise ValueError("native/dual host metadata mismatch")
        for strict in (False,True):
            old=[o for o in b["obstacles"] if o["strict"]==strict]
            new=[o for o in a["obstacles"] if o["strict"]==strict]
            diff=compare(code,old,new)
            if diff:raise ValueError(f"{code}: native/dual obstacle mismatch ({strict}): {diff}")

def catalogue_files(path):
    return sorted((p for p in path.glob("eppa*.jsonl") if re.fullmatch(r"eppa[0-9]{2,3}\.jsonl",p.name)),
                  key=lambda p:int(p.stem[4:]))

def write_json(path,value):
    blob=(json.dumps(value,separators=(",",":"))+"\n").encode("utf-8")
    path.write_bytes(blob)
    return hashlib.sha256(blob).hexdigest()

def verify_analysis(catalogue,output):
    manifest=json.loads((output/"index.json").read_text())
    if manifest.get("schema")!="eppa-obstacles-v2":raise ValueError("wrong analysis schema")
    paths=catalogue_files(catalogue)
    if [int(p.stem[4:]) for p in paths]!=[r["order"] for r in manifest["orders"]]:
        raise ValueError("analysis order coverage mismatch")
    for p,item in zip(paths,manifest["orders"]):
        n=item["order"];codes={r["host_graph6"] for r in map(json.loads,p.read_text().splitlines())}
        f=output/f"filters{n:02d}.json";blob=f.read_bytes()
        if hashlib.sha256(blob).hexdigest()!=item["filters_sha256"]:raise ValueError("filter checksum mismatch")
        meta=json.loads(blob)
        if set(meta)!=codes or len(codes)!=item["hosts"]:raise ValueError("filter host coverage mismatch")
        seen=set();total=0;strict=0
        for shard,checksum in item["shards"].items():
            if not re.fullmatch(r"[0-9a-f]{2}",shard):raise ValueError("bad shard name")
            blob=(output/f"obstacles{n:02d}-{shard}.json").read_bytes()
            if hashlib.sha256(blob).hexdigest()!=checksum:raise ValueError("obstacle checksum mismatch")
            for code,rows in json.loads(blob).items():
                if code in seen or code not in meta or meta[code]["obstacle_shard"]!=shard or len(rows)!=meta[code]["obstacle_count"]:
                    raise ValueError("bad obstacle shard coverage")
                seen.add(code);total+=len(rows);strict+=sum(o["strict"] for o in rows)
        if seen!=codes or total!=item["obstacle_orbits"] or strict!=item["strict_orbits"]:
            raise ValueError("obstacle coverage/count mismatch")
    print("Verified analysis snapshot for",sum(r["hosts"] for r in manifest["orders"]),"hosts.",flush=True)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("catalogue",type=Path);p.add_argument("output",type=Path)
    p.add_argument("--jobs",type=int,default=4)
    p.add_argument("--native",action="store_true",help="rerun native BFS and retain failing partial maps")
    p.add_argument("--cross-check-dual",action="store_true",help="compare native output with independent <=25 dual index")
    p.add_argument("--timeout",type=float,default=120)
    p.add_argument("--checkpoint-dir",type=Path,help="reuse completed native per-host results")
    p.add_argument("--verify-only",action="store_true")
    a=p.parse_args()
    if a.verify_only:
        verify_analysis(a.catalogue,a.output);return
    if a.checkpoint_dir:
        if not a.native:p.error("--checkpoint-dir requires --native")
        a.checkpoint_dir.mkdir(parents=True,exist_ok=True)
    solver_digest=hashlib.sha256((HERE/"eppa").read_bytes()).hexdigest() if a.native else None
    if a.cross_check_dual and not a.native:p.error("--cross-check-dual requires --native")
    if a.jobs<1 or a.timeout<=0:p.error("positive jobs and timeout required")
    a.output.mkdir(parents=True,exist_ok=True)
    summary={"schema":"eppa-obstacles-v2","method":"native-bfs" if a.native else "dual-maxima","solver_sha256":solver_digest,"orders":[]}
    for path in catalogue_files(a.catalogue):
        n=int(path.stem[4:]);rows=[json.loads(s) for s in path.read_text().splitlines()]
        if n>37 and (not a.native or a.cross_check_dual):raise ValueError("dual checker supports orders through 37; use native search")
        groups=[rows[i:i+128] for i in range(0,len(rows),128)]
        with ThreadPoolExecutor(max_workers=a.jobs) as ex:
            if a.native:
                result=list(ex.map(lambda r:native_host(r,a.timeout,a.checkpoint_dir,solver_digest),rows))
                if a.cross_check_dual:
                    dual=[r for batch in ex.map(run,groups) for r in batch]
                    cross_check(result,dual)
            else:
                result=[r for batch in ex.map(run,groups) for r in batch]
        by={r["host_graph6"]:r for r in result}
        for r in rows:
            x=by[r["host_graph6"]];y=by[r["complement_graph6"]]
            if x["connected"]!=r["connected"] or x["coconnected"]!=y["connected"] or x["primitive"]!=y["primitive"] or x["homogeneous"]!=y["homogeneous"]:
                raise ValueError("complement metadata mismatch")
            from collections import Counter
            if Counter((len(o["selected_vertices"]),o["strict"]) for o in x["obstacles"])!=Counter((len(o["selected_vertices"]),o["strict"]) for o in y["obstacles"]):
                raise ValueError("complement obstacle counts mismatch")
        # Fetch only a small host-specific bucket, rather than tens of
        # megabytes of obstacle data for a single order in the browser.
        stats={};shards={}
        for code,r in by.items():
            shard=hashlib.sha256(code.encode("ascii")).hexdigest()[:2] if len(rows)>=1024 else "00"
            stats[code]={**{k:v for k,v in r.items() if k not in ("obstacles","host_graph6")},
                         "obstacle_count":len(r["obstacles"]),"obstacle_shard":shard}
            shards.setdefault(shard,{})[code]=r["obstacles"]
        filters_digest=write_json(a.output/f"filters{n:02d}.json",stats)
        shard_digests={k:write_json(a.output/f"obstacles{n:02d}-{k}.json",v) for k,v in sorted(shards.items())}
        row={"order":n,"hosts":len(rows),"both_connected":sum(r["connected"] and r["coconnected"] for r in result),
             "obstacle_orbits":sum(len(r["obstacles"]) for r in result),
             "strict_orbits":sum(o["strict"] for r in result for o in r["obstacles"]),
             "filters_sha256":filters_digest,"shards":shard_digests}
        summary["orders"].append(row);print(json.dumps(row),flush=True)
    if not summary["orders"]:raise ValueError("no catalogue order files")
    (a.output/"index.json").write_text(json.dumps(summary,indent=2)+"\n")
    verify_analysis(a.catalogue,a.output)
if __name__=="__main__":main()
