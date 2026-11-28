#!/usr/bin/env python3
"""Exact obstruction sidecars from complete, unthresholded maximal EPPA orbits."""
import argparse, json, subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import networkx as nx
from build_eppa_catalogue import index,read,induced
HERE=Path(__file__).resolve().parent
def mask(S):return sum(1<<v for v in S)
def run(rows):
    parts=[]
    for r in rows:
        if r["status"]!="complete" or r["minimum_vertices"]!=1:
            raise ValueError("obstacles require a complete unthresholded catalogue")
        H=read(r["host_graph6"])
        for w in r["witnesses"]:
            S=w["selected_vertices"]
            if sorted(set(S))!=S or not S or min(S)<0 or max(S)>=len(H) or induced(H,S)!=w["subgraph_graph6"]:
                raise ValueError("invalid maximal selection")
        parts.append(" ".join(map(str,[r["host_graph6"],len(r["generators"]),*(v for p in r["generators"] for v in p),len(r["witnesses"]),*(mask(w["selected_vertices"]) for w in r["witnesses"])])))
    p=subprocess.run([str(HERE/"obstacle-index")],input="\n".join(parts)+"\n",text=True,capture_output=True,check=True)
    result=[json.loads(s) for s in p.stdout.splitlines()]
    if [r["host_graph6"] for r in rows]!=[r["host_graph6"] for r in result]:
        raise ValueError("obstruction index coverage mismatch")
    for r in result:
        H=read(r["host_graph6"]);seen=set()
        for o in r["obstacles"]:
            S=o["selected_vertices"]
            if tuple(S) in seen or induced(H,S)!=o["subgraph_graph6"]:
                raise ValueError("invalid obstruction embedding")
            seen.add(tuple(S))
    return result
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("catalogue",type=Path);p.add_argument("output",type=Path)
    p.add_argument("--jobs",type=int,default=4);a=p.parse_args()
    a.output.mkdir(parents=True,exist_ok=True)
    summary={"schema":"eppa-obstacles-v1","orders":[]}
    for path in sorted(a.catalogue.glob("eppa[0-9][0-9].jsonl")):
        n=int(path.stem[-2:]);rows=[json.loads(s) for s in path.read_text().splitlines()]
        groups=[rows[i:i+128] for i in range(0,len(rows),128)]
        with ThreadPoolExecutor(max_workers=a.jobs) as ex: result=[r for batch in ex.map(run,groups) for r in batch]
        by={r["host_graph6"]:r for r in result}
        for r in rows:
            x=by[r["host_graph6"]];y=by[r["complement_graph6"]]
            if x["connected"]!=r["connected"] or x["coconnected"]!=y["connected"] or x["primitive"]!=y["primitive"] or x["homogeneous"]!=y["homogeneous"]:
                raise ValueError("complement metadata mismatch")
            from collections import Counter
            if Counter((len(o["selected_vertices"]),o["strict"]) for o in x["obstacles"])!=Counter((len(o["selected_vertices"]),o["strict"]) for o in y["obstacles"]):
                raise ValueError("complement obstacle counts mismatch")
        # Small filter metadata is separate from full obstruction embeddings.
        stats={s:{**{k:v for k,v in r.items() if k not in ("obstacles","host_graph6")},"obstacle_count":len(r["obstacles"])} for s,r in by.items()}
        (a.output/f"filters{n:02d}.json").write_text(json.dumps(stats,separators=(",",":"))+"\n")
        (a.output/f"obstacles{n:02d}.json").write_text(json.dumps({s:r["obstacles"] for s,r in by.items()},separators=(",",":"))+"\n")
        row={"order":n,"hosts":len(rows),"both_connected":sum(r["connected"] and r["coconnected"] for r in result),
             "obstacle_orbits":sum(len(r["obstacles"]) for r in result),
             "strict_orbits":sum(o["strict"] for r in result for o in r["obstacles"])}
        summary["orders"].append(row);print(json.dumps(row),flush=True)
    (a.output/"index.json").write_text(json.dumps(summary,indent=2)+"\n")
if __name__=="__main__":main()
