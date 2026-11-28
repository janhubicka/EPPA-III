#!/usr/bin/env python3
"""Append complete staged orders to an existing verified static site.

No search on an already published order. The caller publishes this directory
only after the new sidecars and the browser tests succeed.
"""
import argparse,hashlib,json,os,shutil,signal,subprocess,sys,tempfile
from pathlib import Path
from collections import Counter
import build_eppa_catalogue as C
from build_obstacles import verify_analysis,host_facts
from fetch_alltrans_order import MD5,check

HERE=Path(__file__).resolve().parent
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def write(path,value):path.write_text(json.dumps(value,indent=2)+"\n")
def bounded(cmd,seconds):
    p=subprocess.Popen(cmd,start_new_session=True)
    try:status=p.wait(timeout=seconds)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid,signal.SIGKILL);p.wait();raise RuntimeError("bounded sidecar budget exhausted")
    if status:raise subprocess.CalledProcessError(status,cmd)
def verify_staged(n,expansion):
    source=expansion/f"alltrans{n}.g6";prov=json.loads((expansion/f"alltrans{n}.source.json").read_text())
    if prov["archive_md5"]!=MD5[n] or prov["sha256"]!=sha(source):raise ValueError("source provenance mismatch")
    codes=source.read_text().splitlines();check(codes,n)
    path=expansion/f"eppa{n:02d}.jsonl";s=json.loads((expansion/f"order{n:02d}.json").read_text())
    if not s["complete"] or s["statuses"]!={"complete":C.COUNTS[n]} or s["sha256"]!=sha(path):
        raise ValueError("order not complete or checksum mismatch")
    rows=[json.loads(line) for line in path.read_text().splitlines()]
    by={r["host_graph6"]:r for r in rows}
    if len(rows)!=len(by) or set(by)!=set(codes):raise ValueError("source/result coverage mismatch")
    entries=C.index(codes)
    if len({r["canonical"] for r in entries})!=len(codes):raise ValueError("duplicate host isomorphism class")
    for _,group in C.group_hosts(entries,n):
        rep=group[0];base=by[rep["graph6"]]
        for x in group:
            code=x["graph6"];r=by[code];H=C.read(code);seen=set()
            if r["order"]!=n or r["status"]!="complete" or r["minimum_vertices"]!=1 or not r["witnesses"]:raise ValueError("invalid record")
            if r["canonical_graph6"]!=x["canonical"] or r["edges"]!=x["edges"]:raise ValueError("wrong graph index")
            if r["complement_graph6"]!=next((y["graph6"] for y in group if y is not x),code):raise ValueError("wrong complement")
            # The staged solver output may use a different valid generating
            # set in a future nauty version. Refresh it from the exact index.
            r["generators"]=x["generators"]
            for w in r["witnesses"]:
                S=w["selected_vertices"]
                if S!=sorted(set(S)) or not S or not set(S)<=set(H) or tuple(S) in seen or C.induced(H,S)!=w["subgraph_graph6"]:
                    raise ValueError("invalid selection")
                seen.add(tuple(S))
            expected=C.transport(rep,x,base["witnesses"])
            if {tuple(w["selected_vertices"]) for w in expected}!=seen:raise ValueError("complement transport mismatch")
    return path,rows,s

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("site",type=Path);p.add_argument("expansion",type=Path)
    p.add_argument("--through",type=int,choices=sorted(MD5),required=True);p.add_argument("--data-commit",required=True)
    p.add_argument("--seconds-per-order",type=int,default=100)
    p.add_argument("--annotation-seconds",type=int,default=40);a=p.parse_args()
    site=a.site;cat=site/"catalogue";analysis=site/"analysis";cases=site/"cases"
    manifest=json.loads((cat/"index.json").read_text());am=json.loads((analysis/"index.json").read_text())
    old=[r["order"] for r in manifest["orders"]]
    if old!=sorted(set(old)) or old[:25]!=list(range(1,26)) or not manifest["complete"]:raise ValueError("invalid base catalogue")
    if [r["order"] for r in am["orders"]]!=old:raise ValueError("invalid base obstacle index")
    for r in manifest["orders"]:
        if sha(cat/r["file"])!=r["sha256"] or not (cases/f"cases{r['order']:02d}.json").is_file():raise ValueError("invalid base files")
    verify_analysis(cat,analysis)
    for n in sorted(set(k for k in MD5 if k<=a.through)-set(old)):
        path,rows,s=verify_staged(n,a.expansion)
        with tempfile.TemporaryDirectory(prefix=f"eppa-site-{n}-") as tmp:
            tmp=Path(tmp);new=tmp/"catalogue";new.mkdir();dest=new/f"eppa{n:02d}.jsonl"
            dest.write_text("".join(json.dumps(r,separators=(",",":"))+"\n" for r in rows),encoding="ascii")
            bounded([sys.executable,str(HERE/"annotate_catalogue.py"),str(new),str(tmp/"cases"),"--jobs","2"],a.annotation_seconds)
            bounded([sys.executable,str(HERE/"build_obstacles.py"),str(new),str(tmp/"analysis"),"--jobs","2"],a.seconds_per_order)
            ao=json.loads((tmp/"analysis/index.json").read_text())["orders"]
            if len(ao)!=1 or ao[0]["order"]!=n:raise ValueError("sidecar order mismatch")
            shutil.copy2(dest,cat/dest.name)
            shutil.copytree(tmp/"cases",cases,dirs_exist_ok=True)
            for f in (tmp/"analysis").iterdir():
                if f.name!="index.json":shutil.copy2(f,analysis/f.name)
            manifest["orders"].append({"order":n,"hosts":len(rows),"file":dest.name,"sha256":sha(dest),
                "statuses":{"complete":len(rows)},"min_vertices":[1],"expansion_data_commit":a.data_commit})
            am["orders"].extend(ao)
            print(f"Appended complete order {n}: {len(rows)} witnesses",flush=True)
    manifest["orders"].sort(key=lambda r:r["order"]);am["orders"].sort(key=lambda r:r["order"])
    published={r["order"] for r in manifest["orders"]}
    missing=sorted(set(range(1,max(published)+1))-published)
    manifest["complete"]=True # all INCLUDED orders; not a claim about gaps
    manifest["missing_orders"]=missing
    manifest["complete_through"]=missing[0]-1 if missing else max(published)
    manifest["expansion_data_commit"]=a.data_commit
    am["method"]="dual-maxima";write(cat/"index.json",manifest);write(analysis/"index.json",am)
    verify_analysis(cat,analysis)
    print("Published-order snapshot prepared through",manifest["orders"][-1]["order"],flush=True)
if __name__=="__main__":main()
