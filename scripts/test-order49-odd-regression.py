#!/usr/bin/env python3
"""Regression-test the order-49 odd complement groups without solving EPPA.

Uses the complete pinned mask stream, the frozen native canonicalizer, and the
production odd-order record validator. It exercises both two-record complement
groups and self-complementary singleton groups, then restores every generated
sample byte from a deterministic recovery archive.
"""
import argparse,gzip,hashlib,json,shutil,subprocess,tempfile,zipfile
from pathlib import Path
import odd_census as O
import build_eppa_catalogue as C
from graph6_selection import Graph6Selection

ap=argparse.ArgumentParser()
ap.add_argument("--pairs",type=Path,required=True)
ap.add_argument("--graph-index",type=Path,required=True)
ap.add_argument("--out",type=Path,required=True)
a=ap.parse_args()
a.out.mkdir(parents=True,exist_ok=True)
FULL=(1<<24)-1
def require(x,m):
    if not x: raise ValueError(m)
def neg(v): return ((7-v//7)%7)*7+(7-v%7)%7
rep={};k=0
for v in range(1,49):
    if v<neg(v): rep[v]=rep[neg(v)]=k;k+=1
require(k==24,"inverse pair table")
def bit_positions(group):
    out=[]
    for j in range(1,49):
        for i in range(j):
            if group=="C": d=j-i;z=min(d,49-d)-1
            else: d=((j//7-i//7)%7)*7+(j%7-i%7)%7;z=rep[d]
            out.append(z)
    return out
bits={g:bit_positions(g) for g in ("C","E")}
def g6(group,mask):
    vals=[]
    positions=bits[group]
    for i in range(0,len(positions),6):
        x=sum(1<<(5-j) for j,z in enumerate(positions[i:i+6]) if mask>>z&1)
        vals.append(chr(63+x))
    return "p"+"".join(vals)
proper=[];single=[]
raw=a.pairs.read_bytes()
require(hashlib.sha256(raw).hexdigest()=="c56d76c05a57ff62a56e1b80c4c09b29aaf7cc8bde40a57595937f506b907aef","mask stream digest")
for line in raw.splitlines():
    g,x,y=line.decode("ascii").split();x=int(x);y=int(y)
    require(0<=x<=FULL and 0<=y<=FULL,"mask range")
    if x==y:
        if len(single)<2: single.append((g,x,y))
    elif len(proper)<2 and (x.bit_count() in (0,12) or len(proper)==1):
        proper.append((g,x,y))
require(len(single)==2 and len(proper)==2,"sample selection")
specs=proper+single
codes=[g6(g,z) for g,x,y in specs for z in ((x,) if x==y else (x,y))]
p=subprocess.run([str(a.graph_index)],input="\n".join(codes)+"\n",text=True,capture_output=True,check=True)
rows=[json.loads(line) for line in p.stdout.splitlines()]
require(len(rows)==len(codes),"native row count")
groups=[];off=0
for g,x,y in specs:
    n=1 if x==y else 2
    group=rows[off:off+n];off+=n
    require(all(r["graph6"]==codes[off-n+i] and r["edges"]==49*z.bit_count()
                for i,(r,z) in enumerate(zip(group,(x,) if n==1 else (x,y)))),"native input identity")
    if n==1:
        require(group[0]["canonical"]==group[0]["complement_canonical"],"singleton not self-complementary")
    else:
        require(group[0]["canonical"]==group[1]["complement_canonical"] and
                group[1]["canonical"]==group[0]["complement_canonical"],"wrong complement pair")
    groups.append(group)
require(sum(map(len,groups))==6 and len({r["canonical"] for g in groups for r in g})==6,"unique canonical records")
def one_witness(x):
    H=Graph6Selection(x["graph6"]);S=[0]
    return {"selected_vertices":S,"subgraph_graph6":H.induced(S)}
saved=[]
for group in groups:
    base=group[0];w=[one_witness(base)]
    for i,target in enumerate(group):
        transported=C.transport(base,target,w)
        graph=C.read(target["graph6"])
        # The catalogue stores the exact source counterpart label.  For a
        # self-complementary singleton this is the same literal source label;
        # it is not an independently relabelled graph6 encoding.
        complement=group[-1-i]["graph6"]
        record={"schema":"eppa-catalogue-v1","host_graph6":target["graph6"],
          "canonical_graph6":target["canonical"],"order":49,"edges":target["edges"],
          "generators":target["generators"],"connected":C.nx.is_connected(graph),
          "complement_graph6":complement,
          "minimum_vertices":1,"computed_from":base["graph6"],
          "complement_transport":target["canonical"]!=base["canonical"],
          "status":"complete","method":"order49-record-regression","witnesses":transported}
        saved.append(record)
    O.group_state(group,{r["host_graph6"]:r for r in saved if r["computed_from"]==base["graph6"]})
require(len(saved)==6,"singleton records were duplicated")
raw_rows=b"".join((json.dumps(r,separators=(",",":"))+"\n").encode("ascii") for r in saved)
with gzip.GzipFile(filename="",mode="wb",fileobj=(a.out/"sample-results.jsonl.gz").open("wb"),mtime=0,compresslevel=9) as z:z.write(raw_rows)
summary={"schema":"eppa-order49-odd-regression-v1","source_work_units":408410,"source_graphs":816730,
 "source_singletons":90,"sample_groups":len(groups),"sample_singletons":sum(len(g)==1 for g in groups),
 "sample_records":len(saved),"mask_stream_sha256":hashlib.sha256(raw).hexdigest(),
 "sample_raw_sha256":hashlib.sha256(raw_rows).hexdigest(),
 "sample_packed_sha256":hashlib.sha256((a.out/"sample-results.jsonl.gz").read_bytes()).hexdigest()}
(a.out/"payload-manifest.json").write_text(json.dumps(summary,indent=2)+"\n")
archive=a.out/"sample-recovery.zip"
with zipfile.ZipFile(archive,"w",compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for name in ("sample-results.jsonl.gz","payload-manifest.json"):z.write(a.out/name,name)
with tempfile.TemporaryDirectory() as d:
    with zipfile.ZipFile(archive) as z:z.extractall(d)
    require(Path(d,"sample-results.jsonl.gz").read_bytes()==(a.out/"sample-results.jsonl.gz").read_bytes(),"packed restore")
    require(gzip.decompress(Path(d,"sample-results.jsonl.gz").read_bytes())==raw_rows,"raw restore")
    require(Path(d,"payload-manifest.json").read_bytes()==(a.out/"payload-manifest.json").read_bytes(),"metadata restore")
summary.update(archive_sha256=hashlib.sha256(archive.read_bytes()).hexdigest(),archive_bytes=archive.stat().st_size,
               exact_packed_restore=True,exact_raw_restore=True,exact_metadata_restore=True)
(a.out/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")
print(json.dumps(summary,sort_keys=True))
