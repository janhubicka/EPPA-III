#!/usr/bin/env python3
"""Order49 immutable production checkpoint, ordinal-partitioned after pilot."""
import argparse, importlib.util, json, os, time, zipfile, gzip, hashlib
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
spec=importlib.util.spec_from_file_location("pilot",Path(__file__).with_name("order49-pilot.py"))
P=importlib.util.module_from_spec(spec);spec.loader.exec_module(P)
def require(x,m): P.check(x,m)
def pilot_data(path):
    require(P.sha(path.read_bytes())=="ccb09709b59970aa104402b7ced595bf78ae0d96c1ef57a4d1dbb5610796ba7d","pilot digest")
    with zipfile.ZipFile(path) as z:
        m=json.loads(z.read("manifest.json"))
        require(m["run_id"]==53143329180 and m["complete_groups"]==128,"pilot identity")
        excluded=set(m["attempted_ordinals"])
    pilot_excluded=set(excluded)
    hashes=[["30dceff99c4d934b1e7bee9d06c92f025fcbf6de12f7b629101febcc26d18175","99ea8bb5144d91d2a7b51425c7733992026b73957b2da647a6df1432f45fcf1f"],["7bfe3607b822ce4dbd227825c6ec2a988734a4ad3cab2b8df1b217d2b71857f0","1e1894e6d7dbaed0166dbfa40ea869e087add97269731757ea5ca3153e4c5c9f"]]
    hashes.append(["4d085f2ff9d64c06ba9c8785d0ce513568f63dcfffbdd0b82c0f65dbf6dfa5d8","320f032f766f17416924685b2b6bbfd8aa98d5bd48a37425c9a436195c65c2cf"])
    hashes.append(["9493e1445212405ee3a4a8f728770e9cad3085935f57b46715741fe9084d9751","f87615f516006a6a1a485b19ff1ee6f05f9a4844bc5102e1cb2be8d2e58cffb0"])
    hashes.append(["12a01fe4f97627112618cff73c2bdb759a7c8e9c87e63019e800e2b6e359f1a2","f87b856054e76dbfe6941392abb8ee2338cc4a4b763114b758e6c70ce4e96c66"])
    retry=set()
    for batch in range(5):
        before=set(excluded)
        todo=[i for i in range(408410) if i not in before]
        for part in (0,1):
            p=path.parent/f"b{batch}-part-{part}.zip"
            require(P.sha(p.read_bytes())==hashes[batch][part],"previous digest")
            with zipfile.ZipFile(p) as z:
                m=json.loads(z.read("manifest.json"))
                cap=[8192,32768,65536,32768,65536][batch]
                expected=todo[part::2][:cap]
                n=m["attempted_groups"]
                require(m["batch"]==batch and m["part"]==part and m["ordinals"]==expected[:n] and not excluded.intersection(m["ordinals"]),"previous assignment")
                if batch<4:
                    require(n==len(expected) and m["complete_groups"]==n,"previous completion")
                    excluded.update(expected)
                else:
                    groups=[json.loads(l) for l in gzip.decompress(z.read("source-groups.jsonl.gz")).splitlines()]
                    rows=[json.loads(l) for l in gzip.decompress(z.read("results.jsonl.gz")).splitlines()]
                    stats,_=P.validate_records(groups,rows)
                    require(stats==m["statuses"] and [g["ordinal"] for g in groups]==m["ordinals"],"prior records")
                    good={r["canonical_graph6"] for r in rows if r["status"]=="complete"}
                    for g in groups:
                        if not all(r["canonical"] in good for r in g["rows"]): retry.add(g["ordinal"])
                    excluded.update(m["ordinals"])
    q=path.parent/"b8-part-0.zip"
    require(P.sha(q.read_bytes())=="744002877e0ea8e3be402d69b9a88ed894f54a197784d18e3f58e3f9ecc68eae","batch8 digest")
    with zipfile.ZipFile(q) as z:
        m=json.loads(z.read("manifest.json"))
        require(m["batch"]==8 and m["ordinals"]==[402189] and m["complete_groups"]==0 and m["group_statuses"]=={"timeout":1},"batch8 identity")
    require(retry=={402189},"unexpected retry set")
    return excluded,retry
def assignment(state,part):
    attempted,retry=state
    todo=[i for i in range(408410) if i not in attempted]+sorted(retry)
    require(not [i for i in range(408410) if i not in attempted],"unexpected unattempted groups")
    require(part==0,"single retry part")
    return sorted(retry)
def save(path,rows,groups,meta):
    data={"results.jsonl.gz":P.packed(P.lines(rows)),
          "source-groups.jsonl.gz":P.packed(P.lines(groups))}
    meta["files"]={n:P.descriptor(b,gzip.decompress(b)) for n,b in data.items()}
    with zipfile.ZipFile(path,"x",compression=zipfile.ZIP_DEFLATED) as z:
        z.writestr("manifest.json",P.json_bytes(meta))
        for n,b in data.items():z.writestr(n,b)
def install_rook():
    import rook_order49_loader
    rook_order49_loader.install(P.C)

def solve_alternate(group,cap):
    from types import SimpleNamespace
    from fractions import Fraction
    args=SimpleNamespace(threshold=Fraction(0),timeout=cap,solver="eppa",skip_disconnected=False,family_shortcuts=True)
    rows=P.C.safe_group(group,args)
    require(all(r.get("method")=="exact-rook-line-graph" for r in rows),"rook recognition required")
    P.O.group_state(group,{r["host_graph6"]:r for r in rows})
    return rows
def solve(a,specs,excluded):
    install_rook()
    todo=assignment(excluded,a.part)
    start=time.monotonic(); deadline=start+2400
    groups=[];records=[];nextpos=0
    with ThreadPoolExecutor(max_workers=2) as pool:
        while nextpos<len(todo) and deadline-time.monotonic()>1:
            # Small indexing batches bound memory and preserve exact source labels.
            ids=todo[nextpos:nextpos+128]
            indexed=P.index_groups(specs,ids)
            active={};finished={};j=0
            def fill():
                nonlocal j
                while j<len(indexed) and len(active)<2 and deadline-time.monotonic()>1:
                    k=j;j+=1
                    active[pool.submit(solve_alternate,indexed[k]["rows"],min(90,deadline-time.monotonic()))]=k
            fill()
            while active:
                ready,_=wait(active,return_when=FIRST_COMPLETED)
                for f in ready:finished[active.pop(f)]=f.result()
                fill()
            require(sorted(finished)==list(range(j)),"nonprefix")
            groups.extend(indexed[:j])
            for k in range(j):records.extend(finished[k])
            nextpos+=j
            if j<len(indexed):break
    require(nextpos>0,"empty production")
    stats,gstats=P.validate_records(groups,records)
    meta=dict(schema="eppa-order49-production-part-v1",order=49,batch=9,part=a.part,
        previous_release_id=507228034,previous_sha256=["744002877e0ea8e3be402d69b9a88ed894f54a197784d18e3f58e3f9ecc68eae"],pilot_release_id=506489107,pilot_sha256="ccb09709b59970aa104402b7ced595bf78ae0d96c1ef57a4d1dbb5610796ba7d",
        source_mask_sha256=P.MASK_SHA,canonical_pairs_sha256=P.CANONICAL_SHA,frozen_solver=P.SOLVER,
        head_sha=os.environ["GITHUB_SHA"],run_id=int(os.environ["GITHUB_RUN_ID"]),
        solver_sha256=P.sha((P.C.HERE/"eppa").read_bytes()),
        index_binary_sha256=P.sha((P.C.HERE/"graph-index").read_bytes()),
        ordinals=todo[:nextpos],assigned_count=len(todo),attempted_groups=nextpos,
        stored_graphs=len(records),complete_graphs=stats.get("complete",0),
        complete_groups=gstats.get("complete",0),statuses=stats,group_statuses=gstats,
        seconds_limit=2400,host_timeout=90,threads=2,elapsed_seconds=round(time.monotonic()-start,3),complete=False)
    save(a.archive,records,groups,meta)
    print("ORDER49_PRODUCTION_PART",a.part,nextpos,stats,meta["elapsed_seconds"],flush=True)
def restore(a,specs,excluded):
    todo=assignment(excluded,a.part)
    with zipfile.ZipFile(a.archive) as z:
        require(len(z.namelist())==3 and set(z.namelist())=={"manifest.json","results.jsonl.gz","source-groups.jsonl.gz"} and z.testzip() is None,"inventory")
        m=json.loads(z.read("manifest.json"))
        require(m["schema"]=="eppa-order49-production-part-v1" and m["part"]==a.part and m["batch"]==9 and m["run_id"]==int(os.environ["EXPECTED_RUN"]) and m["head_sha"]==os.environ["EXPECTED_HEAD"] and m["pilot_release_id"]==506489107 and m["pilot_sha256"]=="ccb09709b59970aa104402b7ced595bf78ae0d96c1ef57a4d1dbb5610796ba7d" and m["source_mask_sha256"]==P.MASK_SHA and m["canonical_pairs_sha256"]==P.CANONICAL_SHA and m["frozen_solver"]==P.SOLVER,"provenance")
        n=m["attempted_groups"]
        require(0<n<=len(todo) and m["ordinals"]==todo[:n] and m["assigned_count"]==len(todo),"assignment")
        decoded={}
        for name in ("results.jsonl.gz","source-groups.jsonl.gz"):
            b=z.read(name);raw=gzip.decompress(b)
            require(P.descriptor(b,raw)==m["files"][name],"digest")
            decoded[name]=[json.loads(l) for l in raw.splitlines()]
        groups=decoded["source-groups.jsonl.gz"];rows=decoded["results.jsonl.gz"]
        require([g["ordinal"] for g in groups]==todo[:n],"group ordinals")
        for i in range(0,n,128):
            require(groups[i:i+128]==P.index_groups(specs,todo[i:min(i+128,n)]),"native source mismatch")
        stats,gstats=P.validate_records(groups,rows)
        require(stats==m["statuses"] and gstats==m["group_statuses"] and len(rows)==m["stored_graphs"] and stats.get("complete",0)==m["complete_graphs"] and gstats.get("complete",0)==m["complete_groups"],"counts")
    install_rook()
    for g in groups:
        expected=solve_alternate(g["rows"],90)
        codes={r["host_graph6"] for r in expected}
        require({r["host_graph6"] for r in rows}==codes and sorted(expected,key=lambda r:r["host_graph6"])==sorted(rows,key=lambda r:r["host_graph6"]),"independent exact result mismatch")
        require(all(r["status"]=="complete" for r in expected),"not complete")
    print("ORDER49_PRODUCTION_RESTORED",a.part,n,P.sha(a.archive.read_bytes()),flush=True)
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("mode",choices=("solve","restore"));p.add_argument("--part",type=int,choices=(0,1),required=True)
    for k in ("pairs","pilot","archive"):p.add_argument("--"+k,type=Path,required=True)
    a=p.parse_args();excluded=pilot_data(a.pilot);specs=P.read_source(a.pairs)
    (solve if a.mode=="solve" else restore)(a,specs,excluded)
