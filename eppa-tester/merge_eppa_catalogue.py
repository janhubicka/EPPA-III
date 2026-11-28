#!/usr/bin/env python3
"""Merge census shards, refusing missing/duplicate hosts or inconsistent coverage."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from build_eppa_catalogue import load_order, read, induced, COUNTS, orders

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("shards",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--orders",default="1-25")
    p.add_argument("--source-commit",required=True)
    a=p.parse_args()
    a.output.mkdir(parents=True,exist_ok=True)
    manifest={"schema":"eppa-catalogue-index-v1","source_commit":a.source_commit,
              "source":"https://doi.org/10.5281/zenodo.4010122","orders":[]}
    for n in orders(a.orders):
        expected=load_order(n)
        records={}
        for path in sorted(a.shards.rglob(f"eppa{n:02d}-*.jsonl")):
            for line in path.read_text(encoding="ascii").splitlines():
                r=json.loads(line)
                code=r["host_graph6"]
                if code in records:
                    raise ValueError(f"duplicate record: {code!r}")
                if r.get("order")!=n:
                    raise ValueError("wrong order")
                if r["status"]=="complete":
                    H=read(code)
                    seen=set()
                    for w in r["witnesses"]:
                        S=w["selected_vertices"]
                        if (S!=sorted(set(S)) or not set(S)<=set(H) or
                            len(S)<r["minimum_vertices"] or induced(H,S)!=w["subgraph_graph6"] or
                            tuple(S) in seen):
                            raise ValueError("invalid witness record")
                        seen.add(tuple(S))
                elif "witnesses" in r:
                    raise ValueError("unfinished record must not claim a witness list")
                records[code]=r
        if set(records)!=set(expected):
            raise ValueError(f"order {n}: missing or extra host(s): {len(records)} vs {len(expected)}")
        for code,r in records.items():
            if r["status"]=="complete":
                c=r["complement_graph6"]
                other=records[c]
                if (other.get("complement_graph6")!=code or other["status"]!="complete" or
                    sorted(len(w["selected_vertices"]) for w in r["witnesses"])!=
                    sorted(len(w["selected_vertices"]) for w in other["witnesses"])):
                    raise ValueError("inconsistent complement result")
        output=a.output/f"eppa{n:02d}.jsonl"
        output.write_text("".join(json.dumps(records[s],separators=(",",":"))+"\n" for s in expected),
                          encoding="ascii")
        counts=Counter(r["status"] for r in records.values())
        manifest["orders"].append({"order":n,"hosts":COUNTS[n],"file":output.name,
             "sha256":sha256(output.read_bytes()).hexdigest(),"statuses":dict(counts),
             "min_vertices":sorted({r["minimum_vertices"] for r in records.values()
                                   if "minimum_vertices" in r})})
        print(n,dict(counts))
    manifest["complete"]=all(x["statuses"]=={"complete":x["hosts"]} and x["min_vertices"]==[1]
                             for x in manifest["orders"])
    (a.output/"index.json").write_text(json.dumps(manifest,indent=2)+"\n")
if __name__=="__main__":
    main()
