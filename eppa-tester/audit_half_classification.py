#!/usr/bin/env python3
"""Read-only necessity audit of all stored maximal EPPA selections at >= half order."""
import argparse, gzip, json, hashlib, sys
from collections import Counter
from pathlib import Path
import networkx as nx
import classify_eppa_witness as C
from annotate_catalogue import native_iso
from graph6_selection import Graph6Selection

def run(root, expected, output):
    C._model_iso_backend = native_iso
    counts, cases, failures = Counter(), Counter(), []
    files = sorted(p for p in root.rglob("*") if p.is_file() and (p.name.endswith(".jsonl.gz") or p.name.endswith(".jsonl")) and "journal" not in p.name)
    if not files:
        raise RuntimeError(f"No data files under {root}")
    def issue(reason, r, w=None):
        counts["failures"] += 1
        failures.append({"reason":reason,"host_graph6":r.get("host_graph6"),"selection":w})
    for path in files:
        op = gzip.open if path.suffix==".gz" else open
        with op(path,"rt",encoding="ascii") as f:
            for line in f:
                r=json.loads(line)
                counts["records"]+=1
                n=r["order"]
                if r["status"]!="complete":
                    counts["incomplete"]+=1
                    continue
                counts["complete"]+=1
                if r.get("minimum_vertices")!=1 or not r.get("witnesses"):
                    issue("not a full maximal-selection record",r)
                    continue
                eligible=[w for w in r["witnesses"] if 2*len(w["selected_vertices"])>=n]
                if not eligible:
                    continue
                counts["eligible_hosts"]+=1
                H=nx.from_graph6_bytes(r["host_graph6"].encode("ascii"))
                h=Graph6Selection(r["host_graph6"])
                if len(H)!=n:
                    issue("wrong host order",r)
                    continue
                for w in eligible:
                    counts["eligible_selections"]+=1
                    try:
                        S=w["selected_vertices"]
                        if S!=sorted(set(S)) or min(S)<0 or max(S)>=n or h.induced(S)!=w["subgraph_graph6"]:
                            issue("invalid labelled selection",r,w)
                            continue
                        G=nx.from_graph6_bytes(w["subgraph_graph6"].encode("ascii"))
                        labels=C.classify_pair(H,G)
                        if not labels:
                            issue("unclassified EPPA selection",r,w)
                        else:
                            counts["classified"]+=1
                            cases.update(labels)
                    except Exception as e:
                        issue("classifier exception: "+repr(e),r,w)
    if counts["complete"]!=expected:
        counts["failures"]+=1
        failures.append({"reason":"completed coverage mismatch","expected":expected,"actual":counts["complete"]})
    report={"input":str(root),"expected_complete":expected,"counts":dict(counts),"cases":dict(cases),"failures":failures}
    output.parent.mkdir(parents=True,exist_ok=True)
    output.write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps({k:v for k,v in report.items() if k!="failures"}),flush=True)
    return bool(failures)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("root",type=Path);p.add_argument("expected",type=int);p.add_argument("output",type=Path)
    a=p.parse_args()
    sys.exit(run(a.root,a.expected,a.output))
