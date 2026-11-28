#!/usr/bin/env python3
"""Bounded diagnostic of the formerly timed-out hosts with generic search.

Keep successful/timeout status separate. Record progress counters and the
last search messages, not invented per-function timings for killed runs.
Use gprof on successful smaller relatives for an instrumented call profile.
"""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile
import time

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("catalogue",type=Path)
    p.add_argument("--binary",type=Path,required=True)
    p.add_argument("--output",type=Path,required=True)
    p.add_argument("--seconds",type=float,default=15)
    a=p.parse_args()
    a.output.mkdir(parents=True,exist_ok=True)
    rows=[]
    for path in sorted(a.catalogue.glob("eppa[0-9][0-9].jsonl")):
        for r in map(json.loads,path.read_text().splitlines()):
            if r["status"]!="complete" and r.get("computed_from")==r["host_graph6"]:
                rows.append(r)
    for r in rows:
        n=r["order"]
        host=a.output/f"host-{n}.g6"
        host.write_text(r["host_graph6"]+"\n")
        for generic in (True,False):
            label="generic" if generic else "shortcut"
            log=a.output/f"{n}-{label}.log"
            out=a.output/f"{n}-{label}.json"
            cmd=[str(a.binary.resolve()),"--format","g6","--include-disconnected",
                 "--json",str(out.resolve())]+(["--no-family-shortcuts"] if generic else [])+[str(host.resolve())]
            t0=time.monotonic()
            with log.open("w") as f:
                try:
                    p=subprocess.run(cmd,stdout=subprocess.DEVNULL,stderr=f,timeout=a.seconds)
                    status="complete" if p.returncode==0 else f"exit-{p.returncode}"
                except subprocess.TimeoutExpired:
                    status="timeout"
            print(json.dumps({"order":n,"mode":label,"status":status,
                  "wall_seconds":time.monotonic()-t0,
                  "last_progress":log.read_text()[-1800:]}),flush=True)
if __name__=="__main__": main()
