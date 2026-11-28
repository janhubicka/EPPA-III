#!/usr/bin/env python3
"""Restartable native EPPA/obstacle searches on arbitrary graph6 lists.

Each completed host is saved atomically in its own file. A timeout or
failure is recorded explicitly, not published as a complete result.
"""
from __future__ import annotations
import argparse,hashlib,json,os,subprocess,tempfile,time
from concurrent.futures import ThreadPoolExecutor,as_completed
from fractions import Fraction
from pathlib import Path
from witness_io import read_g6,read_witnesses
HERE=Path(__file__).resolve().parent

def run_host(code,output,timeout,threshold=None,*,resume=False,solver_digest=None):
    if solver_digest is None:solver_digest=hashlib.sha256((HERE/"eppa").read_bytes()).hexdigest()
    p=Fraction(threshold or "0/1")
    # Different solver versions or thresholds never overwrite previous
    # successful (possibly very expensive) results.
    name=hashlib.sha256((code+"\n"+str(p)+"\n"+solver_digest).encode("ascii")).hexdigest()
    result=output/(name+".json")
    if resume and result.exists():
        try:
            d,H,_=read_witnesses(result);t=d["threshold"]
            if (d["host_graph6"]==code and d.get("obstacles_status")=="complete"
                    and Fraction(t["numerator"],t["denominator"])==p
                    and d.get("solver_sha256")==solver_digest):
                return {"host_graph6":code,"status":"complete","path":result.name,"resumed":True}
        except Exception:pass
    start=time.monotonic()
    with tempfile.TemporaryDirectory(dir=output,prefix=".search-") as tmp:
        tmp=Path(tmp);host=tmp/"host.g6";out=tmp/"result.json";log=tmp/"solver.log"
        host.write_text(code+"\n",encoding="ascii")
        cmd=[str(HERE/"eppa"),"--format","g6","--include-disconnected","--obstacles","--json",str(out)]
        if threshold:cmd+=["--threshold",threshold]
        status="complete";error=None
        try:
            with log.open("w") as stream:
                proc=subprocess.run(cmd+[str(host)],stdout=subprocess.DEVNULL,stderr=stream,timeout=timeout)
            if proc.returncode:
                raise RuntimeError(f"solver exit {proc.returncode}: "+log.read_text()[-1500:])
            d,_,_=read_witnesses(out);t=d["threshold"]
            if (d["host_graph6"]!=code or d.get("obstacles_status")!="complete" or
                Fraction(t["numerator"],t["denominator"])!=p):
                raise RuntimeError("solver returned incomplete or wrong host/threshold")
            d["solver_sha256"]=solver_digest
            out.write_text(json.dumps(d,separators=(",",":"))+"\n",encoding="ascii")
            os.replace(out,result)
        except subprocess.TimeoutExpired:
            status="timeout";error="per-host search limit reached"
        except Exception as e:
            status="error";error=str(e)
        r={"host_graph6":code,"status":status,"seconds":round(time.monotonic()-start,6)}
        if status=="complete":r["path"]=result.name
        else:r["error"]=error
        return r

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("graph6_file",type=Path,nargs="?")
    p.add_argument("--orders",help="Read alltransN.g6 files, e.g. 27 or 26-28")
    p.add_argument("--catalogue-dir",type=Path,default=HERE/"data"/"alltrans")
    p.add_argument("--output",type=Path,required=True)
    p.add_argument("--jobs",type=int,default=2);p.add_argument("--timeout",type=float,default=120)
    p.add_argument("--threshold",help="Filter witnesses by a/b; obstacles remain exhaustive")
    p.add_argument("--resume",action="store_true");a=p.parse_args()
    if a.jobs<1 or a.timeout<=0:p.error("positive jobs and timeout required")
    if a.threshold:
        try:
            if "/" not in a.threshold or any(not s.isdigit() or len(s)>9 for s in a.threshold.split("/")) or not 0<Fraction(a.threshold)<=1:raise ValueError()
        except (ValueError,ZeroDivisionError):p.error("threshold must be a fraction 0 < a/b <= 1")
    if bool(a.graph6_file)==bool(a.orders):p.error("choose a graph6 file or --orders")
    if a.orders:
        from build_eppa_catalogue import orders
        ns=orders(a.orders)
        if not ns or any(not 1<=n<=128 for n in ns):p.error("supported orders: 1–128")
        sources=[(a.catalogue_dir/f"alltrans{n}.g6",n) for n in ns]
    else:sources=[(a.graph6_file,None)]
    codes=[];source_info=[]
    for path,order in sources:
        blob=path.read_bytes()
        source_info.append({"file":str(path),"sha256":hashlib.sha256(blob).hexdigest(),"order":order})
        for line in blob.decode("ascii").splitlines():
            s=line.strip()
            if not s or s==">>graph6<<":continue
            s=s.removeprefix(">>graph6<<");H=read_g6(s)
            if order is not None and len(H)!=order:raise ValueError("wrong graph order in "+str(path))
            codes.append(s)
    codes=list(dict.fromkeys(codes))
    if not codes:p.error("no graph6 records")
    a.output.mkdir(parents=True,exist_ok=True)
    digest=hashlib.sha256((HERE/"eppa").read_bytes()).hexdigest()
    config={"schema":"eppa-obstacle-search-v1","solver_sha256":digest,"inputs":source_info,
            "threshold":a.threshold or "0/1","requested_hosts":len(codes)}
    (a.output/"run-config.json").write_text(json.dumps(config,indent=2)+"\n")
    failed=0
    with (a.output/"runs.jsonl").open("w") as log,ThreadPoolExecutor(max_workers=a.jobs) as pool:
        futures=[pool.submit(run_host,s,a.output,a.timeout,a.threshold,resume=a.resume,solver_digest=digest) for s in codes]
        for f in as_completed(futures):
            r=f.result();log.write(json.dumps(r,separators=(",",":"))+"\n");log.flush()
            print(json.dumps(r),flush=True);failed+=r["status"]!="complete"
    return int(bool(failed))
if __name__=="__main__":raise SystemExit(main())
