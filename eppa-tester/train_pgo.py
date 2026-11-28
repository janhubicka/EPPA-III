#!/usr/bin/env python3
"""Build a GCC PGO-tuned EPPA BFS solver and optionally benchmark it.

Training and use share the absolute executable name, source paths and flags.
No profiles are reused between builds; no interrupted training run is accepted.
The default optimized binary is NOT replaced. Native tuning is optional.
"""
from __future__ import annotations

import argparse
import itertools
import json
import os
from pathlib import Path
import resource
import shlex
import shutil
import statistics
import subprocess
import tempfile
import time
import networkx as nx

import classify_eppa_witness as C
from witness_io import read_witnesses, same_witness_orbits

HERE = Path(__file__).resolve().parent

def code(G):
    return nx.to_graph6_bytes(G, header=False).decode("ascii").strip()

def johnson(n, k):
    V = list(itertools.combinations(range(n), k))
    G = nx.empty_graph(len(V))
    G.add_edges_from((i,j) for i,j in itertools.combinations(range(len(V)),2)
                     if len(set(V[i]) & set(V[j])) == k-1)
    return G

def rook(n):
    return nx.cartesian_product(nx.complete_graph(n), nx.complete_graph(n))

def prism(n):
    return nx.cartesian_product(nx.cycle_graph(n), nx.complete_graph(2))

def training_corpus():
    # Keep the expensive held-out cases out of this profile. These graphs
    # exercise large successful selections, failure pruning, nontransitive
    # seeds, strong symmetry and the homogeneous fast path.
    graphs = [
        ("rook4", rook(4)),
        ("johnson6-3", johnson(6,3)),
        ("triangular7", johnson(7,2)),
        ("rook5", rook(5)),  # substantial search at a larger order
        ("prism9", prism(9)),
        ("cube4", nx.hypercube_graph(4)),
        ("cover18", C.generalised_cover_model(3,3,"M","1")),
        ("icosahedron", nx.icosahedral_graph()),
        ("circulant23", nx.circulant_graph(23,[1,3])),
        ("dense-circulant19", nx.complement(nx.circulant_graph(19,[1,4]))),
        ("path8", nx.path_graph(8)),
        ("equal-cliques", nx.disjoint_union_all([nx.complete_graph(4)]*4)),
    ]
    return [(name,code(G)) for name,G in graphs]

def held_out():
    graphs = [
        ("prism12", prism(12), False),
        ("clebsch", C.clebsch_graph(), False),
        ("cover20", C.generalised_cover_model(2,5,"Mbar","0"), False),
        ("circulant25", nx.circulant_graph(25,[1,3,7]), False),
        ("triangular8", johnson(8,2), True),
        ("schlafli", C.schlaefli_graph(), True),
        ("nontransitive9", nx.disjoint_union(nx.path_graph(5),nx.cycle_graph(4)), False),
    ]
    return [(name,code(G),long) for name,G,long in graphs]

def pkg_flags(kind):
    try:
        return shlex.split(subprocess.check_output(["pkg-config",kind,"nauty"],text=True,stderr=subprocess.DEVNULL))
    except (OSError,subprocess.CalledProcessError):
        return ["-lnauty"] if kind=="--libs" else []

def cpu_time():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime+r.ru_stime

def run_case(exe, work, name, g6, timeout):
    host=work/"input.g6"
    out=work/"witnesses.json"
    log=work/"solver.log"
    host.write_text(g6+"\n",encoding="ascii")
    out.unlink(missing_ok=True)
    start=time.monotonic()
    c0=cpu_time()
    try:
        with log.open("w") as err:
            subprocess.run([str(exe),"--format","g6","--include-disconnected","--json",str(out),str(host)],
                           stdout=subprocess.DEVNULL,stderr=err,cwd=work,timeout=timeout,check=True)
    except (subprocess.CalledProcessError,subprocess.TimeoutExpired) as exc:
        raise RuntimeError(f"{name}: {exc}\n"+log.read_text()[-3000:]) from exc
    wall=time.monotonic()-start
    cpu=cpu_time()-c0
    data,H,_=read_witnesses(out)
    if data["status"]!="complete" or data["host_graph6"]!=g6:
        raise RuntimeError(f"{name}: incomplete or incorrectly labelled search")
    return H,data["witnesses"],{"wall_seconds":wall,"cpu_seconds":cpu,"orbits":len(data["witnesses"])}

def same(H,expected,actual):
    return expected==actual or same_witness_orbits(H,expected,actual)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--native",action="store_true",help="Add -march=native to BOTH reference and PGO builds")
    p.add_argument("--output",type=Path,default=HERE/"eppa-pgo")
    p.add_argument("--report",type=Path,default=HERE/"pgo-report.json")
    p.add_argument("--cxx",default=os.environ.get("CXX","g++"))
    p.add_argument("--cxxflags",default=os.environ.get("CXXFLAGS","-O3 -std=c++17 -Wall -Wextra -pedantic"))
    p.add_argument("--training-file",type=Path,help="Replace default training corpus with graph6 lines")
    p.add_argument("--training-repeat",type=int,default=1)
    p.add_argument("--timeout",type=float,default=300,help="Per-process timeout; failed training aborts")
    p.add_argument("--benchmark",action="store_true")
    p.add_argument("--repeats",type=int,default=3,help="Held-out repetitions (large graphs use --large-repeats)")
    p.add_argument("--large-repeats",type=int,default=1)
    p.add_argument("--keep-reference",type=Path,help="Optional matching unprofiled reference executable")
    a=p.parse_args()
    if min(a.training_repeat,a.repeats,a.large_repeats)<1 or a.timeout<=0:
        p.error("positive repetitions and timeout required")
    a.output=a.output.resolve()
    a.report=a.report.resolve()
    if a.output in (HERE/"eppa",HERE/"eppa_transversal") or a.output.suffix in (".cpp",".h"):
        p.error("choose a distinct PGO executable, not a default solver or source")
    train=training_corpus()
    if a.training_file:
        train=[(f"custom-{i+1}",s.strip().removeprefix(">>graph6<<"))
               for i,s in enumerate(a.training_file.read_text().splitlines())
               if s.strip() and s.strip()!=">>graph6<<"]
    if not train:
        p.error("empty training corpus")
    for _,g6 in train:
        nx.from_graph6_bytes(g6.encode("ascii"))
    if a.benchmark:
        # Reject even isomorphic or complementary training/holdout leakage.
        from networkx.algorithms.isomorphism import GraphMatcher
        for name,g6,_ in held_out():
            H=nx.from_graph6_bytes(g6.encode("ascii"))
            for tr,c in train:
                G=nx.from_graph6_bytes(c.encode("ascii"))
                if len(G)==len(H):
                    for A in (G,nx.complement(G)):
                        if A.number_of_edges()==H.number_of_edges() and nx.is_isomorphic(A,H):
                            p.error(f"training graph {tr} overlaps held-out host {name}")
    cxx=shlex.split(a.cxx)
    flags=shlex.split(a.cxxflags)
    if any(f.startswith(("-fprofile-","-march=")) for f in flags):
        p.error("pass --native for CPU tuning; do not specify profile flags manually")
    if a.native:
        flags+=["-march=native"]
    flags+=["-DEPPA_WITH_NAUTY"]+pkg_flags("--cflags")
    libs=pkg_flags("--libs")
    version=subprocess.check_output(cxx+["--version"],text=True).splitlines()[0]
    result={"compiler":version,"flags":flags,"libs":libs,"training":[],"held_out":[],
            "native":a.native,"training_repeat":a.training_repeat}
    def report():
        a.report.parent.mkdir(parents=True,exist_ok=True)
        a.report.write_text(json.dumps(result,indent=2)+"\n")
    with tempfile.TemporaryDirectory(prefix="eppa-pgo-") as tmp:
        work=Path(tmp).resolve()
        exe=work/"eppa"
        ref=work/"reference"
        profile=work/"profile"
        profile.mkdir()
        def compile(target,extra):
            # GCC embeds the output name in its .gcda filenames. Do not use
            # different names for instrumentation and profile-use stages.
            cmd=cxx+flags+extra+[str(HERE/"eppa.cpp"),str(HERE/"nauty_backend.cpp"),"-o",str(target)]+libs
            print(shlex.join(cmd),flush=True)
            subprocess.run(cmd,cwd=HERE,check=True)
        compile(exe,["-fprofile-generate="+str(profile)])
        for _ in range(a.training_repeat):
            for name,g6 in train:
                _,_,stats=run_case(exe,work,name,g6,a.timeout)
                result["training"].append({"name":name,"graph6":g6,**stats})
                print("TRAIN",name,json.dumps(stats),flush=True)
                report()
        if not list(profile.rglob("*.gcda")):
            raise RuntimeError("GCC did not write any profile counters")
        use=["-fprofile-use="+str(profile),"-fprofile-correction",
             "-fprofile-partial-training","-Werror=missing-profile","-Werror=coverage-mismatch"]
        compile(exe,use)
        result["profile_use_flags"]=[f if not f.startswith("-fprofile-use=") else "-fprofile-use=<fresh profile directory>" for f in use]
        result["profile_counter_files"]=len(list(profile.rglob("*.gcda")))
        if a.benchmark or a.keep_reference:
            compile(ref,[])
        if a.benchmark:
            for name,g6,long in held_out():
                expected=None
                by={"reference":[],"pgo":[]}
                for i in range(a.large_repeats if long else a.repeats):
                    modes=("reference","pgo") if i%2==0 else ("pgo","reference")
                    for mode in modes:
                        H,w,stats=run_case(ref if mode=="reference" else exe,work,name,g6,a.timeout)
                        if expected is None:
                            expected=w
                        elif not same(H,expected,w):
                            raise RuntimeError(f"PGO changes maximal witness orbits on {name}")
                        by[mode].append(stats)
                        print("TEST",name,mode,json.dumps(stats),flush=True)
                base=statistics.median(r["wall_seconds"] for r in by["reference"])
                tuned=statistics.median(r["wall_seconds"] for r in by["pgo"])
                row={"name":name,"graph6":g6,"order":len(H),"orbits_agree":True,
                     "reference_median_seconds":base,"pgo_median_seconds":tuned,
                     "speedup":base/tuned,"samples":by}
                result["held_out"].append(row)
                print("SUMMARY",name,json.dumps({k:v for k,v in row.items() if k!="samples"}),flush=True)
                report()
        a.output.parent.mkdir(parents=True,exist_ok=True)
        # Install only after successful compilation/training and requested comparisons.
        shutil.copy2(exe,a.output)
        if a.keep_reference:
            a.keep_reference.parent.mkdir(parents=True,exist_ok=True)
            shutil.copy2(ref,a.keep_reference)
        result["complete"]=True
        report()
        print("PGO executable:",a.output,flush=True)

if __name__=="__main__":
    main()
