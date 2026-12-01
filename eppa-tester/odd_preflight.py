#!/usr/bin/env python3
"""Read-only odd-order source and exact complement-group preflight.

The even-order pair checkpoint is deliberately not reused. Odd-order middle
valencies may contain both singleton and two-member complement groups.
No census records are written by this program.
"""
import argparse
from collections import Counter
from fractions import Fraction
import gzip
import hashlib
import itertools
import json
from pathlib import Path
import re
import tarfile
from types import SimpleNamespace
import urllib.request
import networkx as nx
import build_eppa_catalogue as C
from graph6_selection import Graph6Selection

# Holt--Royle, Table 3, and Zenodo record 4010122.
SOURCES = {
    39: (48462, "d5a5ec7f713f3655e8def4f2c51d7d3d", 6_000_000),
    41: (52488, "ab836474c8918f8ece5d0ce1a4d0fd63", 7_000_000),
    43: (99880, "43be2de574b1b99a09dd6cb151cac1a1", 14_000_000),
    45: (399420, "e935078a85017ab8bc5d9a897a217b65", 55_000_000),
    47: (364724, "6e9a80a87242a49473f523ee348cfd36", 55_000_000),
}

def require(condition, message):
    if not condition:
        raise ValueError(message)

def fetch(n, path):
    total, md5, limit = SOURCES[n]
    if path.exists():
        require(path.stat().st_size <= limit, "cached archive too large")
        raw = path.read_bytes()
        require(hashlib.md5(raw).hexdigest() == md5, "cached archive MD5 mismatch")
        return hashlib.sha256(raw).hexdigest()
    path.parent.mkdir(parents=True, exist_ok=True)
    errors = []
    for url in (f"https://zenodo.org/records/4010122/files/alltrans{n}.tar?download=1",
                f"https://zenodo.org/api/records/4010122/files/alltrans{n}.tar/content"):
        try:
            request = urllib.request.Request(url, headers={"User-Agent":"EPPA-III odd census/1"})
            with urllib.request.urlopen(request, timeout=30) as f:
                raw = f.read(limit + 1)
            require(len(raw) <= limit and hashlib.md5(raw).hexdigest() == md5,
                    "archive size or MD5 mismatch")
            tmp = path.with_suffix(".tmp")
            tmp.write_bytes(raw)
            tmp.replace(path)
            return hashlib.sha256(raw).hexdigest()
        except (OSError, ValueError) as e:
            errors.append(str(e))
    raise RuntimeError("source download failed: " + "; ".join(errors))

def source(n, path):
    total, _, _ = SOURCES[n]
    require(C.COUNTS[n] == total, "published total differs from catalogue constant")
    by = {}
    with tarfile.open(path, "r:*") as archive:
        for member in archive.getmembers():
            m = re.fullmatch(rf"alltrans{n}_k=(\d+)(\.gz)?", Path(member.name).name)
            if not member.isfile() or not m:
                continue
            d = int(m[1])
            require(0 <= d < n and d % 2 == 0 and d not in by, "invalid degree member")
            raw = archive.extractfile(member).read()
            if m[2]:
                raw = gzip.decompress(raw)
            codes = [s.strip().removeprefix(b">>graph6<<").decode("ascii")
                     for s in raw.splitlines() if s.strip() and s.strip()!=b">>graph6<<"]
            require(len(codes) == len(set(codes)), "duplicate within degree")
            for code in codes:
                require(Graph6Selection(code).order == n, "invalid graph6 order")
            by[d] = codes
    require(set(by) == set(range(0,n,2)), "missing feasible degree member")
    require(sum(map(len,by.values())) == total, "source count mismatch")
    require(len({c for v in by.values() for c in v}) == total, "duplicate graph6")
    require(all(len(by[d]) == len(by[n-1-d]) for d in by), "complement valency count mismatch")
    return by

def indexed_groups(n, by):
    entries = []
    for d, codes in sorted(by.items()):
        for i in range(0,len(codes),512):
            batch = C.index(codes[i:i+512])
            for a in batch:
                require(a["edges"]*2 == n*d, "native degree mismatch")
                require(sorted(a["lab"]) == list(range(n)) and
                        sorted(a["complement_lab"]) == list(range(n)), "invalid native labels")
                orbit = {0}
                todo = [0]
                for v in todo:
                    for g in a["generators"]:
                        if g[v] not in orbit:
                            orbit.add(g[v]); todo.append(g[v])
                require(len(orbit) == n, "source is not vertex transitive")
            entries.extend(batch)
    require(len({a["canonical"] for a in entries}) == len(entries), "duplicate isomorphism classes")
    groups = list(C.group_hosts(entries,n))
    require(sum(len(g) for _,g in groups)==len(entries), "group coverage mismatch")
    for key,g in groups:
        a=g[0]
        if len(g)==1:
            require(n%4==1 and a["canonical"]==a["complement_canonical"]
                    and 4*a["edges"]==n*(n-1), "invalid self-complement")
        else:
            require(len(g)==2 and a["canonical"]==g[1]["complement_canonical"]
                    and a["complement_canonical"]==g[1]["canonical"], "nonreciprocal complement")
    return groups

def independent_group_check(g):
    a=g[0]; b=g[-1]; n=len(a["lab"])
    A=C.read(a["graph6"]); B=C.read(b["graph6"])
    # Construct and verify the actual complement isomorphism without using
    # the production transport routine, including the singleton case.
    p=dict(zip(a["lab"],b["complement_lab"]))
    require(set(p)==set(range(n)) and set(p.values())==set(range(n)), "bad map")
    require(all(A.has_edge(i,j)!=B.has_edge(p[i],p[j])
                for i,j in itertools.combinations(range(n),2)), "bad complement map")

def exact_small(H):
    """Independent literal EPPA oracle, only for the tiny regressions.

    A partial isomorphism may have different domain and image, both inside
    the selection. Record the union of each nonextendible map; a selection
    is good iff it contains none of those unions.
    """
    n=len(H)
    require(n<=7, "exhaustive oracle only supports tiny graphs")
    autos=list(nx.algorithms.isomorphism.GraphMatcher(H,H).isomorphisms_iter())
    bad=set()
    for k in range(1,n+1):
        for D in itertools.combinations(range(n),k):
            for P in itertools.permutations(range(n),k):
                if not all(H.has_edge(D[i],D[j])==H.has_edge(P[i],P[j])
                           for i,j in itertools.combinations(range(k),2)):
                    continue
                if not any(all(a[x]==p for x,p in zip(D,P)) for a in autos):
                    bad.add(frozenset(D)|frozenset(P))
    good=[frozenset(S) for k in range(1,n+1)
          for S in itertools.combinations(range(n),k)
          if not any(B<=frozenset(S) for B in bad)]
    return {S for S in good if not any(S<T for T in good)},autos

def regressions():
    args=SimpleNamespace(threshold=Fraction(0),timeout=30,solver="eppa",
                         skip_disconnected=False,family_shortcuts=True)
    for H in (nx.cycle_graph(5),nx.cycle_graph(7)):
        codes=[C.g6(H)]
        if not nx.is_isomorphic(H,nx.complement(H)):
            codes.append(C.g6(nx.complement(H)))
        groups=list(C.group_hosts(C.index(codes),len(H)))
        require(len(groups)==1 and len(groups[0][1])==len(codes), "small group count")
        g=groups[0][1]; independent_group_check(g)
        rows=C.solve_group(g,args)
        require(len(rows)==len(codes), "singleton duplication")
        for r in rows:
            require(r["status"]=="complete", "small exact solver failure")
            G=C.read(r["host_graph6"]); expected,autos=exact_small(G)
            if len(G)==5:
                require(expected=={frozenset(range(5))}, "C5 oracle sanity check")
            else:
                require(len(expected)==14 and all(len(S)==3 for S in expected),
                        "C7 (or complement) oracle sanity check")
            actual={frozenset(a[v] for v in w["selected_vertices"])
                    for w in r["witnesses"] for a in autos}
            require(actual==expected, f"independent exhaustive maxima disagreement: "
                    f"host={r['host_graph6']} method={r['method']} "
                    f"missing={sorted(map(sorted,expected-actual))} "
                    f"extra={sorted(map(sorted,actual-expected))}")
    for n in SOURCES:
        H=nx.empty_graph(n)
        codes=[C.g6(H),C.g6(nx.complement(H))]
        g=list(C.group_hosts(C.index(codes),n))[0][1]
        independent_group_check(g)
        rows=C.solve_group(g,args)
        require(len(rows)==2 and all(r["status"]=="complete" and
            any(w["selected_vertices"]==list(range(n)) for w in r["witnesses"])
            for r in rows), "solver order support failed")
        # Also call the native solver directly on a connected full-size
        # complete graph; the empty graph reduction alone is insufficient.
        r=C.solve_connected(codes[1],30,"eppa",family_shortcuts=False)
        require(r["status"]=="complete" and
            any(w["selected_vertices"]==list(range(n)) for w in r["witnesses"]),
            "native solver width check failed")
    H=nx.Graph(nx.paley_graph(41))
    require(H.number_of_edges()==410, "bad Paley example")
    g=list(C.group_hosts(C.index([C.g6(H)]),41))[0][1]
    require(len(g)==1, "full-size self-complement not recognised")
    independent_group_check(g)

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--order",type=int,choices=sorted(SOURCES),required=True)
    p.add_argument("--archive",type=Path,required=True)
    p.add_argument("--report",type=Path,required=True)
    a=p.parse_args()
    regressions()
    sha=fetch(a.order,a.archive)
    by=source(a.order,a.archive)
    groups=indexed_groups(a.order,by)
    # Check every singleton plus a deterministic spread of ordinary groups.
    stride=max(1,len(groups)//128)
    for i,(_,g) in enumerate(groups):
        if len(g)==1 or i%stride==0:
            independent_group_check(g)
    hist=Counter(len(g) for _,g in groups)
    report={"schema":"eppa-odd-preflight-v1","order":a.order,
            "source_graphs":sum(map(len,by.values())),
            "archive_md5":SOURCES[a.order][1],"archive_sha256":sha,
            "degree_counts":{d:len(v) for d,v in sorted(by.items())},
            "complement_groups":len(groups),"self_complementary":hist[1],
            "ordinary_pairs":hist[2],"independent_regressions":"passed",
            "census_started":False}
    a.report.write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report),flush=True)

if __name__=="__main__":
    main()
