#!/usr/bin/env python3
"""Independently audit every vertex, edge, highlight, and exact share link."""
import gzip
import json
from collections import Counter
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import urlsplit, parse_qs
import sys

class Gallery(HTMLParser):
    def __init__(self):
        super().__init__()
        self.fig=None
        self.group=None
        self.figures={}
    def handle_starttag(self,tag,attrs):
        a=dict(attrs)
        if tag=="figure" and "data-example" in a:
            assert self.fig is None
            key=a["data-example"]
            assert key not in self.figures
            self.fig={"case":a["data-case"],"code":a["data-b"],
                      "S":list(map(int,a["data-selection"].split(","))),"graphs":{},"links":[]}
            self.figures[key]=self.fig
        if self.fig is None:
            return
        if tag=="g" and "data-graph" in a:
            k=a["data-graph"]
            assert k not in self.fig["graphs"]
            self.group={"nodes":[],"edges":[],"points":{}}
            self.fig["graphs"][k]=self.group
        if tag=="circle" and self.group is not None:
            v=int(a["data-v"])
            assert v not in self.group["points"]
            self.group["points"][v]=(float(a["cx"]),float(a["cy"]))
            self.group["nodes"].append((v,a["data-highlighted"]))
        if tag=="line" and self.group is not None:
            u,v=int(a["data-u"]),int(a["data-v"])
            self.group["edges"].append((u,v,a["data-highlighted"],
                (float(a["x1"]),float(a["y1"])),(float(a["x2"]),float(a["y2"]))))
        if tag=="a" and a.get("class") in ("gallery-link","gallery-open"):
            self.fig["links"].append(a["href"])
    def handle_startendtag(self,tag,attrs):
        self.handle_starttag(tag,attrs)
    def handle_endtag(self,tag):
        if tag=="g":
            self.group=None
        if tag=="figure":
            self.fig=None

def read(site,path):
    p=site/path
    return p.read_text(encoding="utf-8") if p.is_file() else gzip.decompress(Path(str(p)+".gz").read_bytes()).decode("utf-8")

def adjacency(code):
    n=ord(code[0])-63
    b="".join(f"{ord(c)-63:06b}" for c in code[1:])
    assert len(b)>=n*(n-1)//2
    E=set();k=0
    for j in range(n):
        for i in range(j):
            if b[k]=="1":E.add((i,j))
            k+=1
    assert "1" not in b[k:]
    return n,E

def main(site):
    items=json.loads((Path(__file__).parent/"classification-gallery-examples.json").read_text(encoding="utf-8"))
    G=Gallery()
    G.feed(read(site,"classification.html"))
    assert len(items)==len(G.figures)==19
    assert Counter(x["case"] for x in items)==Counter({"1":3,"2":1,"3a":2,"3b":1,"3c":1,**{f"4{x}":1 for x in "abcdefghijk"}})
    rows={};cases={}
    for n in sorted({ord(x["code"][0])-63 for x in items}):
        wanted={x["code"] for x in items if ord(x["code"][0])-63==n}
        cases.update(json.loads(read(site,f"cases/cases{n:02d}.json")))
        p=site/f"catalogue/eppa{n:02d}.jsonl"
        if p.is_file() or Path(str(p)+".gz").is_file():
            sources=[read(site,f"catalogue/eppa{n:02d}.jsonl")]
        else:
            sources=[gzip.decompress(q.read_bytes()).decode("utf-8") for q in sorted((site/f"browser-catalogue/{n:02d}").glob("*.jsonl.gz"))]
        for source in sources:
            for l in source.splitlines():
                r=json.loads(l)
                if r["host_graph6"] in wanted:
                    rows[r["host_graph6"]]=r
    for item in items:
        fig=G.figures[item["id"]];code=item["code"];S=item["selection"];n,E=adjacency(code);selected=set(S)
        assert (fig["code"],fig["case"],fig["S"])==(code,item["case"],S)
        row=rows[code]
        assert row["status"]=="complete" and row["minimum_vertices"]==1 and 2*len(S)>=n
        selection=next(w for w in row["witnesses"] if w["selected_vertices"]==S)
        An,AE=adjacency(selection["subgraph_graph6"])
        assert An==len(S) and AE=={(i,j) for j in range(len(S)) for i in range(j) if (S[i],S[j]) in E}
        k=item["case"];prefix=f"Case {k}:" if len(k)==1 else f"Case {k[0]}({k[1]}):"
        assert cases[code]["status"]=="complete" and any(c.startswith(prefix) for c in cases[code]["pairs"][",".join(map(str,S))]["cases"])
        assert len(fig["links"])==2
        for href in fig["links"]:
            url=urlsplit(href)
            assert url.path=="index.html" and parse_qs(url.query)=={"host":[code],"vertices":[",".join(map(str,S))]}
        assert set(fig["graphs"])==({"B"} if len(S)==n else {"A","B"})
        for name,g in fig["graphs"].items():
            expected=set(range(n)) if name=="B" else selected
            assert Counter(v for v,h in g["nodes"])==Counter(expected)
            assert all(h==str(v in selected).lower() for v,h in g["nodes"])
            points=g["points"]
            assert len(set(points.values()))==len(expected)
            assert all(0<x<500 and 30<y<260 for x,y in points.values())
            actual=Counter()
            for u,v,h,p,q in g["edges"]:
                assert u<v and p==points[u] and q==points[v]
                assert h==str(u in selected and v in selected).lower()
                actual[u,v]+=1
            assert actual==Counter((u,v) for u,v in E if u in expected and v in expected),(item["id"],name)
    print("Illustrated classification: all 19 pairs, exact selection URLs, adjacency and highlight layers verified.",flush=True)

if __name__=="__main__":
    main(Path(sys.argv[1]))
