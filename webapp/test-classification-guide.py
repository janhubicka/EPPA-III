#!/usr/bin/env python3
"""Every direct host link must match the exact complete case annotation."""
import gzip
import json
import re
from html.parser import HTMLParser
from pathlib import Path
import sys
from urllib.parse import urlsplit, parse_qs

class Guide(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.card=None
        self.links={}
        self.searches={}
    def handle_starttag(self,tag,attrs):
        a=dict(attrs)
        if tag=="article" and "data-sporadic" in a:
            self.card=a["data-sporadic"]
        if tag=="a" and "data-orientation" in a:
            key=(self.card,a["data-orientation"])
            assert key not in self.links
            q=parse_qs(urlsplit(a["href"]).query)
            assert urlsplit(a["href"]).path=="index.html" and set(q)=={"host"} and len(q["host"])==1
            self.links[key]=q["host"][0]
        if tag=="a" and "data-search" in a:
            k=a["data-search"]
            assert k not in self.searches
            self.searches[k]=parse_qs(urlsplit(a["href"]).query)
    def handle_endtag(self,tag):
        if tag=="article":
            self.card=None

def read(path):
    zipped=path.with_suffix(path.suffix+".gz")
    if zipped.is_file():
        return gzip.decompress(zipped.read_bytes()).decode("utf-8")
    return path.read_text(encoding="utf-8")

def main(site):
    guide=Guide()
    guide.feed((site/"classification.html").read_text(encoding="utf-8"))
    expected={}
    catalogue={}
    for n in (8,10,12,16,18,20,27):
        cases=json.loads(read(site/f"cases/cases{n:02d}.json"))
        for code,row in cases.items():
            for label in row.get("outer_cases",[]):
                m=re.match(r"^Case 4\(([a-k])\):",label)
                c=re.match(r"^Complement orientation of \[Case 4\(([a-k])\):",label)
                if m or c:
                    key=((m or c)[1],"original" if m else "complement")
                    assert key not in expected and row["status"]=="complete",(key,row)
                    expected[key]=code
        # These orders have complete per-order files in the published
        # snapshot; when using browser shards, read those instead.
        raw=site/f"catalogue/eppa{n:02d}.jsonl"
        if raw.is_file() or raw.with_suffix(".jsonl.gz").is_file():
            records=read(raw).splitlines()
            for line in records:
                r=json.loads(line)
                if r["host_graph6"] in expected.values():
                    catalogue[r["host_graph6"]]=r
        else:
            for p in sorted((site/f"browser-catalogue/{n:02d}").glob("*.jsonl.gz")):
                for line in gzip.decompress(p.read_bytes()).splitlines():
                    r=json.loads(line)
                    if r["host_graph6"] in expected.values():
                        catalogue[r["host_graph6"]]=r
    assert len(expected)==22 and guide.links==expected,(guide.links,expected)
    assert len(set(guide.links.values()))==22
    for a in "abcdefghijk":
        p,q=(guide.links[a,k] for k in ("original","complement"))
        assert catalogue[p]["complement_graph6"]==q and catalogue[q]["complement_graph6"]==p
        assert all(catalogue[s]["status"]=="complete" and catalogue[s]["minimum_vertices"]==1 for s in (p,q))
    known=["1","2","3a","3b","3c","4"]
    all_known=",".join(known)
    searches={"classified":{"classes":[all_known],"occupancy":["1/2"]},
              "primitive":{"classes":[all_known],"occupancy":["1/2"],"group":["primitive"]},
              "imprimitive":{"classes":[all_known],"occupancy":["1/2"],"group":["imprimitive"]},
              "outside-third":{"classes":["other"],"occupancy":["1/3"]},
              "outside-quarter":{"classes":["other"],"occupancy":["1/4"]},
              "outside-all":{"classes":["other"]}}
    for k in known:
        searches["half-"+k]={"classes":[k],"occupancy":["1/2"]}
        searches["all-"+k]={"classes":[k]}
    assert guide.searches==searches,(guide.searches,searches)
    print("Classification guide: 22 exact labelled hosts, 11 verified complementary pairs, 18 validated family links.",flush=True)

if __name__=="__main__":
    main(Path(sys.argv[1]))
