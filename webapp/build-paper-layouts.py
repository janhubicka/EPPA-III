#!/usr/bin/env python3
"""Recover the paper's original drawing coordinates without rerunning EPPA.

The coordinate files are the inputs of cp-c5.sh, cp-r3.sh, cp-schlafli.sh,
etc. The original vector PDFs contain their Ipe XML. Extract only their
actual graph paths and vertex coordinates, and validate the result against
an independent graph model. Each model-to-catalogue map is checked against
ALL adjacencies, including nonedges.

The output is a small separate presentation asset, not a modification of
the checksummed name registry or of the census. Both complement orientations
are covered. The original paper's three coincident Schlaefli vertices are
separated for mouse interaction; the R4 grid is bowed to expose the edges
that the printed figure omits. Every edge remains present in the browser.
"""
import gzip
import hashlib
import itertools
import json
import math
from pathlib import Path
import re
import sys
import xml.etree.ElementTree as ET
import zlib
from collections import Counter,defaultdict
import importlib.util
import networkx as nx

ROOT=Path(__file__).resolve().parents[1]
T=ROOT/"eppa-tester"
sys.path.insert(0,str(T))
import classify_eppa_witness as C

def require(ok,msg):
    if not ok:raise ValueError(msg)

def g6(G):
    # Preserve numerical labels, not NetworkX's incidental insertion order.
    H=nx.Graph()
    H.add_nodes_from(range(len(G)))
    H.add_edges_from(G.edges())
    return nx.to_graph6_bytes(H,header=False).decode("ascii").strip()

def read(code):
    return nx.from_graph6_bytes(code.encode("ascii"))

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def iso(G,H,S=None,U=None):
    # The abstract product models can have tuple labels. Normalize
    # those only; a labelled catalogue graph and a marked set must
    # retain their original numerical vertex identifiers.
    if set(G)!=set(range(len(G))):
        require(S is None,"cannot relabel a marked source")
        G=C.normalise(G)
    if set(H)!=set(range(len(H))):
        require(U is None,"cannot relabel a marked target")
        H=C.normalise(H)
    if len(G)!=len(H) or G.number_of_edges()!=H.number_of_edges():
        return None
    if S is not None:
        if U is None or len(S)!=len(U):return None
        G,H=G.copy(),H.copy()
        nx.set_node_attributes(G,{v:int(v in S) for v in G},"mark")
        nx.set_node_attributes(H,{v:int(v in U) for v in H},"mark")
    if hasattr(nx,"vf2pp_isomorphism"):
        m=nx.vf2pp_isomorphism(G,H,node_label="mark" if S is not None else None)
    else:
        match=nx.algorithms.isomorphism.GraphMatcher(G,H,node_match=(
            nx.algorithms.isomorphism.categorical_node_match("mark",0) if S is not None else None))
        m=next(match.isomorphisms_iter(),None)
    if m is None:return None
    P=[m[v] for v in range(len(G))]
    require(sorted(P)==list(range(len(H))) and all(
        G.has_edge(u,v)==H.has_edge(P[u],P[v]) for u,v in itertools.combinations(G,2)
    ),"invalid graph isomorphism")
    if S is not None:require({P[v] for v in S}==set(U),"invalid marked isomorphism")
    return P

def signature(G):
    N={v:set(G[v]) for v in G}
    pair=Counter((int(G.has_edge(u,v)),len(N[u]&N[v])) for u,v in itertools.combinations(G,2))
    return (len(G),tuple(sorted(map(len,N.values()))),tuple(sorted(pair.items())))

def source_record(name,G,P,source,selected=(),note=""):
    n=len(G)
    require(set(G)==set(range(n)) and len(P)==n,"wrong drawing order: "+name)
    P=[[round(float(x),6),round(float(y),6)] for x,y in P]
    require(all(math.isfinite(x) for p in P for x in p) and len(set(map(tuple,P)))==n,
            "coincident or nonfinite drawing vertices: "+name)
    require(set(selected)<=set(G),"invalid preferred drawing selection")
    return dict(name=name,code=g6(G),coords=P,source=source.relative_to(ROOT).as_posix(),
                source_sha256=digest(source),preferred=sorted(selected),adaptation=note)

def txt(name,file,expected=None):
    path=T/file
    data=[]
    for line in path.read_text().splitlines():
        if not line.strip():continue
        m=re.fullmatch(r"\s*([-\d.]+)\s+([-\d.]+)(?:\s+([-\d.]+))?\s+\[([^\]]*)\]\s*",line)
        require(m is not None,"invalid saved coordinate line: "+file)
        data.append((float(m[1]),float(m[2]),float(m[3] or 1),list(map(int,m[4].split()))))
    G=nx.empty_graph(len(data))
    for u,(_,_,_,ns) in enumerate(data):
        require(len(set(ns))==len(ns) and all(0<=v<len(G) and v!=u for v in ns),"invalid source adjacency")
        G.add_edges_from((u,v) for v in ns)
    if expected is not None:require(iso(G,expected) is not None,"wrong mathematical source graph: "+file)
    P=[(x,y) for x,y,_,_ in data]
    S=[u for u,(_,_,w,_) in enumerate(data) if w>1]
    note=""
    if file=="schlafli.txt":
        repeated=defaultdict(list)
        for v,p in enumerate(P):repeated[p].append(v)
        coincident=[(p,V) for p,V in repeated.items() if len(V)>1]
        require(len(coincident)==1 and len(coincident[0][1])==3,"expected three central projection vertices")
        (x,y),V=coincident[0]
        require(not any(G.has_edge(u,v) for u,v in itertools.combinations(V,2)),"unexpected central edges")
        for j,v in enumerate(V):
            angle=-math.pi/2+2*math.pi*j/3
            P[v]=(x+13*math.cos(angle),y+13*math.sin(angle))
        note="Original polytope projection; three coincident central vertices separated for interaction."
    return source_record(name,G,P,path,S,note)

def ipe_page(path):
    """The vector source is embedded as an Ipe stream in the original PDF."""
    raw=path.read_bytes()
    m=re.search(rb"/Type\s*/Ipe\b\s*/Length\s+(\d+)\s*/Filter\s*/FlateDecode\s*>>\s*stream\r?\n",raw)
    require(m is not None,"missing embedded Ipe vector source: "+str(path))
    xml=zlib.decompress(raw[m.end():m.end()+int(m[1])])
    root=ET.fromstring(xml)
    pages=root.findall("page")
    require(len(pages)==1,"expected one original Ipe page")
    return pages[0]

def transform(el,p):
    a,b,c,d,e,f=map(float,el.get("matrix","1 0 0 1 0 0").split())
    x,y=p
    # Ipe uses a mathematical y-axis, unlike SVG.
    return (a*x+c*y+e,-(b*x+d*y+f))

def objects(page,layer=None):
    current=None
    for el in page:
        if el.get("layer") is not None:current=el.get("layer")
        if layer is None or current==layer:
            yield el

def pdf_graph(name,file,expected,layer=None):
    path=T/"data/base_figures"/file
    page=ipe_page(path)
    markers=[];segments=[]
    for el in objects(page,layer):
        if el.tag=="use" and el.get("name","").startswith("mark/disk"):
            p=transform(el,list(map(float,el.get("pos").split())))
            if not any(math.dist(p,q)<.05 for q in markers):markers.append(p)
        elif el.tag=="path":
            start=last=None
            for l in (el.text or "").strip().splitlines():
                tokens=l.split()
                if len(tokens)==3 and tokens[-1] in ("m","l"):
                    p=transform(el,list(map(float,tokens[:2])))
                    if tokens[-1]=="m":start=last=p
                    else:
                        require(last is not None,"path without move")
                        if math.dist(last,p)>.01:segments.append((last,p))
                        last=p
                elif tokens==["h"]:
                    require(start is not None and last is not None,"path close without start")
                    if math.dist(last,start)>.01:segments.append((last,start))
                    last=start
                else:
                    require(not tokens,"unsupported graph path in "+file+": "+l)
    def vertex(p):
        options=[v for v,q in enumerate(markers) if math.dist(p,q)<.08]
        require(len(options)==1,"ambiguous vector endpoint in "+file+": "+str(p))
        return options[0]
    G=nx.empty_graph(len(markers))
    for p,q in segments:
        u,v=vertex(p),vertex(q)
        require(u!=v,"loop in original drawing")
        G.add_edge(u,v)
    # Clebsch's Ipe file contains a decorative unused marker. It is not
    # incident with any graph path. The independent model confirms that
    # the actual graph has exactly sixteen degree-five vertices.
    used=[v for v in G if G.degree(v)]
    require(len(used)==len(expected),"wrong vertex count in "+file)
    P=[markers[v] for v in used]
    G=nx.relabel_nodes(G.subgraph(used).copy(),{v:i for i,v in enumerate(used)})
    require(iso(G,expected) is not None,"original vector drawing does not represent "+name)
    return source_record(name,G,P,path)

def rook_four():
    path=T/"data/base_figures/fourgrid.pdf"
    page=ipe_page(path)
    # The first panel's 16 marks have no matrix. Translated marks belong
    # to the second panel. The caption specifies all edges in each row
    # and column, so the drawn strokes are not the full edge set.
    marks={}
    for el in page:
        if el.tag=="use" and el.get("name","").startswith("mark/disk") and el.get("matrix") is None:
            p=transform(el,list(map(float,el.get("pos").split())))
            marks[p]=el.get("stroke")=="black"
    X=sorted({x for x,y in marks});Y=sorted({y for x,y in marks})
    require(len(X)==len(Y)==4 and len(marks)==16 and all((x,y) in marks for x in X for y in Y),
            "unexpected original fourgrid markers")
    G=nx.empty_graph(16)
    G.add_edges_from((u,v) for u,v in itertools.combinations(G,2) if u//4==v//4 or u%4==v%4)
    require(iso(G,C.rook(4)) is not None,"wrong R4 model")
    # Preserve the row/column order and gently bow both sets of lines.
    # At the fitted 320x260 scale this keeps every other vertex clear of
    # every edge by about fifteen pixels; no long edge passes through a dot.
    P=[(c+.26*((r-1.5)**2-.25),r+.26*((c-1.5)**2-.25))
       for r,c in itertools.product(range(4),repeat=2)]
    S=[4*r+c for r,c in itertools.product(range(4),repeat=2) if marks[X[c],Y[r]]]
    return source_record("Rook graph R4",G,P,path,S,
        "Manuscript grid; rows and columns gently bowed to display all 48 edges without concealed vertices.")

def homogeneous():
    path=T/"generate_uhgraphs.py"
    spec=importlib.util.spec_from_file_location("uhgraphs",path)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    output=[]
    def capture(name,expected):
        def write(coords,edges,filename):
            G=nx.empty_graph(len(coords));G.add_edges_from(edges)
            require(iso(G,expected) is not None,"wrong homogeneous figure model")
            output.append(source_record(name,G,coords,path))
        module.write_svg=write
    capture("Cycle C5",nx.cycle_graph(5));module.generate_c5()
    capture("Rook graph R3",C.rook(3));module.generate_r3()
    capture("4 disjoint cliques K4",C.union_of_equal_cliques(4,4));module.generate_4k4()
    return output

def models():
    R=C.rook(3);P=nx.cycle_graph(5)
    d=[
        txt("Taylor double of C5","c5-1.txt",C.taylor_double(P)),
        txt("Pentagonal prism","c5-2.txt",nx.cartesian_product(P,nx.complete_graph(2))),
        txt("Complement of C5[K2]","c5-3.txt",nx.complement(C.clique_extension(P))),
        txt("R3 prism","r3_1.txt",nx.cartesian_product(R,nx.complete_graph(2))),
        txt("R3 and its complement with matching","r3_2.txt",C.r3_union_complement_matching()),
        txt("Matched rook-variant graph","r3_3.txt"),
        txt("Complement of R3[K2]","r3_4.txt",nx.complement(C.clique_extension(R))),
        txt("Taylor double of R3","r3_5.txt",C.taylor_double(R)),
        txt("Wagner graph","wagner.txt",C.wagner_graph()),
        txt("Petersen graph","petersen.txt",nx.petersen_graph()),
        txt("Johnson graph J(6,3)","johnson-petersen.txt",C.johnson(6,3)),
        txt("Schläfli graph","schlafli.txt",C.schlaefli_graph()),
        txt("Taylor double of the independent graph on five vertices","g10-004-pretty.txt",C.taylor_double(nx.empty_graph(5))),
        txt("Taylor double of the independent graph on three vertices","taylor-double.txt",C.taylor_double(nx.empty_graph(3))),
        pdf_graph("Clebsch graph","clebsch.pdf",C.clebsch_graph()),
        pdf_graph("Icosahedral graph","icosahedron.pdf",nx.icosahedral_graph(),layer="alpha"),
        rook_four(),
    ]+homogeneous()
    # Direct source drawings take precedence over inherited complement
    # drawings. The same geometrical positions can be used for complements,
    # but adjacency is always reconstructed from that graph's own graph6.
    return d+[dict(m,name="Complement of "+m["name"],code=g6(nx.complement(read(m["code"]))))
              for m in d]

def read_file(p):
    if p.is_file():return p.read_text(encoding="utf-8")
    return gzip.decompress(Path(str(p)+".gz").read_bytes()).decode("utf-8")

def records(site,n,manifest,shards):
    order=next((x for x in manifest["orders"] if x["order"]==n),None)
    require(order is not None,"unpublished manuscript-example order "+str(n))
    p=site/"catalogue"/order["file"]
    if p.is_file() or Path(str(p)+".gz").is_file():
        files=[p]
    else:
        spec=shards[str(n)]
        files=[site/f"browser-catalogue/{n:02d}/{i:03d}.jsonl" for i,c in enumerate(spec["counts"]) if c]
    for p in files:
        for line in read_file(p).splitlines():
            if line:yield json.loads(line)

def clearance(p,a,b):
    x,y=b[0]-a[0],b[1]-a[1]
    t=max(0,min(1,((p[0]-a[0])*x+(p[1]-a[1])*y)/(x*x+y*y)))
    return math.hypot(p[0]-a[0]-t*x,p[1]-a[1]-t*y)

def drawing_cost(G,P,S):
    """Bounded geometry-only score for a representative of one exact orbit."""
    E=[(u,v) for u,v in G.edges() if u in S and v in S]
    def cross(a,b,c):
        return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    cost=0.
    for i,(u,v) in enumerate(E):
        a,b=P[u],P[v]
        for w in G:
            if w not in (u,v):
                d=clearance(P[w],a,b)
                if d<.055:cost+=18*(1-d/.055)**2
        for x,y in E[:i]:
            if x in (u,v) or y in (u,v):continue
            c,d=P[x],P[y]
            if cross(a,b,c)*cross(a,b,d)<-1e-12 and cross(c,d,a)*cross(c,d,b)<-1e-12:
                cost+=1
    return cost

def best_pair_map(G,H,m,P,S,gens):
    """Use marked source coordinates when possible, otherwise a bounded
    exact orbit of S. The actual selected vertices NEVER change."""
    Q=read(m["code"]);preferred=m["preferred"]
    if preferred and len(preferred)==len(S):
        if {P[u] for u in preferred}==set(S):return P,"marked source"
        q=iso(Q,H,preferred,S)
        if q is not None:return q,"marked source"
    # For Clebsch and Schlaefli the unmarked source is shared by several
    # paper panels. A bounded orbit sample chooses a clear highlighting,
    # without claiming to reproduce the exact selected panel.
    n=len(H);xy=[None]*n
    for u,v in enumerate(P):xy[v]=m["coords"][u]
    lo=[min(p[k] for p in xy) for k in range(2)]
    scale=max(max(p[k] for p in xy)-lo[k] for k in range(2))
    xy=[[(p[k]-lo[k])/scale for k in range(2)] for p in xy]
    start=tuple(sorted(S));todo=[(start,tuple(range(n)))];seen={start}
    best=P;best_cost=drawing_cost(H,xy,set(S))
    for U,g in todo:
        for a in gens:
            V=tuple(sorted(a[u] for u in U))
            if V in seen:continue
            t=tuple(a[v] for v in g);seen.add(V);todo.append((V,t))
            if len(todo)>=192:break
        if len(todo)>=192:break
    for U,g in todo[1:]:
        cost=drawing_cost(H,xy,set(U))
        if cost<best_cost-1e-10:
            inv=[None]*n
            for u,v in enumerate(g):inv[v]=u
            best=[inv[v] for v in P];best_cost=cost
    require(sorted(best)==list(range(n)) and all(Q.has_edge(u,v)==H.has_edge(best[u],best[v])
            for u,v in itertools.combinations(Q,2)),"bad orbit alignment")
    return best,"bounded representative alignment"

def main(site):
    ms=models()
    sig=defaultdict(list)
    for i,m in enumerate(ms):sig[signature(read(m["code"]))].append(i)
    manifest=json.loads(read_file(site/"catalogue/index.json"))
    shard_path=site/"browser-catalogue/index.json"
    shards=json.loads(read_file(shard_path))["orders"] if shard_path.exists() else {}
    gallery=json.loads((ROOT/"webapp/classification-gallery-examples.json").read_text())
    wanted={e["code"]:e for e in gallery}
    entries={};matched_models=set()
    for n in sorted({len(read(m["code"])) for m in ms}):
        candidates={k:v for k,v in sig.items() if k[0]==n}
        degrees={k[1] for k in candidates}
        for row in records(site,n,manifest,shards):
            H=read(row["host_graph6"])
            if tuple(sorted(d for _,d in H.degree())) not in degrees:continue
            ids=candidates.get(signature(H),[])
            if not ids:continue
            valid=[]
            for i in ids:
                m=ms[i];Q=read(m["code"])
                P=list(range(n)) if m["code"]==row["host_graph6"] else iso(Q,H)
                if P is not None:
                    matched_models.add(i);valid.append((i,P))
            if not valid:continue
            # Direct input has priority, preserving exact saved labellings.
            i,P=valid[0]
            if ms[i]["code"]==row["host_graph6"]:P=list(range(n))
            m=ms[i];code=row["host_graph6"]
            require(row["status"]=="complete" and row["minimum_vertices"]==1,"incomplete manuscript graph")
            entry=dict(model=i,map=P,pair_maps={})
            e=wanted.get(code)
            if e is not None:
                S=e["selection"]
                require(any(w["selected_vertices"]==S for w in row["witnesses"]),"gallery selection missing")
                for a in row["generators"]:
                    require(sorted(a)==list(range(n)) and all(H.has_edge(u,v)==H.has_edge(a[u],a[v])
                            for u,v in itertools.combinations(H,2)),"invalid ambient generator")
                p,kind=best_pair_map(read(m["code"]),H,m,P,S,row["generators"])
                entry["pair_maps"][",".join(map(str,S))]=dict(map=p,alignment=kind)
            entries[code]=entry
    require(matched_models==set(range(len(ms))),"a manuscript source has no exact published match: "+
            ", ".join(ms[i]["source"] for i in set(range(len(ms)))-matched_models))
    # Both orientations of every named sporadic drawing, all saved rook
    # and pentagon variants and the actual homogeneous models must match.
    require(all(e["code"] in entries for e in gallery if e["id"] in
                {"1-cycle","1-rook","3a-taylor",*(f"4{x}" for x in "abcdefghijk")}),
            "missing manuscript layout for a requested example")
    payload=dict(schema="eppa-paper-layouts-v1",models=ms,records=entries)
    (site/"paper-layouts.json").write_text(json.dumps(payload,ensure_ascii=False,separators=(",",":"))+"\n",
                                          encoding="utf-8")
    print("PAPER_LAYOUTS",json.dumps(dict(source_models=len(ms)//2,exact_graphs=len(entries),
          matched_gallery=sum(e["code"] in entries for e in gallery),
          aligned_pairs=sum(len(r["pair_maps"]) for r in entries.values()),
          sources=[m["source"] for m in ms[:len(ms)//2]]),ensure_ascii=False),flush=True)

if __name__=="__main__":
    main(Path(sys.argv[1]))
