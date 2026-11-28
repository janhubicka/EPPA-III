#!/usr/bin/env python3
"""Build a small, exact names/drawing overlay for an existing EPPA snapshot.

No EPPA search, remote graph lookup or invariant-only name assignment.
Generate independent mathematical models; compare exact nauty canonical
forms, and check every adjacency of every model-to-catalogue map.
Coordinates are our own schematic constructions, not imported drawings.
"""
import argparse
import itertools
import json
import math
from pathlib import Path
import networkx as nx
import classify_eppa_witness as C
from build_eppa_catalogue import index, read, g6

MAX_ORDER=37

def ring(n,r=1.0,phase=-math.pi/2,cx=0,cy=0):
    return [[cx+r*math.cos(phase+2*math.pi*i/n),cy+r*math.sin(phase+2*math.pi*i/n)] for i in range(n)]

def rectangular(r,c):
    return [[j-(c-1)/2,i-(r-1)/2] for i in range(r) for j in range(c)]

def blocks(s,t):
    centers=ring(s,2.0) if s>1 else [[0,0]]
    rad=min(.8,4/max(3,s))
    return [p for x,y in centers for p in (ring(t,rad,cx=x,cy=y) if t>1 else [[x,y]])]

def gp(n,k):
    G=nx.Graph()
    G.add_nodes_from(range(2*n))
    G.add_edges_from((i,(i+1)%n) for i in range(n))
    G.add_edges_from((i,n+i) for i in range(n))
    G.add_edges_from((n+i,n+(i+k)%n) for i in range(n))
    return G,ring(n)+ring(n,.49)

def crown(m):
    G=nx.complete_bipartite_graph(m,m)
    G.remove_edges_from((i,m+i) for i in range(m))
    return G

def paley(p):
    squares={x*x%p for x in range(1,p)}
    G=nx.Graph();G.add_nodes_from(range(p))
    G.add_edges_from((i,j) for i in range(p) for j in range(i+1,p) if (j-i)%p in squares)
    return G

def shrikhande():
    # Cayley graph on Z4 x Z4, with differences ±(1,0), ±(0,1), ±(1,1).
    G=nx.Graph();G.add_nodes_from(range(16))
    for a,b in itertools.product(range(4),repeat=2):
        for u,v in [(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)]:
            G.add_edge(4*a+b,4*((a+u)%4)+(b+v)%4)
    return G

def coxeter():
    # Noncollinear triples of the Fano plane, adjacent when disjoint.
    lines={frozenset((a,b,a^b)) for a,b in itertools.combinations(range(1,8),2)}
    V=[frozenset(t) for t in itertools.combinations(range(1,8),3) if frozenset(t) not in lines]
    G=nx.Graph();G.add_nodes_from(range(len(V)))
    G.add_edges_from((i,j) for i,j in itertools.combinations(range(len(V)),2) if not V[i]&V[j])
    assert len(G)==28 and set(dict(G.degree()).values())=={3}
    return G

def johnson(n,k):
    vs=list(itertools.combinations(range(n),k))
    G=nx.Graph();G.add_nodes_from(range(len(vs)))
    G.add_edges_from((i,j) for i,j in itertools.combinations(range(len(vs)),2) if len(set(vs[i])&set(vs[j]))==k-1)
    return G

def triangular_layout(n):
    # A triangular array indexed by the edges {i,j} of K_n.
    # Unlike chord midpoints, its vertices never pile up in the centre.
    return [[j,i] for i,j in itertools.combinations(range(n),2)]

def tutte_layout(G):
    """Convex outer-face / barycentric drawing of a polyhedral graph."""
    G=C.normalise(G)
    ok,embedding=nx.check_planarity(G)
    if not ok:return None
    seen=set();faces=[]
    for u,v in embedding.edges():
        if (u,v) not in seen:
            faces.append(embedding.traverse_face(u,v,seen))
    outer=max(faces,key=len)
    if len(outer)<3 or len(set(outer))!=len(outer):return None
    fixed=dict(zip(outer,ring(len(outer))))
    P=[fixed.get(v,[0.,0.])[:] for v in G]
    for _ in range(600):
        Q=[fixed[v][:] if v in fixed else [sum(P[w][k] for w in G[v])/len(G[v]) for k in range(2)] for v in G]
        if max(math.dist(a,b) for a,b in zip(P,Q))<1e-9:P=Q;break
        P=Q
    return P

def heawood():
    G=nx.Graph();G.add_nodes_from(range(14))
    G.add_edges_from((i,7+(i+d)%7) for i in range(7) for d in (0,1,3))
    assert nx.is_isomorphic(G,nx.heawood_graph())
    return G,ring(7)+ring(7,.54,phase=-math.pi/2+math.pi/7)

def hypercube(d):
    G=nx.Graph();G.add_nodes_from(range(1<<d))
    G.add_edges_from((v,v^(1<<i)) for v in G for i in range(d))
    # Product of reflected Gray-code paths, keeping the actual bit labels.
    a=d//2;b=d-a
    gr=lambda k:[i^(i>>1) for i in range(1<<k)]
    x={v:i for i,v in enumerate(gr(b))};y={v:i for i,v in enumerate(gr(a))}
    P=[[x[v&((1<<b)-1)],y[v>>b]] for v in G]
    return G,P

def schlaefli_layout():
    # The standard E_i, Q_i, L_ij labels in classify_eppa_witness.
    # Two hexagons and the fifteen pairs of the six underlying indices.
    P=ring(6,1.15)+ring(6,.77,phase=-math.pi/2+math.pi/6)
    P+=ring(15,.38)
    return P

def model_list():
    models=[]
    def add(name,G,P=None,hog=None,aliases=()):
        G=C.normalise(G)
        if not 1<=len(G)<=MAX_ORDER:return
        if P is not None:
            if len(P)!=len(G) or len({tuple(round(x,7) for x in p) for p in P})!=len(G):
                raise ValueError(f"invalid template positions: {name}")
            P=[[round(float(x),6) for x in p] for p in P]
        models.append(dict(name=name,code=g6(G),coords=P,hog=hog,aliases=list(aliases)))
    # Prefer familiar individual names over parametric descriptions.
    for name,n,k,hog,builtin in [
        ("Petersen graph",5,2,660,nx.petersen_graph),
        ("Cube graph Q3",4,1,None,nx.cubical_graph),
        ("Dodecahedral graph",10,2,None,nx.dodecahedral_graph),
        ("Möbius–Kantor graph",8,3,None,nx.moebius_kantor_graph),
        ("Desargues graph",10,3,None,nx.desargues_graph),
        ("Nauru graph",12,5,None,None),
        ("Triangular prism",3,1,None,None),
        ("Pentagonal prism",5,1,None,None)]:
        G,P=gp(n,k)
        if builtin is not None:assert nx.is_isomorphic(G,builtin()),name
        if name=="Dodecahedral graph":P=tutte_layout(G)
        add(name,G,P,hog,[f"GP({n},{k})"])
    G,P=heawood();add("Heawood graph",G,P,1154)
    add("Pappus graph",nx.pappus_graph())
    add("Coxeter graph",coxeter(),None,981)
    G=nx.icosahedral_graph();add("Icosahedral graph",G,tutte_layout(G))
    G=nx.octahedral_graph();add("Octahedral graph",G,tutte_layout(G))
    add("Tetrahedral graph",nx.tetrahedral_graph(),[[0,-1],[-1,.65],[1,.65],[0,0]])
    G=nx.truncated_cube_graph();add("Truncated cube graph",G,tutte_layout(G))
    G=nx.truncated_tetrahedron_graph();add("Truncated tetrahedral graph",G,tutte_layout(G))
    add("Wagner graph",C.wagner_graph(),ring(8),aliases=["Möbius ladder M8"])
    add("Clebsch graph",C.clebsch_graph())
    add("Schläfli graph",C.schlaefli_graph(),schlaefli_layout())
    add("Shrikhande graph",shrikhande(),rectangular(4,4))
    add("Johnson graph J(6,3)",johnson(6,3))
    add("Rook graph R3",C.rook(3),rectangular(3,3),aliases=["Lattice graph L(3,3)","Paley graph P(9)"])
    add("Rook graph R4",C.rook(4),rectangular(4,4),aliases=["Lattice graph L(4,4)"])
    # Other sporadic witnesses in the manuscript.
    add("R3 prism",nx.cartesian_product(C.rook(3),nx.complete_graph(2)))
    add("R3 and its complement with matching",C.r3_union_complement_matching())
    G=nx.line_graph(nx.cubical_graph());add("Cuboctahedral graph",G,tutte_layout(G))
    G=nx.line_graph(nx.dodecahedral_graph());add("Icosidodecahedral graph",G,tutte_layout(G))
    V=list(itertools.combinations(range(7),3))
    G=nx.Graph();G.add_nodes_from(range(len(V)))
    G.add_edges_from((i,j) for i,j in itertools.combinations(G,2) if not set(V[i])&set(V[j]))
    add("Odd graph O4",G,aliases=["Kneser graph KG(7,3)"])
    G=nx.cartesian_product(nx.cartesian_product(nx.complete_graph(3),nx.complete_graph(3)),nx.complete_graph(3))
    add("Hamming graph H(3,3)",G,rectangular(3,9))
    # Exact standard families, with useful natural coordinates.
    for n in range(1,MAX_ORDER+1):
        add(f"Complete graph K{n}",nx.complete_graph(n),ring(n) if n>1 else [[0,0]])
        if n>1:add(f"Independent set on {n} vertices",nx.empty_graph(n),rectangular(1,n) if n<5 else None)
        if n>=3:
            add(f"Cycle C{n}",nx.cycle_graph(n),ring(n))
            add(f"Path P{n}",nx.path_graph(n),rectangular(1,n))
        for t in range(2,n):
            if n%t:continue
            s=n//t
            add(f"{s} disjoint cliques K{t}",C.union_of_equal_cliques(s,t),blocks(s,t))
            add(f"Complete {s}-partite graph with parts of size {t}",nx.complement(C.union_of_equal_cliques(s,t)),blocks(s,t))
        for a in range(1,n//2+1):
            b=n-a
            P=[[i-(a-1)/2,-1.4] for i in range(a)]+[[i-(b-1)/2,1.4] for i in range(b)]
            add(f"Complete bipartite graph K({a},{b})",nx.complete_bipartite_graph(a,b),P)
    for n in range(3,MAX_ORDER//2+1):
        G=nx.cycle_graph(2*n);G.add_edges_from((i,n+i) for i in range(n))
        add(f"Möbius ladder M{2*n}",G,ring(2*n))
        add(f"Crown graph on {2*n} vertices",crown(n),rectangular(2,n),aliases=[f"K({n},{n}) minus a matching"])
        add(f"Two K{n} cliques with matching",C.two_cliques_with_matching(n),rectangular(2,n))
        for k in range(1,(n-1)//2+1):
            G,P=gp(n,k)
            hog={(7,2):28482,(10,4):57192}.get((n,k))
            add(f"Generalized Petersen graph GP({n},{k})",G,P,hog)
        # The antiprism has two n-cycles, each vertex joined to the
        # corresponding and preceding vertex on the other cycle.
        G,_=gp(n,1);G.add_edges_from((i,n+(i-1)%n) for i in range(n))
        add(f"{n}-antiprism graph",G,ring(n)+ring(n,.58,phase=-math.pi/2+math.pi/n))
    for n in range(3,MAX_ORDER+1):
        if n*(n-1)//2>MAX_ORDER:break
        add(f"Triangular graph T({n})",johnson(n,2),triangular_layout(n))
        # Kneser model gives the familiar odd graphs.
        if math.comb(n,3)<=MAX_ORDER and n>=6:
            add(f"Johnson graph J({n},3)",johnson(n,3))
    for r in range(2,MAX_ORDER+1):
        for c in range(r,MAX_ORDER//r+1):
            G=nx.Graph();G.add_nodes_from(range(r*c))
            G.add_edges_from((i,j) for i,j in itertools.combinations(G,2) if i//c==j//c or i%c==j%c)
            add(f"Lattice graph L({r},{c})",G,rectangular(r,c))
    for d in range(2,6):
        G,P=hypercube(d);add(f"Hypercube Q{d}",G,P)
    for p in (5,13,17,29,37):add(f"Paley graph P({p})",paley(p),ring(p))
    for t in range(2,MAX_ORDER//5+1):
        G=nx.lexicographic_product(nx.cycle_graph(5),nx.empty_graph(t))
        add(f"C5 independent {t}-fold blow-up",G,blocks(5,t))
    return models

def signature(G):
    degree=sorted(d for _,d in G.degree())
    triangles=sorted(nx.triangles(G).values())
    return f"{len(G)}:"+",".join(map(str,degree))+":"+",".join(map(str,triangles))

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("catalogue",type=Path);p.add_argument("output",type=Path)
    a=p.parse_args()
    direct=model_list()
    # Consider all direct models before complements: prefer a known name
    # rather than "complement of X" when both are present.
    models=direct+[dict(name="Complement of "+r["name"],code=g6(nx.complement(read(r["code"]))),
                       coords=r["coords"],hog=None,aliases=[]) for r in direct]
    codes=list(dict.fromkeys(r["code"] for r in models))
    by_code={r["graph6"]:r for r in index(codes)}
    by_canon={};unique=[]
    for m in models:
        i=by_code[m["code"]];key=i["canonical"]
        if key in by_canon:
            old=unique[by_canon[key]]
            # Keep a few independently defined useful alternate names.
            if not m["name"].startswith("Complement of ") and m["name"]!=old["name"] and m["name"] not in old["aliases"] and len(old["aliases"])<4:
                old["aliases"].append(m["name"])
            if old["hog"] is None and m["hog"] is not None:old["hog"]=m["hog"]
            continue
        m=dict(m);m["signature"]=signature(read(m["code"]))
        by_canon[key]=len(unique);unique.append(m)
    manifest=json.loads((a.catalogue/"index.json").read_text())
    matches={}
    for item in manifest["orders"]:
        with (a.catalogue/item["file"]).open() as f:
            for line in f:
                r=json.loads(line)
                # No expensive re-indexing of unnamed graphs.
                if r["canonical_graph6"] in by_canon:
                    matches[r["host_graph6"]]=by_canon[r["canonical_graph6"]]
    host={}
    for i in range(0,len(matches),128):
        batch=list(itertools.islice(matches,i,i+128))
        for x in index(batch):
            k=matches[x["graph6"]]
            m=unique[k];y=by_code[m["code"]]
            if x["canonical"]!=y["canonical"]:
                raise ValueError("named graph canonical mismatch")
            P=[None]*len(x["lab"])
            for u,v in zip(y["lab"],x["lab"]):P[u]=v
            H,G=read(x["graph6"]),read(m["code"])
            if sorted(P)!=list(G) or any(G.has_edge(u,v)!=H.has_edge(P[u],P[v]) for u,v in itertools.combinations(G,2)):
                raise ValueError("invalid name/layout isomorphism")
            host[x["graph6"]]={"model":k,"map":P}
    payload={"schema":"eppa-named-graphs-v1","models":unique,"hosts":host,
             "sources":["Exact standard graph constructions and NetworkX named graph generators.",
                        "House of Graphs: Coolsaet, D'hondt and Goedgebeur, Discrete Applied Mathematics 325 (2023), 97–107. DOI 10.1016/j.dam.2022.10.013."],
             "hog_links":"Manually checked public graph pages; no automated requests to House of Graphs."}
    a.output.write_text(json.dumps(payload,ensure_ascii=False,separators=(",",":"))+"\n",encoding="utf8")
    print(f"Named graph overlay: {len(unique)} exact types, {len(host)} catalogue entries, {sum(m['hog'] is not None for m in unique)} verified House of Graphs identifiers.",flush=True)
if __name__=="__main__":main()
