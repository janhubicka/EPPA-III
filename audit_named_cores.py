#!/usr/bin/env python3
"""Independent exact naming and marked switching audit, using NetworkX 3.x."""
from pathlib import Path
import itertools,json
import networkx as nx
def require(ok,msg):
    if not ok:raise ValueError(msg)
def decode(s):return nx.from_graph6_bytes(s.encode("ascii"))
def iso(G,H):
    fn=getattr(nx,"vf2pp_is_isomorphic",nx.is_isomorphic)
    return fn(G,H)
def selected(r):
    ws=[w for w in r["witnesses"] if len(w["selected_vertices"])==max(len(x["selected_vertices"]) for x in r["witnesses"])]
    return [set(w["selected_vertices"]) for w in ws]
rows=[json.loads(l)["record"] for l in Path(__file__).with_name("candidates.jsonl").read_text().splitlines()]
result=json.loads(Path(__file__).with_name("census.json").read_text())
cores=[x for x in result["cases"] if x["reduction"] is None]
require([x["order"] for x in cores]==[7,8,14,25,35,36],"unexpected core census")
R=lambda q:nx.cartesian_product(nx.complete_graph(q),nx.complete_graph(q))
F=nx.Graph();F.add_nodes_from(range(14))
F.add_edges_from((i,7+j) for i in range(7) for j in range(7) if (i-j)%7 not in {0,1,3})
lines=sorted({tuple(sorted((a,b,a^b))) for a,b in itertools.combinations(range(1,16),2)})
PG=nx.Graph();PG.add_nodes_from(lines);PG.add_edges_from((a,b) for a,b in itertools.combinations(lines,2) if not set(a)&set(b))
def q(x):
    v=[(x>>i)&1 for i in range(6)]
    return (v[0]*v[1]+v[2]*v[3]+v[4]*v[5]+v[4]+v[5])%2
V=[x for x in range(64) if q(x)]
NO=nx.Graph();NO.add_nodes_from(V);NO.add_edges_from((a,b) for a,b in itertools.combinations(V,2) if q(a^b)==0)
C=nx.Graph();C.add_nodes_from(x for x in range(32) if x.bit_count()%2==0)
C.add_edges_from((a,b) for a,b in itertools.combinations(C,2) if (a^b).bit_count()==4)
models=[nx.cycle_graph(7),nx.cycle_graph(8),F,R(5),PG,NO]
witnesses=[[nx.path_graph(3),nx.disjoint_union(nx.complete_graph(2),nx.empty_graph(1))],[nx.path_graph(3)],[nx.star_graph(4)],[nx.disjoint_union(R(3),nx.empty_graph(2))],[R(4)],[C]]
for x,M,Ws in zip(cores,models,witnesses):
    H=decode(x["host"]);r=next(r for r in rows if r["host_graph6"]==x["host"])
    require(iso(H,M),"incorrect core name")
    actual=[H.subgraph(S).copy() for S in selected(r)]
    require(all(any(iso(A,W) for W in Ws) for A in actual) and all(any(iso(A,W) for A in actual) for W in Ws),"incorrect maximum induced graph")
    print("NAMED CORE",x["order"],x["maximum"],len(actual))
H=decode(cores[-1]["host"]);r=next(r for r in rows if r["host_graph6"]==cores[-1]["host"])
S=selected(r)[0]
# The quadratic slice B(e,x)=1 for e=(1,0,0,0,0,0).
T={x for x in NO if (x>>1)&1}
require(len(T)==16 and len(S)==16,"wrong slice")
A=H.copy();B=NO.copy()
nx.set_node_attributes(A,{x:int(x in S) for x in A},"selected")
nx.set_node_attributes(B,{x:int(x in T) for x in B},"selected")
cert=json.loads(Path(__file__).with_name("quadratic-slice-certificate.json").read_text())
p=dict(enumerate(cert["source_to_quadratic_vertex"]))
require(set(p)==set(H) and set(p.values())==set(NO) and {p[x] for x in S}==T,"bad marked isomorphism certificate")
require(all(H.has_edge(a,b)==NO.has_edge(p[a],p[b]) for a,b in itertools.combinations(H,2)),"quadratic slice is not the marked maximum selection")
P=[frozenset(x) for x in itertools.combinations(range(8),4) if 0 in x]
P8=nx.Graph();P8.add_nodes_from(P);P8.add_edges_from((a,b) for a,b in itertools.combinations(P,2) if len(a&b)%2)
require(iso(PG,P8),"partition model mismatch")
for v in set(H)-S:
    N=set(H[v]);Q=nx.Graph();Q.add_nodes_from(set(H)-{v})
    Q.add_edges_from((a,b) for a,b in itertools.combinations(Q,2) if not (H.has_edge(a,b)^((a in N)!=(b in N))))
    require(iso(Q,PG),"wrong switched descendant")
    require(len(S&N)==8 and iso(Q.subgraph(S).copy(),R(4)),"wrong switched maximum selection")
print("MARKED QUADRATIC SLICE AND ALL 20 SWITCHED DESCENDANTS PASSED")
