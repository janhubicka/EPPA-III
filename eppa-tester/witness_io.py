"""Labelled EPPA witness data; validation checks data integrity, not EPPA."""
import json
from pathlib import Path
import networkx as nx

SCHEMA = "eppa-witnesses-v1"

def read_g6(code):
    if type(code) is not str:
        raise ValueError("graph6 must be a string")
    H=nx.from_graph6_bytes(code.encode("ascii"))
    canonical=nx.to_graph6_bytes(H,header=False).decode("ascii").rstrip("\n")
    if code!=canonical or not 1<=len(H)<=128:
        raise ValueError("noncanonical or unsupported graph6")
    return H

def _unique_keys(pairs):
    out={}
    for k,v in pairs:
        if k in out:raise ValueError(f"duplicate JSON key: {k}")
        out[k]=v
    return out

def _bad_constant(value):
    raise ValueError(f"invalid JSON constant: {value}")

def verify_cover_certificate(H,row):
    """Verify the explicit uniform-cover isomorphism, without trusting classification."""
    c = row["cover"]
    s,t,X,Y,complement,P = (c[k] for k in ("s","t","X","Y","complement","model_to_host"))
    n = len(H)
    if (type(s) is not int or type(t) is not int or s < 1 or t < 1 or
            2*s*t != n or X not in ("0","1","M","Mbar") or Y not in ("0","1")
            or type(complement) is not bool or not isinstance(P,list)
            or any(type(v) is not int for v in P) or sorted(P) != list(range(n))):
        raise ValueError("invalid cover parameters or permutation")
    if row["selected_vertices"] != sorted(P[:s*t]):
        raise ValueError("cover selection is not the certified half")
    def adjacent(u,v):
        side,i,a = u//(s*t),(u//t)%s,u%t
        side2,j,b = v//(s*t),(v//t)%s,v%t
        if side == side2:
            return i == j
        entry = X if i == j else Y
        return entry == "1" or (entry == "M" and a == b) or (entry == "Mbar" and a != b)
    for u in range(n):
        for v in range(u):
            if H.has_edge(P[u],P[v]) != (adjacent(u,v) != complement):
                raise ValueError("cover permutation does not preserve adjacency")

def read_witnesses(path):
    data = json.loads(Path(path).read_text(encoding="utf-8"),object_pairs_hook=_unique_keys,parse_constant=_bad_constant)
    if data.get("schema") != SCHEMA:
        raise ValueError("unknown witness schema")
    H = read_g6(data["host_graph6"])
    if not len(H):
        raise ValueError("empty host")
    p,q,m = (data["threshold"][k] for k in ("numerator","denominator","minimum_vertices"))
    if any(type(x) is not int for x in (p,q,m)) or not (0 <= p <= q and q > 0):
        raise ValueError("invalid threshold")
    if m != max(1,(p*len(H)+q-1)//q):
        raise ValueError("inconsistent threshold")
    status = data["status"]
    if status not in ("complete","skipped_disconnected","cover_certificate"):
        raise ValueError(f"unknown witness status: {status}")
    rows = data["witnesses"]
    if not isinstance(rows,list):
        raise ValueError("witnesses must be a list")
    if status == "complete" and m == 1 and not rows:
        raise ValueError("unthresholded nonempty host must have a maximal witness")
    if status == "skipped_disconnected" and (rows or nx.is_connected(H)):
        raise ValueError("inconsistent disconnected status")
    if status == "cover_certificate" and len(rows) != 1:
        raise ValueError("cover certificate must contain explicit half")
    result, seen = [], set()
    for row in rows:
        S = row["selected_vertices"]
        if (not isinstance(S,list) or any(type(v) is not int for v in S)
                or S != sorted(set(S)) or len(S) < m or not set(S) <= set(H)):
            raise ValueError("invalid selected vertex set")
        if tuple(S) in seen:
            raise ValueError("duplicate selection")
        seen.add(tuple(S))
        G = read_g6(row["subgraph_graph6"])
        if len(G) != len(S) or any(G.has_edge(i,j) != H.has_edge(S[i],S[j])
                                   for i in range(len(S)) for j in range(i)):
            raise ValueError("selection does not induce declared graph6")
        if status == "cover_certificate":
            verify_cover_certificate(H,row)
        result.append((row,G))
    if "obstacles" in data or "obstacles_status" in data:
        validate_obstacle_records(data,H)
    return data,H,result

def validate_obstacle_records(data,H):
    status=data.get("obstacles_status")
    rows=data.get("obstacles")
    if status!=data.get("status") or status not in ("complete","skipped_disconnected") or not isinstance(rows,list):
        raise ValueError("invalid obstacle status or list")
    if status!="complete" and rows:
        raise ValueError("incomplete obstacle search with purported complete records")
    seen=set()
    def selection(S):
        if (not isinstance(S,list) or any(type(v) is not int for v in S)
                or S!=sorted(set(S)) or not set(S)<=set(H) or len(S)<2):
            raise ValueError("invalid obstacle selection")
        return S
    def same_type(A,B):
        if hasattr(nx,"vf2pp_is_isomorphic"):
            return nx.vf2pp_is_isomorphic(A,B)
        return nx.is_isomorphic(A,B)
    for row in rows:
        S=selection(row["selected_vertices"])
        if tuple(S) in seen:raise ValueError("duplicate obstacle selection")
        seen.add(tuple(S))
        F=read_g6(row["subgraph_graph6"])
        if len(F)!=len(S) or any(F.has_edge(i,j)!=H.has_edge(S[i],S[j]) for i in range(len(S)) for j in range(i)):
            raise ValueError("wrong obstacle graph6")
        if "canonical_graph6" in row and not same_type(F,read_g6(row["canonical_graph6"])):
            raise ValueError("wrong obstacle abstract type")
        pairs=row["partial_automorphism"]
        if (not isinstance(pairs,list) or not pairs or
                any(not isinstance(p,list) or len(p)!=2 or any(type(v) is not int or v not in S for v in p) for p in pairs)):
            raise ValueError("invalid partial map")
        D,T=map(list,zip(*pairs))
        if len(set(D))!=len(D) or len(set(T))!=len(T) or set(D)|set(T)!=set(S):
            raise ValueError("partial map does not have the obstacle as support")
        if any(H.has_edge(u,v)!=H.has_edge(x,y) for u,x in pairs for v,y in pairs):
            raise ValueError("partial map is not induced")
        if type(row["strict"]) is not bool:raise ValueError("invalid strictness flag")
        if row["strict"]:
            if "positive_vertices" in row:raise ValueError("strict obstacle with positive copy")
        elif not same_type(F,H.subgraph(selection(row["positive_vertices"]))):
            raise ValueError("invalid positive copy of sensitive type")

def same_embedding_orbit(H,S,T):
    """Test whether an automorphism of H takes selection S onto T."""
    if len(S) != len(T):
        return False
    S,T = set(S),set(T)
    A,B = H.copy(),H.copy()
    nx.set_node_attributes(A,{v:v in S for v in H},"selected")
    nx.set_node_attributes(B,{v:v in T for v in H},"selected")
    return nx.is_isomorphic(A,B,node_match=nx.algorithms.isomorphism.categorical_node_match("selected",False))

def same_witness_orbits(H,left,right):
    if len(left) != len(right):
        return False
    remaining = list(right)
    for a in left:
        for i,b in enumerate(remaining):
            if same_embedding_orbit(H,a["selected_vertices"],b["selected_vertices"]):
                remaining.pop(i)
                break
        else:
            return False
    return not remaining
