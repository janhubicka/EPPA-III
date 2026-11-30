"""Independent checks of the structural formulas, including both hard pairs."""
import itertools, sys, time
from collections import Counter
from pathlib import Path
import networkx as nx
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from exact_double_families import solve, ORDER36_CROWN_CODES

CODES=["_tm||}~nt|vnm~l~t~{~~??@_?I_?YO?\\C?NO_ByA?^gC@~OCB}OAB|g?`|y?C]~O?Rn|??l~y??v~x~~o??","_{eCKA@_C?o?_@_?O?N~~?????J~{Z~{\\~xk^}ZJ~NWN{|`^fz?^fz?nN|_Br~W@X~z?@f~k?G~~W??~~W?C"]
DENSE=["_~rMEF?oM?W@o?o?w?E?@_??n~xv~p|~o~nwN}}@~|oF~|?N~u@N~]AF}~A@}~p?N^}O?v~y??~~w?A??^~{","_~~~~~}~^v}~z~v~v~{??_?@~~y?@q?@o_@ZG?Uo_Cva?R]A@E~A@E~?`B^wGOv}?cE~{AOZ~oB?v~wB?v~w"]

def models(m,t=2):
    G=nx.Graph();G.add_nodes_from(range(4*m))
    for u,v in itertools.combinations(G,2):
        s,i,j=u//(2*m),(u//2)%m,u%2
        a,b,c=v//(2*m),(v//2)%m,v%2
        if ((i!=b) if s==a else (i,j)==(b,c)):G.add_edge(u,v)
    H=nx.Graph();H.add_nodes_from(range(2*m*t))
    for u,v in itertools.combinations(H,2):
        s,i=u//(m*t),(u//t)%m
        a,b=v//(m*t),(v//t)%m
        if (s==a and i==b) or (s!=a and i!=b):H.add_edge(u,v)
    return G,H

def independent_eppa(H,S,auts):
    """Check every induced partial injection using the full independently
    enumerated host group, not the structural argument."""
    masks={(u,v):0 for u in S for v in S}
    for i,p in enumerate(auts):
        for u in S:
            if p[u] in S:masks[u,p[u]] |= 1<<i
    count=0
    def visit(i,domain,image,allowed):
        nonlocal count
        count+=1
        if not allowed:return False
        if i==len(S):return True
        u=S[i]
        if not visit(i+1,domain,image,allowed):return False
        for v in S:
            if v in image or any(H.has_edge(u,a)!=H.has_edge(v,b) for a,b in zip(domain,image)):continue
            if not visit(i+1,domain+[u],image+[v],allowed&masks[u,v]):return False
        return True
    assert visit(0,[],[],(1<<len(auts))-1)
    return count

def main():
    checks=0
    for H in models(3):
        auts=list(nx.algorithms.isomorphism.GraphMatcher(H,H).isomorphisms_iter())
        for G in (H,nx.complement(H)):
            r=solve(G,audit=True);assert r is not None
            for w in r["witnesses"]:checks+=independent_eppa(G,w["selected_vertices"],auts)
            print("small",r["method"],len(auts),Counter(map(len,r["recognition"]["selections"])),r["recognition"]["pair_invariant_maximal_sets"],flush=True)
    print("independent partial map nodes",checks,flush=True)
    assert checks==13354
    expected=[("exact-cocktail-prism",65058,{16:1,8:4,2:2}),("exact-clique-blown-crown",65034,{16:1,8:4,4:1})]
    for i,(s,t) in enumerate(zip(CODES,DENSE)):
        for side,code in (("sparse",s),("dense",t)):
            H=nx.from_graph6_bytes(code.encode());start=time.monotonic();r=solve(H,audit=True);assert r is not None
            got=(r["method"],r["recognition"]["pair_invariant_maximal_sets"],dict(Counter(map(len,r["recognition"]["selections"]))))
            assert got==expected[i],got
            print("actual",i,side,got,round(time.monotonic()-start,3),flush=True)
def order36_crown():
    from fractions import Fraction
    from types import SimpleNamespace
    import build_eppa_catalogue as C
    from benchmarks.profile_complement_pairs import equal_orbits, marked_keys
    start=time.monotonic()
    codes=sorted(ORDER36_CROWN_CODES)
    groups=list(C.group_hosts(C.index(codes),36))
    assert len(groups)==1 and len(groups[0][1])==2
    entries=groups[0][1]
    assert [x["edges"] for x in entries]==[306,324]
    args=SimpleNamespace(threshold=Fraction(0),timeout=30,solver="eppa",skip_disconnected=False,family_shortcuts=True)
    rows=C.solve_group(entries,args)
    assert len(rows)==2
    for row in rows:
        code=row["host_graph6"]
        # Independent exhaustive necessary pair-invariant maxima on both original labels.
        exact=solve(C.read(code),audit=True)
        assert exact["method"]=="exact-clique-blown-crown"
        assert exact["recognition"]["pair_invariant_maximal_sets"]==261131
        assert row["status"]=="complete" and row["method"]==exact["method"]
        assert Counter(len(w["selected_vertices"]) for w in row["witnesses"])=={18:1,9:4,4:1}
        assert equal_orbits(code,row["witnesses"],exact["witnesses"])
        assert len(marked_keys(code,row["witnesses"]))==6
    print("ORDER36_CROWN_EXACT_VERIFIED",dict(orbits=6,independent_maxima_per_host=261131,elapsed=round(time.monotonic()-start,3)),flush=True)

if __name__=="__main__":
    main()
    order36_crown()
