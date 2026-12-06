#!/usr/bin/env python3
"""Native exact complement-pair shard integration test on independent fixtures."""
import gzip,hashlib,io,json,random,sqlite3,tarfile,tempfile,time
from pathlib import Path
import networkx as nx
import order42_indexed as I
import build_eppa_catalogue as C

def archive(path,sparse,dense):
    rows=[]
    with tarfile.open(path,"w") as t:
        for d in range(42):
            codes=sparse if d==2 else dense if d==39 else []
            raw="".join(c+"\n" for c in codes).encode("ascii")
            z=gzip.compress(raw);m=tarfile.TarInfo(f"alltrans42_k={d:02d}.gz");m.size=len(z);t.addfile(m,io.BytesIO(z))
            rows.append(dict(degree=d,count=len(codes),sha256=hashlib.sha256(raw).hexdigest()))
    return dict(degrees=rows,archive_sha256="fixture")
def main():
    graphs=[nx.disjoint_union_all([nx.cycle_graph(n)]*(42//n)) for n in (42,21,14)]
    sparse=[C.g6(g) for g in graphs]
    rng=random.Random(42);dense=[]
    for g in graphs:
        p=list(range(42));rng.shuffle(p);h=nx.relabel_nodes(nx.complement(g),dict(enumerate(p)))
        # Insert vertices in numerical order so the fixture preserves explicit labels.
        H=nx.Graph();H.add_nodes_from(range(42));H.add_edges_from(h.edges());dense.append(C.g6(H))
    expected=dict(zip(sparse,dense));dense.reverse()
    with tempfile.TemporaryDirectory() as tmp:
        p=Path(tmp);a=p/"source.tar";cert=archive(a,sparse,dense)
        I.make_index(a,cert,2,p/"index",p/"pairs.db")
        m=I.index_manifest(p/"index",cert,2);pairs=I.load_pairs(p/"index",m,0)
        assert dict(pairs)==expected
        groups=I.exact_groups(pairs,2)
        rows={};I.solve_shard(groups,rows,time.monotonic()+90,30)
        done,statuses=I.validate(groups,rows);assert done==set(sparse) and statuses=={"complete":6}
        data=[rows[x["graph6"]] for g in groups for x in g]
        I.emit(p/"results.gz",data);assert I.load_rows(p/"results.gz")==rows
        try:I.exact_groups([[sparse[0],expected[sparse[1]]]],2)
        except ValueError:pass
        else:raise AssertionError("accepted wrong complement")
        # A truncated, re-digested input cannot silently count duplicate classes.
        cert_bad=archive(a,sparse,[dense[0],dense[0],dense[2]])
        try:I.make_index(a,cert_bad,2,p/"bad",p/"bad.db")
        except (ValueError,sqlite3.IntegrityError):pass
        else:raise AssertionError("accepted non-bijective source pairing")
        try:I.validate(groups,{data[0]["host_graph6"]:data[0]})
        except (ValueError,AssertionError):pass
        else:raise AssertionError("accepted partial complementary result")
    print("ORDER42_NATIVE_INDEX_AND_SHARD_REGRESSION_PASSED",flush=True)
if __name__=="__main__":main()
