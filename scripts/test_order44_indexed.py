#!/usr/bin/env python3
"""Independent labelled complement index, multi-degree worker and merge regression."""
import gzip,hashlib,io,json,random,sqlite3,tarfile,tempfile,time,shutil
from pathlib import Path
from types import SimpleNamespace
import networkx as nx
import order44_indexed as I
import build_eppa_catalogue as C

def circulant(d):
    H=nx.Graph();H.add_nodes_from(range(44))
    for u in H:
        for k in range(1,d//2+1):H.add_edge(u,(u+k)%44)
        if d%2:H.add_edge(u,(u+22)%44)
    return H

def fixture(path):
    rng=random.Random(44);by={};expected={}
    for d in range(22):
        graphs=[circulant(d)] if d!=2 else [nx.disjoint_union_all([nx.cycle_graph(n)]*(44//n)) for n in (44,22,11)]
        codes=[];dense=[]
        for g in graphs:
            c=C.g6(g);p=list(range(44));rng.shuffle(p)
            h=nx.relabel_nodes(nx.complement(g),dict(enumerate(p)))
            H=nx.Graph();H.add_nodes_from(range(44));H.add_edges_from(h.edges());z=C.g6(H)
            codes.append(c);dense.append(z);expected[c]=z
        by[d]=codes;by[43-d]=dense[::-1]
    cert=dict(schema='eppa-order44-source-v1',order=44,source_graphs=sum(map(len,by.values())),
        source_pairs=sum(map(len,by.values()))//2,archive_md5=I.S.MD5,archive_sha256='fixture',archive_bytes=0,degrees=[])
    with tarfile.open(path,"w") as tar:
        for d in range(44):
            raw="".join(c+"\n" for c in by[d]).encode("ascii")
            z=gzip.compress(raw);m=tarfile.TarInfo(f"alltrans44_k={d:02d}.gz");m.size=len(z);tar.addfile(m,io.BytesIO(z))
            cert['degrees'].append(dict(degree=d,count=len(by[d]),sha256=hashlib.sha256(raw).hexdigest()))
    return cert,by,expected

def reject(f):
    try:f()
    except (ValueError,AssertionError,sqlite3.IntegrityError):return
    raise AssertionError("invalid fixture accepted")

def main():
    with tempfile.TemporaryDirectory() as tmp:
        p=Path(tmp);arc=p/'source.tar';cert,by,expected=fixture(arc)
        I.S.TOTAL=cert['source_graphs'];I.ARCHIVE_SHA=cert['archive_sha256']
        I.write(p/'cert.json',cert);I.CERT_SHA=I.digest((p/'cert.json').read_bytes())
        I.initialize(p/'cert.json',p/'data')
        for d in (0,1,2):
            I.make_index(arc,cert,d,p/'index'/f'degree{d:02d}',p/f'{d}.db')
            m=I.index_manifest(p/'index'/f'degree{d:02d}',cert,d)
            pairs=I.load_pairs(p/'index'/f'degree{d:02d}',m,0)
            assert dict(pairs)=={c:expected[c] for c in by[d]}
        reject(lambda:I.exact_groups([[by[2][0],expected[by[2][1]]]],2))
        q=dict(order=44,mode="indexed-multidegree",runners=2,seconds=120,host_timeout=30,checkpoint='base1',minimum_checkpoint_graphs=0,parts=[[[0,0]],[[2,0]]],**{'pass':1})
        req=p/'request.json';I.write(req,q)
        args=SimpleNamespace(request=req,root=p/'data',index=p/'index',base='base1',index_commit='index1',results=p/'results',part=None)
        duplicate=dict(q,parts=[[[2,0]],[[2,0]]]);I.write(req,duplicate);reject(lambda:I.setup(args))
        I.write(req,q);oldcap=I.MAX_PAIRS;I.MAX_PAIRS=2;reject(lambda:I.setup(args));I.MAX_PAIRS=oldcap
        for i in (0,1):
            I.worker(SimpleNamespace(**{**vars(args),'part':i,'results':p/'results'/f'order44-indexed-part-{i}'}))
        # Check the exact per-shard result and reject a missing complementary record.
        m=I.index_manifest(p/'index/degree02',cert,2);groups=I.exact_groups(I.load_pairs(p/'index/degree02',m,0),2)
        rows=I.load_rows(p/'results/order44-indexed-part-1/degree02/shard0000.jsonl.gz')
        assert I.validate(groups,rows)==(set(by[2]),{'complete':6})
        reject(lambda:I.validate(groups,{by[2][0]:rows[by[2][0]]}))
        report=p/'results/order44-indexed-part-1/report.json'
        good=I.read(report);bad=json.loads(json.dumps(good));bad['updated'][0]['complete_pairs']-=1;I.write(report,bad)
        prior={f.relative_to(p/'data'):f.read_bytes() for f in (p/'data').rglob('*') if f.is_file()}
        reject(lambda:I.merge(args));I.write(report,good)
        assert {f.relative_to(p/'data'):f.read_bytes() for f in (p/'data').rglob('*') if f.is_file()}==prior
        # An artifact with one missing exact complement must fail even
        # if its report is intact, and the sibling verifier may not publish.
        affected=p/'results/order44-indexed-part-1/degree02/shard0000.jsonl.gz'
        saved_artifact=affected.read_bytes()
        I.emit(affected,[r for c,r in rows.items() if c!=expected[by[2][0]]])
        reject(lambda:I.merge(args))
        assert {f.relative_to(p/'data'):f.read_bytes() for f in (p/'data').rglob('*') if f.is_file()}==prior
        affected.write_bytes(saved_artifact)
        malformed=json.loads(json.dumps(good));malformed['solver_sha256']='not-a-sha256';I.write(report,malformed)
        reject(lambda:I.merge(args))
        # Native builds on different runner CPU types legitimately differ
        # under -march=native; accept distinct exact binary attestations.
        cpu_specific=json.loads(json.dumps(good));cpu_specific['solver_sha256']='0'*64;I.write(report,cpu_specific)
        shutil.copytree(p/'data',p/'serial')
        I.merge(SimpleNamespace(**{**vars(args),'root':p/'serial','merge_workers':1}))
        I.merge(args)
        assert {f.relative_to(p/'serial'):f.read_bytes() for f in (p/'serial').rglob('*') if f.is_file()}=={f.relative_to(p/'data'):f.read_bytes() for f in (p/'data').rglob('*') if f.is_file()}
        summary=I.read(p/'data/summary.json');assert summary['complete_graphs']==8 and summary['pass']==1
        print("ORDER44_PARALLEL_VERIFIER_BYTE_EQUIVALENCE_PASSED",flush=True)
        assert summary['parallel_workers'][0]['solver_sha256']!=summary['parallel_workers'][1]['solver_sha256']
        assert summary['strata'][0]['complete'] and summary['strata'][2]['complete']
        reject(lambda:I.setup(args))
        saved={f.relative_to(p/'data'):f.read_bytes() for f in (p/'data').rglob('*.gz')}
        q.update(checkpoint='base2',minimum_checkpoint_graphs=8,parts=[[[1,0]],[]]);q['pass']=2;I.write(req,q)
        args.base='base2';args.results=p/'results2'
        for i in (0,1):
            I.worker(SimpleNamespace(**{**vars(args),'part':i,'results':args.results/f'order44-indexed-part-{i}'}))
        I.merge(args);summary=I.read(p/'data/summary.json');assert summary['complete_graphs']==10 and summary['pass']==2
        assert all((p/'data'/f).read_bytes()==b for f,b in saved.items())
        assert summary['strata'][1]['complete']
    print("ORDER44_MULTI_DEGREE_NATIVE_INDEX_WORKER_MERGE_REGRESSION_PASSED",flush=True)
if __name__=="__main__":main()

