#!/usr/bin/env python3
"""Persistent, exact source-pair shards and bounded disjoint order-44 census.

The complete original degree streams are indexed once. SQLite enforces a
bijection of exact complementary canonical classes; only original graph6
labellings are written to the immutable index. Subsequent jobs re-index
only their selected shards, and independently check every saved pair.
"""
import argparse,gzip,hashlib,json,sqlite3,tarfile,time,sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor,ThreadPoolExecutor,wait,FIRST_COMPLETED
from fractions import Fraction
from pathlib import Path
from types import SimpleNamespace
import order44_source as S
import order32_pilot as P
import odd_census as O
import build_eppa_catalogue as C
from extend_order import pending_rows

# Load only the separately proved structural reduction from the current
# census branch.  C, pending_rows, graph-index and the solver above remain
# imported from the unchanged frozen gate selected by the workflow.
_CURRENT_TESTER=Path(__file__).resolve().parents[1]/"eppa-tester"
sys.path.insert(0,str(_CURRENT_TESTER))
import exact_rectangular_rook as R
import exact_double_crown as DC
import exact_matched_cocktail as MC
import exact_clique_double_crown as CDC

N=44
SHARD=4096
SCHEMA="eppa-order44-sharded-v1"
INDEX_SCHEMA="eppa-order44-pair-index-v1"
require=S.require
P.N=N
def read(p):return json.loads(p.read_text())
def write(p,x):p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2)+"\n")
def digest(b):return hashlib.sha256(b).hexdigest()
def shard_name(i):return f"shard{i:04d}.jsonl.gz"
def emit(p,rows):
    p.parent.mkdir(parents=True,exist_ok=True)
    raw=b"".join((json.dumps(r,separators=(",",":"))+"\n").encode("ascii") for r in rows)
    with p.open("wb") as f:
        with gzip.GzipFile(filename="",mode="wb",fileobj=f,mtime=0,compresslevel=5) as z:z.write(raw)
    return dict(file=p.name,raw_sha256=digest(raw),packed_sha256=digest(p.read_bytes()))
def index_rows(codes,d):
    rows=C.index(codes)
    require([x["graph6"] for x in rows]==codes,"native index changed labelling or order")
    for x in rows:
        P.checked_index(x,d)
        require(sorted(x["lab"])==list(range(N)) and sorted(x["complement_lab"])==list(range(N)),"invalid index labels")
    return rows
def degree_stream(tar,item,expected,d):
    m,z=item;raw=tar.extractfile(m);require(raw is not None,"missing degree member")
    f=gzip.GzipFile(fileobj=raw) if z else raw
    sha=hashlib.sha256();count=0;batch=[]
    try:
        for l in f:
            s=l.strip()
            if not s or s==b">>graph6<<":continue
            s=s.removeprefix(b">>graph6<<")
            require(len(s)==159 and s[0]==N+63 and min(s)>=63 and max(s)<=126 and ((s[-1]-63)&3)==0 and sum(s[1:].translate(S.POPCOUNT))==N*d//2,"invalid source graph6")
            sha.update(s+b"\n");count+=1;batch.append(s.decode("ascii"))
            if len(batch)==512:yield batch;batch=[]
        if batch:yield batch
    finally:f.close();raw.close()
    require(dict(degree=d,count=count,sha256=sha.hexdigest())==expected,"source degree stream digest mismatch")
def make_index(archive,cert,d,out,db):
    require(0<=d<N//2,"invalid complementary degree")
    require(not out.exists(),"immutable index already exists")
    counts=cert["degrees"];n=counts[d]["count"]
    require(n==counts[43-d]["count"] and n>0,"wrong index degree size")
    out.mkdir(parents=True)
    with sqlite3.connect(db) as c,tarfile.open(archive,"r:*") as tar:
        c.execute("CREATE TABLE sparse (ord INTEGER PRIMARY KEY,code TEXT UNIQUE NOT NULL,canon TEXT UNIQUE NOT NULL,comp TEXT UNIQUE NOT NULL,dense TEXT UNIQUE)")
        members=S.degree_members(tar);i=0
        for batch in degree_stream(tar,members[d],counts[d],d):
            rows=index_rows(batch,d)
            c.executemany("INSERT INTO sparse(ord,code,canon,comp) VALUES (?,?,?,?)",[(i+j,x["graph6"],x["canonical"],x["complement_canonical"]) for j,x in enumerate(rows)])
            i+=len(rows);c.commit()
            if i%32768==0:print("INDEX44_SPARSE",d,i,flush=True)
        require(i==n,"wrong sparse coverage");i=0
        for batch in degree_stream(tar,members[43-d],counts[43-d],43-d):
            for x in index_rows(batch,43-d):
                r=c.execute("UPDATE sparse SET dense=? WHERE canon=? AND comp=? AND dense IS NULL",(x["graph6"],x["complement_canonical"],x["canonical"]))
                require(r.rowcount==1,"dense source not in unique exact complement bijection")
            i+=len(batch);c.commit()
            if i%32768==0:print("INDEX44_DENSE",d,i,flush=True)
        require(i==n and c.execute("SELECT COUNT(*) FROM sparse WHERE dense IS NOT NULL").fetchone()[0]==n,"incomplete complement pairing")
        shards=[];cur=c.execute("SELECT ord,code,dense FROM sparse ORDER BY ord")
        for j,start in enumerate(range(0,n,SHARD)):
            rows=cur.fetchmany(SHARD);require([r[0] for r in rows]==list(range(start,min(start+SHARD,n))),"bad source ordinal coverage")
            spec=emit(out/shard_name(j),[[r[1],r[2]] for r in rows]);shards.append(dict(id=j,start=start,pairs=len(rows),**spec))
        require(not cur.fetchone(),"extra pairs")
    m=dict(schema=INDEX_SCHEMA,order=N,degree=d,complement_degree=43-d,source_archive_sha256=cert["archive_sha256"],source_degrees=[counts[d],counts[43-d]],pairs=n,shard_pairs=SHARD,shards=shards)
    write(out/"manifest.json",m);print("ORDER44_INDEX_COMPLETE",d,n,len(shards),flush=True)
def index_manifest(root,cert,d):
    m=read(root/"manifest.json");n=cert["degrees"][d]["count"]
    require(m["schema"]==INDEX_SCHEMA and m["order"]==N and m["degree"]==d and m["complement_degree"]==43-d and m["source_archive_sha256"]==cert["archive_sha256"] and m["source_degrees"]==[cert["degrees"][d],cert["degrees"][43-d]] and m["pairs"]==n and m["shard_pairs"]==SHARD,"wrong source index identity")
    require(len(m["shards"])==(n+SHARD-1)//SHARD,"wrong index length")
    for i,r in enumerate(m["shards"]):
        require(r["id"]==i and r["start"]==i*SHARD and r["pairs"]==min(SHARD,n-i*SHARD) and r["file"]==shard_name(i),"wrong index partition")
    return m
def load_pairs(root,m,i):
    spec=m["shards"][i];p=root/spec["file"];packed=p.read_bytes();raw=gzip.decompress(packed)
    require(digest(packed)==spec["packed_sha256"] and digest(raw)==spec["raw_sha256"],"index shard digest mismatch")
    pairs=[json.loads(l) for l in raw.splitlines()]
    require(len(pairs)==spec["pairs"] and all(type(p) is list and len(p)==2 and all(type(x) is str for x in p) for p in pairs),"bad pair shard")
    require(len({x for p in pairs for x in p})==2*len(pairs),"duplicate source in shard")
    return pairs
def exact_groups(pairs,d):
    groups=[]
    for off in range(0,len(pairs),512):
        part=pairs[off:off+512]
        a=index_rows([p[0] for p in part],d);b=index_rows([p[1] for p in part],43-d)
        for x,y in zip(a,b):
            require(x["canonical"]==y["complement_canonical"] and y["canonical"]==x["complement_canonical"],"index contains a wrong complement")
            groups.append([x,y])
    require(len({g[0]["canonical"] for g in groups})==len(groups),"duplicated canonical pair in shard")
    return groups
def load_rows(p):
    if not p.exists():return {}
    rows={}
    with gzip.open(p,"rt",encoding="ascii") as f:
        for l in f:
            r=json.loads(l);code=r["host_graph6"];require(code not in rows,"duplicate result host");rows[code]=r
    return rows
def validate(groups,rows):
    require(set(rows)<={x["graph6"] for g in groups for x in g},"result outside source shard")
    counts=Counter();done=set()
    for g in groups:
        state=O.group_state(g,rows)
        if state is not None:
            counts[state]+=2
            if state=="complete":done.add(g[0]["graph6"])
    require(sum(counts.values())==len(rows),"wrong stored row coverage")
    return done,dict(counts)
def row_summary(i,m,groups,rows):
    done,statuses=validate(groups,rows);n=m["shards"][i]["pairs"]
    return dict(id=i,source_pairs=n,complete_pairs=len(done),stored_graphs=len(rows),statuses=statuses,complete=len(done)==n)
def check_prior(i,m,groups,rows,old):
    info=row_summary(i,m,groups,rows)
    if str(i) in old["shards"]:require(info==old["shards"][str(i)],"prior shard summary mismatch")
    else:require(not rows,"unregistered prior shard")
    return info
ORDER44_ROOK_HOST="k~aK[]Nb{^p~b~b~h?@O@E?LC?aC@IA@L?_fOCHy?PNg?c~O?h~O?X~c_A_?g?W@G_C_G`?P?h@?`@X?__`[_GOGnG@C@Jx?C_D^c?I?L~C_A_E?COAOD?aC@CAOW__O_aFCAAACG{OCGCORw_COC_Vw_AOA_N{"
ORDER44_ROOK_COMPLEMENT="k~zfFB_wF?W?v|vzZze|wv^BZ{EnwE^wA_B~f~?D~j~v|v}nvv{nnz{Vn}}Dv~v_l~~[An~}oC~v~_B~j~n|~m~z}^vv~^b|~^|{Nn}~zo]~}~z_\\~~^|_L~~v~OA~v~~w?N~~r~_@_B~^~~y~w@^~~p~~~_B~o"

def exact_rectangular_rook_group(g):
    """Source-pinned exact recovery for the sole repeated degree-13 timeout."""
    require(len(g)==2 and [x["graph6"] for x in g]==[ORDER44_ROOK_HOST,ORDER44_ROOK_COMPLEMENT],
            "unexpected order-44 rectangular-rook source labels")
    require(g[0]["canonical"]==g[1]["complement_canonical"] and
            g[1]["canonical"]==g[0]["complement_canonical"],
            "rectangular-rook source pair is not an exact complement match")
    model=R.solve(C.read(g[0]["graph6"]))
    require(model is not None and model["dimensions"]==[4,11] and not model["complement"] and
            model["labelled_maxima"]==4201025 and
            Counter(len(w["selected_vertices"]) for w in model["witnesses"])==Counter({11:27,4:4}),
            "pinned host failed the exact K4 square K11 certificate")
    rows=pending_rows(g,"complete")
    from benchmarks.profile_complement_pairs import equal_orbits,marked_keys
    for x,r in zip(g,rows):
        r["method"]=model["method"]
        r["witnesses"]=sorted(C.transport(g[0],x,model["witnesses"]),
                              key=lambda w:(-len(w["selected_vertices"]),w["selected_vertices"]))
        direct=R.solve(C.read(x["graph6"]))
        require(direct is not None and direct["dimensions"]==[4,11] and
                direct["complement"]==(x["graph6"]==ORDER44_ROOK_COMPLEMENT) and
                direct["labelled_maxima"]==4201025,
                "independent rectangular-rook complement recognition failed")
        require(equal_orbits(x["graph6"],r["witnesses"],direct["witnesses"]) and
                len(marked_keys(x["graph6"],r["witnesses"]))==31,
                "rectangular-rook source-label transport changed a marked orbit")
        H=C.read(x["graph6"])
        require(all(C.induced(H,w["selected_vertices"])==w["subgraph_graph6"]
                    for w in r["witnesses"]),
                "rectangular-rook witness graph6 is not induced in the source label")
    return rows

ORDER44_CROWN_HOST="ksaCCA?_C?O?_?_?O?C??_?A??C??C??A??????????N~~r^~~e^~}]N~~NB~~No^~x}@~}^wB~{~oB~r~o@~x~w?^x~}?B~N~o?Nr~~??^f~}??]^~}??NN~~??BN~~o??X~~}???^~~w???~~~o??B~~~????"
ORDER44_CROWN_COMPLEMENT="k~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~~}???W??@G??FG??Fa??Dw_?@^A??R{G?@NwG?C^wG?C^{A?CN~?_@B~wA?O^~_G@@~~?GCB~~?GCB~~_AC@~~w?`?^~~?B?B~~{?K?N~~w?E?^~~w?E?^~~{"

def exact_double_crown_group(g):
    """Source-pinned exact recovery for the repeated degree-20 timeout."""
    require(len(g)==2 and [x["graph6"] for x in g]==[ORDER44_CROWN_HOST,ORDER44_CROWN_COMPLEMENT],
            "unexpected order-44 double-crown source labels")
    require(g[0]["canonical"]==g[1]["complement_canonical"] and
            g[1]["canonical"]==g[0]["complement_canonical"],
            "double-crown source pair is not an exact complement match")
    from benchmarks.profile_complement_pairs import equal_orbits,marked_keys
    expected=Counter({11:6,4:1,2:1})
    model=DC.solve(g[0]["graph6"])
    require(model is not None and model["crown_size"]==11 and not model["complement"] and
            model["labelled_maxima"]==4194458 and
            Counter(len(w["selected_vertices"]) for w in model["witnesses"])==expected,
            "pinned host failed the exact double-crown certificate")
    rows=pending_rows(g,"complete")
    for x,r in zip(g,rows):
        r["method"]=model["method"]
        r["witnesses"]=sorted(C.transport(g[0],x,model["witnesses"]),
                              key=lambda w:(-len(w["selected_vertices"]),w["selected_vertices"]))
        direct=DC.solve(x["graph6"])
        require(direct is not None and direct["crown_size"]==11 and
                direct["complement"]==(x["graph6"]==ORDER44_CROWN_COMPLEMENT) and
                direct["labelled_maxima"]==4194458 and
                Counter(len(w["selected_vertices"]) for w in direct["witnesses"])==expected,
                "independent double-crown complement recognition failed")
        require(equal_orbits(x["graph6"],r["witnesses"],direct["witnesses"]) and
                len(marked_keys(x["graph6"],r["witnesses"]))==8,
                "double-crown source-label transport changed a marked orbit")
        H=C.read(x["graph6"])
        require(all(C.induced(H,w["selected_vertices"])==w["subgraph_graph6"]
                    for w in r["witnesses"]),
                "double-crown witness graph6 is not induced in the source label")
    return rows


ORDER44_CLIQUE_CROWN_HOST="k{eCKA@_C?o?_@_?O?K??_?E??C??K??A??@~~~w??????@^~~b^~~bn~~Lb~~rX^~xz@~~fkJ~{~WB~{~WD~x~k?^}^z?J~N~W?N{~|_@^f~z??^f~z??nN~|_?Br~~W?@X~~z??@f~~k??G~~~W???~~~W??C"
ORDER44_CLIQUE_CROWN_COMPLEMENT="k~~~~~~~~~~}~z~v~v~z~}~~v~~^~}~~}~~~_??C???N~~~O??MO??MC??JX??AuC??e{O?AZoO?GvwO?GvwC?GZ~@?AE~oC?_v~_OAB^}?OGE~~?OGE~~?CGB^~w@A?v~}?C_E~~{?Q?Z~~o?W?v~~w?W?v~~w"

def exact_clique_double_crown_group(g):
    """Source-pinned exact recovery for the repeated degree-21 timeout."""
    require(len(g)==2 and [x["graph6"] for x in g]==[ORDER44_CLIQUE_CROWN_HOST,ORDER44_CLIQUE_CROWN_COMPLEMENT],
            "unexpected order-44 clique-double-crown source labels")
    require(g[0]["canonical"]==g[1]["complement_canonical"] and
            g[1]["canonical"]==g[0]["complement_canonical"],
            "clique-double-crown source pair is not an exact complement match")
    from benchmarks.profile_complement_pairs import equal_orbits,marked_keys
    expected=Counter({22:1,11:5,4:1})
    model=CDC.solve(g[0]["graph6"])
    require(model is not None and model["crown_size"]==11 and not model["complement"] and
            model["labelled_maxima"]==4190221 and
            Counter(len(w["selected_vertices"]) for w in model["witnesses"])==expected,
            "pinned host failed the exact clique-double-crown certificate")
    rows=pending_rows(g,"complete")
    for x,r in zip(g,rows):
        r["method"]=model["method"]
        r["witnesses"]=sorted(C.transport(g[0],x,model["witnesses"]),
                              key=lambda w:(-len(w["selected_vertices"]),w["selected_vertices"]))
        direct=CDC.solve(x["graph6"])
        require(direct is not None and direct["crown_size"]==11 and
                direct["complement"]==(x["graph6"]==ORDER44_CLIQUE_CROWN_COMPLEMENT) and
                direct["labelled_maxima"]==4190221 and
                Counter(len(w["selected_vertices"]) for w in direct["witnesses"])==expected,
                "independent clique-double-crown complement recognition failed")
        require(equal_orbits(x["graph6"],r["witnesses"],direct["witnesses"]) and
                len(marked_keys(x["graph6"],r["witnesses"]))==7,
                "clique-double-crown source-label transport changed a marked orbit")
        H=C.read(x["graph6"])
        require(all(C.induced(H,w["selected_vertices"])==w["subgraph_graph6"]
                    for w in r["witnesses"]),
                "clique-double-crown witness graph6 is not induced in the source label")
    return rows


ORDER44_MATCHED_COCKTAIL_HOST="ktm||}~n|~v~n}n|v||}~nn}|~|v~|n~}n~~f~~w???K??@S??BQ??Bg_?@yC??^OO?B|?_?Ny?_?^y?O?^|?C?N~O?_B~q?A?^|g?C@~nO?CB}~O?AB|~g??`|~y??C]~~O??Rn~|???l~~y???v~~x~~~o???"
ORDER44_MATCHED_COCKTAIL_COMPLEMENT="k~rMEF?oM?W@o?o?w?E?@o?B??M??E??F???o??K???D~~~M~~}Nn~}F|~~@~v~oN~n}?~~nw@~~vo@~~|o?~~~g?N~~u?H~~zoAF~}~?ON~v}@?N~^}A?F}~~A?@}~~p??N^~}O??v~~y???~~~w??A???^~~{"

def exact_matched_cocktail_group(g):
    """Source-pinned exact recovery for repeated degree-21 timeout."""
    require(len(g)==2 and [x["graph6"] for x in g]==[ORDER44_MATCHED_COCKTAIL_HOST,ORDER44_MATCHED_COCKTAIL_COMPLEMENT],
            "unexpected order-44 matched-cocktail source labels")
    require(g[0]["canonical"]==g[1]["complement_canonical"] and
            g[1]["canonical"]==g[0]["complement_canonical"],
            "matched-cocktail source pair is not an exact complement match")
    from benchmarks.profile_complement_pairs import equal_orbits,marked_keys
    expected=Counter({22:1,11:5,2:2})
    model=MC.solve(g[0]["graph6"])
    require(model is not None and model["block_count"]==11 and not model["complement"] and
            model["labelled_maxima"]==4190254 and
            Counter(len(w["selected_vertices"]) for w in model["witnesses"])==expected,
            "pinned host failed exact matched-cocktail certificate")
    rows=pending_rows(g,"complete")
    for x,r in zip(g,rows):
        r["method"]=model["method"]
        r["witnesses"]=sorted(C.transport(g[0],x,model["witnesses"]),
                              key=lambda w:(-len(w["selected_vertices"]),w["selected_vertices"]))
        direct=MC.solve(x["graph6"])
        require(direct is not None and direct["block_count"]==11 and
                direct["complement"]==(x["graph6"]==ORDER44_MATCHED_COCKTAIL_COMPLEMENT) and
                direct["labelled_maxima"]==4190254 and
                Counter(len(w["selected_vertices"]) for w in direct["witnesses"])==expected,
                "independent matched-cocktail complement recognition failed")
        require(equal_orbits(x["graph6"],r["witnesses"],direct["witnesses"]) and
                len(marked_keys(x["graph6"],r["witnesses"]))==8,
                "matched-cocktail source-label transport changed a marked orbit")
        H=C.read(x["graph6"])
        require(all(C.induced(H,w["selected_vertices"])==w["subgraph_graph6"]
                    for w in r["witnesses"]),
                "matched-cocktail witness graph6 is not induced in the source label")
    return rows


def solve_shard(groups,rows,deadline,timeout):
    done,_=validate(groups,rows)
    todo=[g for g in groups if g[0]["graph6"] not in done]
    todo.sort(key=lambda g:g[0]["graph6"] in rows) # unattempted first
    def solve(g,cap):
        args=SimpleNamespace(threshold=Fraction(0),timeout=cap,solver="eppa",skip_disconnected=False,family_shortcuts=True)
        result=(exact_rectangular_rook_group(g)
                if g[0]["graph6"]==ORDER44_ROOK_HOST else
                exact_double_crown_group(g) if g[0]["graph6"]==ORDER44_CROWN_HOST else
                exact_clique_double_crown_group(g) if g[0]["graph6"]==ORDER44_CLIQUE_CROWN_HOST else
                exact_matched_cocktail_group(g) if g[0]["graph6"]==ORDER44_MATCHED_COCKTAIL_HOST else
                C.safe_group(g,args))
        if len(result)!=2 or any("computed_from" not in r for r in result):
            why="; ".join(r.get("error","unexpected result") for r in result)
            result=pending_rows(g,"error")
            for r in result:r["error"]=why
        return result
    with ThreadPoolExecutor(max_workers=2) as pool:
        active={};it=iter(todo)
        def fill():
            while len(active)<2:
                remaining=deadline-time.monotonic()
                if remaining<0.25:return
                g=next(it,None)
                if g is None:return
                active[pool.submit(solve,g,min(timeout,remaining))]=g
        fill()
        while active:
            fins,_=wait(active,return_when=FIRST_COMPLETED)
            for f in fins:
                g=active.pop(f);result=f.result()
                require({r["host_graph6"] for r in result}=={x["graph6"] for x in g},"solver returned wrong host")
                O.group_state(g,{r["host_graph6"]:r for r in result})
                for r in result:rows[r["host_graph6"]]=r
            fill()
# Order-specific pin comes from successful independent source preflight 48952422848.
CERT_SHA="7295cb7be14f48c7c56ebd604babc3b5bc28e4296714e5825b92d3a4fe876b34"
ARCHIVE_SHA="68df5068656130c9fec27837a43f8acb9c25bb6c34e468bfb639ba11b442b18a"
MAX_SECONDS=2400
MAX_PAIRS=262144

def certificate(c):
    require(digest((json.dumps(c,indent=2)+"\n").encode())==CERT_SHA,"unverified certificate")
    require(c["schema"]=="eppa-order44-source-v1" and c["order"]==N and c["source_graphs"]==S.TOTAL and c["source_pairs"]==S.TOTAL//2 and c["archive_md5"]==S.MD5 and c["archive_sha256"]==ARCHIVE_SHA,"wrong pinned source")
    ds=c["degrees"];ns=[x["count"] for x in ds]
    require([x["degree"] for x in ds]==list(range(N)) and all(type(x)is int and x>0 for x in ns) and sum(ns)==S.TOTAL and ns==ns[::-1],"invalid valency certificate")
    return c

def empty_stratum(d,n):
    return dict(degree=d,complement_degree=N-1-d,source_pairs=n,complete_pairs=0,complete=False,statuses={})

def initialize(cert,root):
    c=certificate(read(cert));require(not root.exists(),"initial checkpoint already exists")
    counts=[x["count"] for x in c["degrees"][:N//2]]
    write(root/"summary.json",dict(schema=SCHEMA,order=N,archive_md5=S.MD5,source_archive_sha256=ARCHIVE_SHA,
        source_graphs=S.TOTAL,source_pairs=S.TOTAL//2,source_degree_counts=counts,source_certificate=c,
        complete_graphs=0,complete_pairs=0,complete=False,strata=[empty_stratum(d,n) for d,n in enumerate(counts)],
        pass_number_note="pass is the completed census request number",**{"pass":0},shard_pairs=SHARD,large_shard_pairs=SHARD))

def setup(a):
    q=read(a.request);s=read(a.root/"summary.json");c=certificate(s["source_certificate"])
    require(q["order"]==N and q["mode"]=="indexed-multidegree" and q["runners"]==2 and q["pass"]==s["pass"]+1 and q["minimum_checkpoint_graphs"]==s["complete_graphs"] and q["checkpoint"]==a.base,"stale request")
    require(s["schema"]==SCHEMA and s["order"]==N and s["source_graphs"]==S.TOTAL and s["source_archive_sha256"]==ARCHIVE_SHA and not s["complete"],"wrong checkpoint")
    require(type(q["seconds"]) is int and 1<=q["seconds"]<=MAX_SECONDS and type(q["host_timeout"]) is int and 1<=q["host_timeout"]<=90,"invalid budget")
    counts=[x["count"] for x in c["degrees"][:N//2]]
    require(s["source_degree_counts"]==counts and s["source_pairs"]==sum(counts),"checkpoint source counts")
    strata=s["strata"]
    require(len(strata)==N//2 and all(r["degree"]==d and r["complement_degree"]==N-1-d and r["source_pairs"]==counts[d] and 0<=r["complete_pairs"]<=counts[d] and r["complete"]==(r["complete_pairs"]==counts[d]) and r["statuses"].get("complete",0)==2*r["complete_pairs"] for d,r in enumerate(strata)),"invalid checkpoint strata")
    require(2*sum(r["complete_pairs"] for r in strata)==s["complete_graphs"]==2*s["complete_pairs"],"invalid checkpoint total")
    parts=q["parts"];require(type(parts)is list and len(parts)==2 and all(type(x)is list for x in parts),"invalid parts")
    flat=[tuple(x) for part in parts for x in part]
    require(flat and all(len(x)==2 and all(type(i)is int for i in x) and 0<=x[0]<N//2 and x[1]>=0 for x in flat) and len(flat)==len(set(flat)),"bad disjoint assignments")
    ctx={}
    for d in sorted({d for d,i in flat}):
        folder=a.root/f"degree{d:02d}";idx=a.index/f"degree{d:02d}"
        m=index_manifest(idx,c,d);hash_=digest((idx/"manifest.json").read_bytes())
        p=folder/"summary.json";old=read(p) if p.exists() else dict(schema=INDEX_SCHEMA,degree=d,index_manifest_sha256=hash_,shards={})
        require(old["schema"]==INDEX_SCHEMA and old["degree"]==d and old["index_manifest_sha256"]==hash_,"changed immutable index")
        require(sum(x["complete_pairs"] for x in old["shards"].values())==strata[d]["complete_pairs"],"prior degree count mismatch")
        require(not strata[d]["complete"],"completed degree requested")
        ctx[d]=(m,folder,idx,old)
    for part in parts:
        cost=0
        for d,i in part:
            m,_,_,old=ctx[d]
            require(i<len(m["shards"]) and not old["shards"].get(str(i),{}).get("complete"),"completed or invalid shard")
            cost+=m["shards"][i]["pairs"]
        require(cost<=MAX_PAIRS,"runner exceeds pair budget")
    return q,s,ctx

def worker(a):
    q,s,ctx=setup(a);a.results.mkdir(parents=True,exist_ok=True)
    start=time.monotonic();deadline=start+q["seconds"];updated=[]
    for d,i in q["parts"][a.part]:
        if deadline-time.monotonic()<1:break
        m,folder,idx,old=ctx[d]
        groups=exact_groups(load_pairs(idx,m,i),d)
        rows=load_rows(folder/shard_name(i));check_prior(i,m,groups,rows,old)
        solve_shard(groups,rows,deadline,q["host_timeout"])
        info=row_summary(i,m,groups,rows)
        emit(a.results/f"degree{d:02d}"/shard_name(i),[rows[x["graph6"]] for g in groups for x in g if x["graph6"] in rows])
        updated.append(dict(degree=d,**info));print("ORDER44_SHARD",d,info,flush=True)
    report=dict(schema=SCHEMA,base=a.base,index_commit=a.index_commit,part=a.part,request=q,
        index_manifests={str(d):v[3]["index_manifest_sha256"] for d,v in ctx.items()},updated=updated,
        solver_sha256=P.digest_file(C.HERE/"eppa"),elapsed_seconds=round(time.monotonic()-start,3))
    write(a.results/"report.json",report)

def verify_merge_shard(task):
    """Read-only verification of one disjoint shard; no worker can publish."""
    d,i,p,info,idx,folder,manifest,old=task
    groups=exact_groups(load_pairs(idx,manifest,i),d)
    before=load_rows(folder/shard_name(i));prior=check_prior(i,manifest,groups,before,old)
    after=load_rows(p)
    require(info==row_summary(i,manifest,groups,after),"false worker summary")
    require(set(before)<=set(after) and all(after[k]==v for k,v in before.items() if v["status"]=="complete"),"lost or changed completed row")
    require(info["complete_pairs"]>=prior["complete_pairs"],"regressed completion")
    return d,i,p,info

def merge(a):
    q,s,ctx=setup(a);tasks=[];reports=[]
    hashes={str(d):v[3]["index_manifest_sha256"] for d,v in ctx.items()}
    for partno,ids in enumerate(q["parts"]):
        part=a.results/f"order44-indexed-part-{partno}";r=read(part/"report.json");reports.append(r)
        require(r["schema"]==SCHEMA and r["base"]==a.base and r["index_commit"]==a.index_commit and r["part"]==partno and r["request"]==q and r["index_manifests"]==hashes,"wrong worker identity")
        updates=r["updated"];got=[[x["degree"],x["id"]] for x in updates]
        require(got==ids[:len(got)] and {p.relative_to(part).as_posix() for p in part.rglob("*.jsonl.gz")}=={f"degree{d:02d}/"+shard_name(i) for d,i in got},"unexpected worker shards")
        for entry in updates:
            d=entry["degree"];i=entry["id"];info={k:v for k,v in entry.items() if k!="degree"}
            m,folder,idx,old=ctx[d]
            p=part/f"degree{d:02d}"/shard_name(i)
            tasks.append((d,i,p,info,idx,folder,m,old))
    # -march=native intentionally makes binary hashes runner-CPU-specific.
    # Each worker still attests its exact binary; the workflow pins the same
    # frozen source commit and this merge independently validates every row.
    for r in reports:
        h=r["solver_sha256"]
        require(type(h)is str and len(h)==64 and all(c in "0123456789abcdef" for c in h),"invalid worker solver attestation")
    # Two local CPU processes in the single merge job. All task results
    # must be verified before any checkpoint bytes are written. The order
    # of replacements is identical to the sequential verifier.
    nworkers=getattr(a,"merge_workers",2)
    require(type(nworkers) is int and nworkers in (1,2),"invalid merge worker count")
    if nworkers==1:
        replacements=[verify_merge_shard(t) for t in tasks]
    else:
        with ProcessPoolExecutor(max_workers=nworkers) as pool:
            replacements=list(pool.map(verify_merge_shard,tasks,chunksize=1))
    for d,i,p,info in replacements:
        m,folder,idx,old=ctx[d];folder.mkdir(parents=True,exist_ok=True)
        (folder/shard_name(i)).write_bytes(p.read_bytes());old["shards"][str(i)]=info
    for d in sorted({d for d,i,p,info in replacements}):
        m,folder,idx,old=ctx[d];old["index_commit"]=a.index_commit;write(folder/"summary.json",old)
        counts=Counter();n=0;completed=[]
        for key,r in old["shards"].items():
            counts.update(r["statuses"]);n+=r["complete_pairs"]
            if r["complete"]:completed.append(int(key))
        s["strata"][d]=dict(degree=d,complement_degree=N-1-d,source_pairs=m["pairs"],complete_pairs=n,complete=n==m["pairs"],
            statuses=dict(counts),indexed=True,index_manifest_sha256=old["index_manifest_sha256"],index_commit=a.index_commit,source_shards=len(m["shards"]),complete_shards=sorted(completed))
    total=sum(r["complete_pairs"] for r in s["strata"])
    require(total*2>=s["complete_graphs"] and total<=s["source_pairs"],"invalid new total")
    s.update(complete_graphs=2*total,complete_pairs=total,complete=2*total==S.TOTAL,base_commit=a.base,parallel_workers=reports)
    s["pass"]=q["pass"];write(a.root/"summary.json",s);print("ORDER44_INDEXED_MERGED",2*total,flush=True)

def main():
    p=argparse.ArgumentParser();sub=p.add_subparsers(dest="mode",required=True)
    i=sub.add_parser("initialize");i.add_argument("--certificate",type=Path,required=True);i.add_argument("--root",type=Path,required=True)
    i=sub.add_parser("index");i.add_argument("--archive",type=Path,required=True);i.add_argument("--certificate",type=Path,required=True);i.add_argument("--degrees",type=int,nargs="+",required=True);i.add_argument("--out",type=Path,required=True);i.add_argument("--db",type=Path,required=True)
    for mode in ("worker","merge"):
        a=sub.add_parser(mode)
        for key in ("request","root","index","results"):a.add_argument("--"+key,type=Path,required=True)
        a.add_argument("--base",required=True);a.add_argument("--index-commit",required=True);a.add_argument("--part",type=int,choices=[0,1]);a.add_argument("--merge-workers",type=int,choices=[1,2],default=2)
    a=p.parse_args()
    if a.mode=="initialize":initialize(a.certificate,a.root)
    elif a.mode=="index":
        cert=certificate(S.load_certificate(a.certificate,a.archive))
        require(len(a.degrees)==len(set(a.degrees)) and all(0<=d<N//2 for d in a.degrees),"bad requested degrees")
        for d in a.degrees:
            require(not a.db.exists(),"stale index database")
            make_index(a.archive,cert,d,a.out/f"degree{d:02d}",a.db)
            a.db.unlink()
    else:
        require(a.mode=="merge" or a.part is not None,"missing worker part")
        (worker if a.mode=="worker" else merge)(a)
if __name__=="__main__":main()

