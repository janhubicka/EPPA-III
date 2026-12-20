"""Verify continuation from a previous pinned exact SHA256 state (OpenSSL SHA256_CTX)."""
import argparse,ctypes as C,ctypes.util,hashlib,gzip,json,pathlib
ap=argparse.ArgumentParser();ap.add_argument('restored',type=pathlib.Path);ap.add_argument('output',type=pathlib.Path);a=ap.parse_args()
p=pathlib.Path(__file__).resolve().parent
sha=lambda v:hashlib.sha256(v).hexdigest()
prior_bytes=(p/'previous-prefix.json').read_bytes();prior=json.loads(prior_bytes)
state_bytes=(p/'previous-state.txt').read_bytes();assert sha(state_bytes)==prior['state_sha256']
assert sha((p/'previous-receipt.json').read_bytes())==prior['receipt_sha256']
q=json.loads((p/'request.json').read_text());m=json.loads((p/'index-seeded/manifest.json').read_text())
assert q['first_shard']==prior['stop_shard'];assert q['batch']==prior['batch']+1
for k in ('order','source','index'):assert q[k]==prior[k]==m[k]
class SHA256(C.Structure):
    _fields_=[('h',C.c_uint32*8),('Nl',C.c_uint32),('Nh',C.c_uint32),('data',C.c_uint32*16),('num',C.c_uint),('md_len',C.c_uint)]
lib=C.CDLL(ctypes.util.find_library('crypto'))
for name,args in [('SHA256_Init',[C.POINTER(SHA256)]),('SHA256_Update',[C.POINTER(SHA256),C.c_void_p,C.c_size_t]),('SHA256_Final',[C.c_void_p,C.POINTER(SHA256)])]:
    f=getattr(lib,name);f.argtypes=args;f.restype=C.c_int
ctx=SHA256();assert lib.SHA256_Init(C.byref(ctx))==1
lines=state_bytes.decode().splitlines();assert len(lines)==4 and lines[0]=='eppa-sha256-state-v1'
hi,lo,num=lines[1].split();ctx.Nh=int(hi,16);ctx.Nl=int(lo,16);ctx.num=int(num)
h=list(int(x,16) for x in lines[2].split());assert len(h)==8
for i,x in enumerate(h):ctx.h[i]=x
partial=bytes(int(x,16) for x in lines[3].split());assert len(partial)==ctx.num
C.memmove(C.addressof(ctx)+SHA256.data.offset,partial,len(partial))
assert (ctx.Nh<<32|ctx.Nl)==prior['prefix_bytes']*8 and ctx.num==prior['prefix_bytes']%64
def finish(c):
    clone=SHA256.from_buffer_copy(bytes(c));d=(C.c_ubyte*32)();assert lib.SHA256_Final(d,C.byref(clone))==1;return bytes(d).hex()
assert finish(ctx)==prior['prefix_sha256']
local=hashlib.sha256();count=0;pairs=0
for s in m['specs']:
    raw=gzip.decompress((a.restored/'results'/s['path']).read_bytes());assert sha(raw)==s['raw_sha256'];assert len(raw)==s['raw_bytes']
    assert lib.SHA256_Update(C.byref(ctx),raw,len(raw))==1;local.update(raw);count+=len(raw);pairs+=s['pairs']
assert (ctx.Nh<<32|ctx.Nl)==(prior['prefix_bytes']+count)*8 and ctx.num==(prior['prefix_bytes']+count)%64
state='eppa-sha256-state-v1\n%08x %08x %d\n'%(ctx.Nh,ctx.Nl,ctx.num)+''.join('%08x '%v for v in ctx.h)+'\n'+''.join('%02x '%v for v in bytes(ctx.data)[:ctx.num])+'\n'
a.output.write_text(state)
print(json.dumps(dict(schema='eppa-order4042-restored-prefix-v1',order=q['order'],batch=q['batch'],source=q['source'],index=q['index'],source_inventory_sha256=q['source_inventory_sha256'],index_inventory_sha256=q['index_inventory_sha256'],first_shard=q['first_shard'],stop_shard=q['first_shard']+len(m['specs']),shards=q['first_shard']+len(m['specs']),pairs=prior['pairs']+pairs,prefix_bytes=prior['prefix_bytes']+count,prefix_sha256=finish(ctx),local_pairs=pairs,local_bytes=count,local_sha256=local.hexdigest(),previous_prefix_receipt_sha256=sha(prior_bytes),state_sha256=sha(state.encode()),complete=False,published=False,retirement_authorized=False),indent=2,sort_keys=True))
