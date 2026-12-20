"""Generate exact resumable eppa-sha256-state-v1 for this initial prefix.
OpenSSL's SHA256_CTX exposes the eight words, bit count and partial block;
cross-check the finalized digest against independent hashlib calculation."""
import ctypes as C, ctypes.util, hashlib, gzip, json, pathlib, sys
root=pathlib.Path(__file__).resolve().parent
class SHA256(C.Structure):
    _fields_=[('h',C.c_uint32*8),('Nl',C.c_uint32),('Nh',C.c_uint32),('data',C.c_uint32*16),('num',C.c_uint),('md_len',C.c_uint)]
lib=C.CDLL(ctypes.util.find_library('crypto'))
for name,args in [('SHA256_Init',[C.POINTER(SHA256)]),('SHA256_Update',[C.POINTER(SHA256),C.c_void_p,C.c_size_t]),('SHA256_Final',[C.c_void_p,C.POINTER(SHA256)])]:
    f=getattr(lib,name);f.argtypes=args;f.restype=C.c_int
ctx=SHA256();assert lib.SHA256_Init(C.byref(ctx))==1
ref=hashlib.sha256();count=0;tail=b''
audit=json.loads((root/'legacy-report.json').read_text())
for s in audit['shards']:
    b=(root/'legacy-original'/s['path']).read_bytes()
    assert hashlib.sha256(b).hexdigest()==s['packed_sha256']
    raw=gzip.decompress(b);assert hashlib.sha256(raw).hexdigest()==s['raw_sha256']
    assert lib.SHA256_Update(C.byref(ctx),raw,len(raw))==1;ref.update(raw);count+=len(raw);tail=(tail+raw)[-64:]
assert count==audit['raw_bytes'];assert (ctx.Nh<<32|ctx.Nl)==count*8;assert ctx.num==count%64;assert ctx.md_len==32
partial=bytes(ctx.data)[:ctx.num];assert partial==(tail[-ctx.num:] if ctx.num else b'')
state='eppa-sha256-state-v1\n%08x %08x %d\n'%(ctx.Nh,ctx.Nl,ctx.num)+''.join('%08x '%v for v in ctx.h)+'\n'+''.join('%02x '%v for v in partial)+'\n'
digest=(C.c_ubyte*32)();assert lib.SHA256_Final(digest,C.byref(ctx))==1
assert bytes(digest).hex()==ref.hexdigest()==audit['prefix_sha256']
sys.stdout.write(state)
