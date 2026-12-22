// Alternate lossless archive using the original packed source index itself
// instead of repeating an orbital archive. Uses the tested exact pair
// reconstruction from order4042-recovery-codec.mjs. Original result gzip
// fallback only if a shard fails byte-exact reconstruction.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {spawnSync} from 'node:child_process';
import {gzipSync,gunzipSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {reconstructPair,bytes} from './scripts/order4042-recovery-codec.mjs';
import {encodeSelection} from './webapp/compact-catalogue.mjs';
const root=path.dirname(fileURLToPath(import.meta.url));
const sha=b=>createHash('sha256').update(b).digest('hex');
const oid=b=>createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex');
const read=(p)=>fs.readFileSync(p);
const save=(p,b)=>{fs.mkdirSync(path.dirname(p),{recursive:true});fs.writeFileSync(p,b)};
const rows=b=>{assert.equal(b.at(-1),10);return b.toString('ascii').trimEnd().split('\n').map(JSON.parse)};
const inventory=(p)=>new Map(read(path.join(root,p)).toString().trimEnd().split('\n').map(l=>{let [x,y,z]=l.split('\t');return [x,[y,Number(z)]]}));
const src=inventory('source-inventory.tsv'),idx=inventory('index-inventory.tsv'),request=JSON.parse(read(path.join(root,'request.json')));
const n=request.order;assert([40,42].includes(n));
for(const [f,d] of [['source-inventory.tsv',request.source_inventory_sha256],['index-inventory.tsv',request.index_inventory_sha256]])assert.equal(sha(read(path.join(root,f))),d);
assert.deepEqual(request.selected_shards,[...src.keys()].filter(p=>p.endsWith('.jsonl.gz')).slice(request.first_shard,request.first_shard+request.selected_shards.length));
assert(request.selected_shards.every(p=>idx.has(p)));
const native=(labels)=>{
 let p=spawnSync(path.join(root,'graph-index'),[],{input:labels.join('\n')+'\n',encoding:'utf8',timeout:120000,maxBuffer:64*1024*1024,env:{...process.env,LD_LIBRARY_PATH:path.join(root,'native-lib')}});
 assert.equal(p.status,0,p.stderr);let a=p.stdout.trimEnd().split('\n').map(JSON.parse);assert.deepEqual(a.map(x=>x.graph6),labels);return a;
};
const pack=raw=>{
 let p=spawnSync('python3',['-c','import sys,gzip; f=gzip.GzipFile(filename="",fileobj=sys.stdout.buffer,mode="wb",mtime=0,compresslevel=5);f.write(sys.stdin.buffer.read());f.close()'],{input:raw,timeout:60000,maxBuffer:64*1024*1024});
 assert.equal(p.status,0,p.stderr?.toString());return p.stdout;
};
function checked(type,p,dir){
 const b=read(path.join(dir,type,p)),[h,z]=(type==='results'?src:idx).get(p);assert.equal(b.length,z);assert.equal(oid(b),h,p);return b;
}
function makeRaw(labels,side){
 assert.equal(labels.length,side.length);
 let result=[];
 for(let i=0;i<labels.length;i+=128){
  const ll=labels.slice(i,i+128);const info=native(ll.flat());
  for(let j=0;j<ll.length;j++){
   const [h,d]=ll[j],[method,ws]=side[i+j];const records=reconstructPair(h,d,info.slice(2*j,2*j+2),method,ws,n);result.push(bytes(records));
  }
 }
 return Buffer.concat(result);
}
const [mode,dir]=process.argv.slice(2);assert(dir);
const metaList=[['results','summary.json'],...([...new Set(request.selected_shards.map(p=>p.split('/')[0]))].flatMap(d=>[['results',d+'/summary.json'],['index',d+'/manifest.json']]))];
const archive=path.join(root,'index-seeded');const manifestfile=path.join(archive,'manifest.json');
if(mode==='build'){
 const specs=[],metadata=[];
 for(const [type,p] of metaList){const b=checked(type,p,dir);save(path.join(archive,type,p),b);metadata.push({type,path:p,sha256:sha(b),git_oid:oid(b),bytes:b.length});}
 const sum=JSON.parse(read(path.join(archive,'results/summary.json')));assert(sum.complete&&sum.order===n&&sum.source_pairs===request.source_pairs&&sum.source_graphs===request.source_graphs);assert.equal(sum.source_archive_sha256,request.source_archive_sha256);
 for(const p of request.selected_shards){
  const o=checked('results',p,dir),ix=checked('index',p,dir),raw=gunzipSync(o),ir=gunzipSync(ix),rs=rows(raw),ll=rows(ir);assert.equal(rs.length,ll.length*2);
  const md=JSON.parse(read(path.join(archive,'index',path.dirname(p),'manifest.json'))).shards.find(x=>x.file===path.basename(p));assert(md);assert.equal(md.pairs,ll.length);assert.equal(md.raw_sha256,sha(ir));assert.equal(md.packed_sha256,sha(ix));
  const side=ll.map(([h,d],i)=>{
    const a=rs[2*i],b=rs[2*i+1];assert.equal(a.host_graph6,h);assert.equal(b.host_graph6,d);
    assert.equal(a.complement_graph6,d);assert.equal(b.complement_graph6,h);assert.equal(a.computed_from,h);assert.equal(b.computed_from,h);
    const ws=a.witnesses.map(w=>encodeSelection(w.selected_vertices,n));assert(ws.every(s=>s!==null));return [a.method,ws];
  });
  const reb=makeRaw(ll,side);
  // A mismatch fails closed, not a purported successful reconstruction.
  assert(reb.equals(raw),'raw mismatch '+p);
  const recompressed=pack(reb),fallback=!recompressed.equals(o);
  if(fallback) {
   // Preserve the exact pinned original only when gzip representation differs.
   // The entire uncompressed byte stream was already independently rebuilt.
   save(path.join(archive,'packed-fallback',p),o);
   console.error('exact original packed fallback',p,sha(o),sha(recompressed));
  }
  const z=gzipSync(bytes(side),{level:9});save(path.join(archive,'side',p),z);save(path.join(archive,'index',p),ix);
  specs.push({path:p,pairs:ll.length,raw_bytes:raw.length,raw_sha256:sha(raw),packed_bytes:o.length,packed_sha256:sha(o),git_oid:oid(o),index_bytes:ir.length,index_sha256:sha(ir),index_packed_bytes:ix.length,index_packed_sha256:sha(ix),index_git_oid:oid(ix),sidecar_packed_sha256:sha(z),sidecar_raw_sha256:sha(bytes(side)),sidecar_bytes:z.length,...(fallback?{packed_fallback:{reason:"gzip-representation-mismatch",recompressed_sha256:sha(recompressed)}}:{})});
  console.error('encoded',p,ll.length);
 }
 save(manifestfile,JSON.stringify({schema:'eppa-index-seeded-public-recovery-v1',order:n,source:request.source,index:request.index,graph_index_sha256:sha(read(path.join(root,'graph-index'))),specs,metadata},null,2)+'\n');
}else if(mode==='restore'){
 const m=JSON.parse(read(manifestfile));assert.equal(m.schema,'eppa-index-seeded-public-recovery-v1');assert.equal(m.source,request.source);assert.equal(m.index,request.index);assert.equal(m.graph_index_sha256,sha(read(path.join(root,'graph-index'))));assert.deepEqual(m.specs.map(x=>x.path),request.selected_shards);
 for(const v of m.metadata){const b=checked(v.type,v.path,archive);assert.equal(sha(b),v.sha256);assert.equal(oid(b),v.git_oid);save(path.join(dir,v.type,v.path),b);}
 let prefix=createHash('sha256'),seen=new Set(),pairs=0,zbytes=0;
 for(const s of m.specs){
  const ix=checked('index',s.path,archive);assert.equal(sha(ix),s.index_packed_sha256);const ir=gunzipSync(ix);assert.equal(sha(ir),s.index_sha256);assert.equal(ir.length,s.index_bytes);
  const ll=rows(ir);assert.equal(ll.length,s.pairs);for(const l of ll.flat()){assert(!seen.has(l));seen.add(l);}
  const z=read(path.join(archive,'side',s.path));assert.equal(sha(z),s.sidecar_packed_sha256);const sr=gunzipSync(z);assert.equal(sha(sr),s.sidecar_raw_sha256);
  const raw=makeRaw(ll,rows(sr));assert.equal(sha(raw),s.raw_sha256);assert.equal(raw.length,s.raw_bytes);
  let packed;
  if(s.packed_fallback) {
   assert.equal(s.packed_fallback.reason,'gzip-representation-mismatch');
   assert.notEqual(s.packed_fallback.recompressed_sha256,s.packed_sha256);
   packed=read(path.join(archive,'packed-fallback',s.path));
   assert(gunzipSync(packed).equals(raw),'fallback raw mismatch '+s.path);
  } else {
   assert(!fs.existsSync(path.join(archive,'packed-fallback',s.path)));
   packed=pack(raw);
  }
  assert.equal(sha(packed),s.packed_sha256);assert.equal(oid(packed),s.git_oid);assert.equal(packed.length,s.packed_bytes);assert.deepEqual(src.get(s.path),[oid(packed),packed.length]);
  save(path.join(dir,'results',s.path),packed);save(path.join(dir,'index',s.path),ix);prefix.update(raw);zbytes+=raw.length;pairs+=ll.length;console.error('restored',s.path,s.pairs);
 }
 console.log(JSON.stringify({schema:'eppa-index-seeded-restoration-v1',order:n,source:m.source,index:m.index,shards:m.specs.length,pairs,graphs:seen.size,raw_bytes:zbytes,local_sha256:prefix.digest('hex'),exact_packed:true,exact_raw:true,exact_metadata:true,complements_checked:true,packed_fallbacks:m.specs.filter(s=>s.packed_fallback).length,original_git_objects:m.specs.length*2+m.metadata.length},null,2));
}else throw Error('Expected build or restore');
