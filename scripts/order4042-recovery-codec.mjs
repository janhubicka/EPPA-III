// Exact restoration pilot. The semantic recipe archive supplies adjacency;
// this sidecar supplies original labels, ordered maximal selections and method.
// Canonical labels and generator lists are reconstructed using the frozen
// deterministic graph-index, NOT by recomputing EPPA. Any byte mismatch fails.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import fs from 'node:fs/promises';
import path from 'node:path';
import {gzipSync,gunzipSync} from 'node:zlib';
import {decodeActions,decodeBlock,Reader,graphFromMask,graphMask,inverse,identity,permutation,permutationKey} from '../webapp/orbital-recipes.mjs';
import {relabel} from '../webapp/compact-pairs.mjs';
import {encodeSelection,decodeSelection,inducedCode} from '../webapp/compact-catalogue.mjs';
import {makeNormalizer,locateMask} from './orbital-normalizer.mjs';
const sha=b=>createHash('sha256').update(b).digest('hex');
const bytes=x=>Buffer.from(x.map(r=>JSON.stringify(r)+'\n').join(''),'ascii');
const read=async p=>JSON.parse(await fs.readFile(p,'utf8'));
const perm=p=>p.every((v,i)=>v===i)?null:permutationKey(p);
function decodePerm(s,n){const p=s===null?identity(n):Array.from(s,c=>c.charCodeAt(0)-63);assert(permutation(p,n));return p;}
function connected(h,n){const todo=[0],seen=new Set(todo);for(const i of todo)for(let j=0;j<n;j++)if(j!==i&&!seen.has(j)){
  const a=Math.min(i,j),b=Math.max(i,j),k=b*(b-1)/2+a;if((h.charCodeAt(1+Math.floor(k/6))-63)>>(5-k%6)&1){todo.push(j);seen.add(j);}}
  return todo.length===n;}
function native(hs,binary){
  const result=[];for(let i=0;i<hs.length;i+=256){const batch=hs.slice(i,i+256),p=spawnSync(binary,[],{input:batch.join('\n')+'\n',encoding:'utf8',timeout:120000,maxBuffer:64*1024*1024});assert.equal(p.status,0,JSON.stringify({signal:p.signal,error:p.error?.message,stderr:p.stderr?.slice(0,1000)}));const rows=p.stdout.trim().split('\n').map(JSON.parse);assert.deepEqual(rows.map(x=>x.graph6),batch);result.push(...rows);}
  return result;
}
function reconstructPair(h,d,info,method,ws,n){
  const [a,b]=info;assert.equal(a.graph6,h);assert.equal(b.graph6,d);assert.equal(a.canonical,b.complement_canonical);assert.equal(a.complement_canonical,b.canonical);assert(a.edges<b.edges);assert.equal(a.edges+b.edges,n*(n-1)/2);
  const P=Array(n);a.lab.forEach((v,i)=>P[v]=b.complement_lab[i]);assert(permutation(P,n));assert.equal(relabel(d,P,true),h);
  function cmp(a,b){if(a.length!==b.length)return b.length-a.length;for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;}
  const sparse=ws.map(s=>decodeSelection(s,n));assert(sparse.length&&new Set(ws).size===ws.length);assert.deepEqual(sparse,[...sparse].sort(cmp));
  const dense=sparse.map(S=>S.map(v=>P[v]).sort((a,b)=>a-b)).sort(cmp);
  return [a,b].map((x,i)=>({schema:'eppa-catalogue-v1',host_graph6:x.graph6,canonical_graph6:x.canonical,order:n,edges:x.edges,generators:x.generators,connected:connected(x.graph6,n),complement_graph6:i?h:d,minimum_vertices:1,computed_from:h,complement_transport:!!i,status:'complete',method,witnesses:(i?dense:sparse).map(S=>({selected_vertices:S,subgraph_graph6:inducedCode(x.graph6,S)}))}));
}
async function orbital(root){
  const m=await read(path.join(root,'manifest.json'));
  async function payload(c){const z=await fs.readFile(path.join(root,c.file));assert.equal(z.length,c.packedBytes);const raw=gunzipSync(z);assert.equal(raw.length,c.bytes);assert.equal(sha(raw),c.sha256);return raw;}
  const actions=decodeActions(await payload(m.dictionary)),r=new Reader(await payload(m.sourceOrdinals));const ordinal=Array(m.groups);let total=0;
  for(const c of m.chunks){assert.equal(c.first,total);const a=actions[c.action],rows=decodeBlock(a,await payload(c));assert.equal(rows.length,c.groups);for(const row of rows){const v=r.var(),i=Math.floor(v/2);assert(i>=0&&i<m.groups&&!ordinal[i]);assert.equal(v%2,0,'Expected source sparse-first records');ordinal[i]={a,m:row.m};total++;}}
  r.end();assert.equal(total,m.groups);assert(ordinal.every(Boolean));return {manifest:m,ordinal};
}
async function build(orbRoot,source,indexRoot,out,graphIndex,actionIndex,request){
  const o=await orbital(orbRoot),n=o.manifest.order,q=await read(request);assert.equal(o.manifest.source_commit,q.source);assert([40,42].includes(n));assert.equal(n,q.order);
  const N=makeNormalizer(actionIndex);let ordinal=0,rawBytes=0,oldPacked=0,recoveryPacked=0,indexPacked=0;const specs=[];await fs.mkdir(out,{recursive:false});
  for(const rel of [...q.selected_shards].sort()){
    const sr=path.join(source,rel),ir=path.join(indexRoot,rel),raw=gunzipSync(await fs.readFile(sr)),ix=gunzipSync(await fs.readFile(ir));
    const rows=raw.toString('ascii').trimEnd().split('\n').map(JSON.parse),labels=ix.toString('ascii').trimEnd().split('\n').map(JSON.parse);assert.equal(rows.length,2*labels.length);assert.equal(labels.length>0,true);
    const im=await read(path.join(indexRoot,path.dirname(rel),'manifest.json')),s=im.shards.find(x=>x.file===path.basename(rel));assert(s);assert.equal(im.source_archive_sha256,q.source_archive_sha256);assert.equal(s.pairs,labels.length);assert.equal(s.raw_sha256,sha(ix));assert.equal(s.packed_sha256,sha(await fs.readFile(ir)));
    const payload=[];
    for(let i=0;i<labels.length;i++,ordinal++){
      const [a,b]=rows.slice(2*i,2*i+2),{a:action,m}=o.ordinal[ordinal];assert.equal(a.host_graph6,labels[i][0]);assert.equal(b.host_graph6,labels[i][1]);assert.equal(a.method,b.method);assert.equal(a.computed_from,a.host_graph6);assert.equal(b.computed_from,a.host_graph6);
      const x=N.normalize(n,a.generators);assert.equal(x.action.key,action.key);const mask=graphMask(action,a.host_graph6,x.order);let back=x.back;
      if(mask!==m){const hit=locateMask(x.action,mask,y=>y===m?true:undefined);assert(hit);back=back.map(v=>hit.vertexMap[v]);}
      assert.equal(relabel(graphFromMask(action,m),back),a.host_graph6);
      const y=N.normalize(n,b.generators);assert.equal(y.action.key,action.key);const denseMask=graphMask(action,b.host_graph6,y.order),target=((1n<<BigInt(action.pairs.length))-1n)^m;let denseBack=y.back;
      if(denseMask!==target){const hit=locateMask(y.action,denseMask,z=>z===target?true:undefined);assert(hit);denseBack=denseBack.map(v=>hit.vertexMap[v]);}
      assert.equal(relabel(graphFromMask(action,m,true),denseBack),b.host_graph6);
      const ws=a.witnesses.map(w=>encodeSelection(w.selected_vertices,n));assert(ws.every(s=>s!==null));payload.push([perm(back),perm(denseBack),a.method,ws]);
    }
    const p=path.join(out,rel),data=bytes(payload),packed=gzipSync(data,{level:9});await fs.mkdir(path.dirname(p),{recursive:true});await fs.writeFile(p,packed);
    const rmeta=await fs.readFile(sr),imeta=await fs.readFile(ir);rawBytes+=raw.length;oldPacked+=rmeta.length;indexPacked+=imeta.length;recoveryPacked+=packed.length;
    specs.push({path:rel,pairs:labels.length,raw_sha256:sha(raw),raw_bytes:raw.length,index_sha256:sha(ix),index_bytes:ix.length,original_result_packed_sha256:sha(rmeta),original_index_packed_sha256:sha(imeta),sidecar_sha256:sha(data),sidecar_packed_sha256:sha(packed)});
  }
  assert.equal(ordinal,o.manifest.groups);
  const metadata={};for(const [root,prefix,paths] of [[source,'results',['summary.json',...new Set(q.selected_shards.map(x=>x.split('/')[0]+'/summary.json'))]],[indexRoot,'index',[...new Set(q.selected_shards.map(x=>x.split('/')[0]+'/manifest.json'))]]])for(const rel of paths){const data=await fs.readFile(path.join(root,rel));metadata[prefix+'/'+rel]={base64:data.toString('base64'),sha256:sha(data)};}
  const manifest={schema:'eppa-orbital-recovery-pilot-v1',scope:'sample',source:q.source,index:q.index,source_archive_sha256:q.source_archive_sha256,graph_index_sha256:sha(await fs.readFile(graphIndex)),orbital_manifest_sha256:sha(await fs.readFile(path.join(orbRoot,'manifest.json'))),pairs:ordinal,specs,metadata};
  await fs.writeFile(path.join(out,'manifest.json'),JSON.stringify(manifest)+'\n');console.log('ORDER4042_RECOVERY_ENCODED',JSON.stringify({pairs:ordinal,rawBytes,oldPacked,indexPacked,recoveryPacked,metadataBytes:(await fs.stat(path.join(out,'manifest.json'))).size}));
}
// A portable rebuild is permitted only after the caller verifies the packaged
// frozen source against the exact pinned commit; all restored byte hashes remain mandatory.
async function verifyRecoveryBinary(manifest,graphIndex,originalGraphIndex){
  assert.equal(manifest.graph_index_sha256,sha(await fs.readFile(originalGraphIndex??graphIndex)),'Original graph-index digest mismatch');
  if(originalGraphIndex!==undefined){assert.notEqual(path.resolve(graphIndex),path.resolve(originalGraphIndex));await fs.access(graphIndex);}
}
async function restore(orbRoot,side,out,graphIndex,originalGraphIndex){
  // No original raw result or index files are accessed by restore.
  const o=await orbital(orbRoot),m=await read(path.join(side,'manifest.json')),n=o.manifest.order;assert.equal(m.schema,'eppa-orbital-recovery-pilot-v1');assert.equal(m.source,o.manifest.source_commit);await verifyRecoveryBinary(m,graphIndex,originalGraphIndex);assert.equal(m.orbital_manifest_sha256,sha(await fs.readFile(path.join(orbRoot,'manifest.json'))));assert.equal(m.pairs,o.manifest.groups);await fs.mkdir(out,{recursive:false});let ordinal=0;
  for(const s of m.specs){assert(/^degree\d\d\/shard\d{4}\.jsonl\.gz$/.test(s.path));const z=await fs.readFile(path.join(side,s.path));assert.equal(sha(z),s.sidecar_packed_sha256);const data=gunzipSync(z);assert.equal(sha(data),s.sidecar_sha256);const rows=data.toString('ascii').trimEnd().split('\n').map(JSON.parse);assert.equal(rows.length,s.pairs);
    const labels=rows.map(([s,d],i)=>{const {a,m}=o.ordinal[ordinal+i];return [relabel(graphFromMask(a,m),decodePerm(s,n)),relabel(graphFromMask(a,m,true),decodePerm(d,n))];});
    const info=native(labels.flat(),graphIndex);const result=rows.flatMap(([, ,method,ws],i)=>reconstructPair(...labels[i],info.slice(2*i,2*i+2),method,ws,n));const raw=bytes(result),idx=bytes(labels);assert.equal(raw.length,s.raw_bytes);assert.equal(sha(raw),s.raw_sha256,'exact original result bytes differ '+s.path);assert.equal(idx.length,s.index_bytes);assert.equal(sha(idx),s.index_sha256,'exact original index bytes differ '+s.path);
    for(const [p,b] of [['results',raw],['index',idx]]){const target=path.join(out,p,s.path);await fs.mkdir(path.dirname(target),{recursive:true});// Reproduce the deterministic Python gzip framing used by the
      // index/census writer; verify the original packed digest as well.
      const g=spawnSync('python3',['-c','import sys,gzip; f=gzip.GzipFile(filename="",fileobj=sys.stdout.buffer,mode="wb",mtime=0,compresslevel=5);f.write(sys.stdin.buffer.read());f.close()'],{input:b,maxBuffer:64*1024*1024,timeout:60000});
      assert.equal(g.status,0,g.stderr?.toString());assert.equal(sha(g.stdout),p==='results'?s.original_result_packed_sha256:s.original_index_packed_sha256,'Original packed digest mismatch '+s.path);await fs.writeFile(target,g.stdout);}
    ordinal+=s.pairs;
  }
  assert.equal(ordinal,m.pairs);for(const [rel,v] of Object.entries(m.metadata)){assert(/^(results|index)\/(summary\.json|degree\d\d\/(summary|manifest)\.json)$/.test(rel));const b=Buffer.from(v.base64,'base64');assert.equal(sha(b),v.sha256);const target=path.join(out,rel);await fs.mkdir(path.dirname(target),{recursive:true});await fs.writeFile(target,b);}
  console.log('ORDER4042_RECOVERY_RESTORED',ordinal*2,m.specs.length,Object.keys(m.metadata).length);
}
export {reconstructPair,decodePerm,perm,bytes,verifyRecoveryBinary};
if(process.argv[1]&&path.resolve(process.argv[1])===new URL(import.meta.url).pathname){const [mode,...args]=process.argv.slice(2);if(mode==='build')await build(...args);else if(mode==='restore'&&args.length===4)await restore(...args);else if(mode==='restore-rebuilt'&&args.length===5)await restore(...args);else throw Error('Expected build, restore, or restore-rebuilt with verified frozen source');}
