#!/usr/bin/env node
// Semantic view only. Original exact labelled records remain in the pinned release.
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import {createReadStream} from 'node:fs';
import {createInterface} from 'node:readline';
import path from 'node:path';
import {gzipSync,gunzipSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {spawnSync} from 'node:child_process';
import {makeNormalizer} from './orbital-normalizer.mjs';
import {mask,imageMask,decode,validGenerator} from '../webapp/core.mjs';
import {graphMask,graphFromMask,canonicalSelection,regularMaxima,factsFor,encodeActions,decodeActions,encodeBlock,decodeBlock,Writer,lex} from '../webapp/orbital-recipes.mjs';
import {relabel} from '../webapp/compact-pairs.mjs';
import {encodeGroupKinds,decodeGroupLayout} from '../webapp/orbital-record-layout.mjs';
const [input,out,binary,setBinary]=process.argv.slice(2);assert(input&&out&&binary);
const sha=b=>createHash('sha256').update(b).digest('hex');
const normal=makeNormalizer(binary),seen=new Uint8Array(408410);
let groups=0,records=0,singles=0;const digest=createHash('sha256');
for await(const line of createInterface({input:createReadStream(input),crlfDelay:Infinity})){
 const [ordinal,src,rows]=JSON.parse(line);
 assert(!seen[ordinal]&&ordinal>=0&&ordinal<seen.length);seen[ordinal]=1;
 assert([1,2].includes(src.length)&&src.length===rows.length);
 const s=src[0],r=rows[0];assert.equal(r.host_graph6,s.graph6);assert.equal(r.status,'complete');
 const A=decode(s.graph6);assert(s.generators.every(g=>validGenerator(A,g)));
 const {action:a,order,back}=normal.normalize(49,s.generators);
 const m=graphMask(a,s.graph6,order);
 assert.equal(graphFromMask(a,m),relabel(s.graph6,order));
 const ws=r.witnesses.map(w=>canonicalSelection(a,imageMask(mask(w.selected_vertices),back))).sort(lex);
 assert(ws.length&&new Set(ws).size===ws.length);
 if(src.length===2){
   const t=src[1],u=rows[1],P=Array(49);
   s.lab.forEach((v,i)=>P[v]=t.complement_lab[i]);
   assert.equal(relabel(t.graph6,order.map(v=>P[v])),graphFromMask(a,m,true));
   const other=u.witnesses.map(w=>canonicalSelection(a,imageMask(mask(w.selected_vertices),order.map(v=>P[v]).reduce((acc,v,i)=>(acc[v]=i,acc),[])))).sort(lex);
   if(other.length!==ws.length||other.some((x,i)=>x!==ws[i])){
     assert(setBinary,'Exact coloured orbit verifier required');
     const h=graphFromMask(a,m),p=spawnSync(setBinary,[],{input:[...ws,...other].map(x=>h+' '+x.toString(16)).join('\n')+'\n',encoding:'utf8',maxBuffer:64*1024*1024});
     assert.equal(p.status,0,p.stderr);const keys=p.stdout.trimEnd().split('\n');
     assert.equal(keys.length,ws.length+other.length);
     assert.equal(new Set(keys.slice(0,ws.length)).size,ws.length);
     assert.deepEqual(keys.slice(0,ws.length).sort(),keys.slice(ws.length).sort(),'Complement selection orbits differ');
   }
 }else{
   assert.equal(s.canonical,s.complement_canonical);singles++;
 }
 const f=factsFor(a,m,ws);
 a.records.push({m,ws,ordinal,size:src.length,f});
 digest.update(JSON.stringify([ordinal,src.map(x=>x.canonical)])+'\n');
 groups++;records+=src.length;
 if(groups%50000===0)console.log('NORMALIZED',groups,records,JSON.stringify(normal.stats()));
}
assert(groups===408410&&records===816730&&singles===90&&seen.every(Boolean));
const actions=[...normal.actions.values()].sort((a,b)=>b.records.length-a.records.length||lex(a.key,b.key));
for(const a of actions){
 a.records.sort((x,y)=>lex(x.m,y.m));
 assert(a.records.every((r,i)=>!i||r.m>a.records[i-1].m),'Duplicate normalized mask');
 // Retain full exact witness lists except where the regular-action formula
 // agrees for every record. No unverified intrinsic template is substituted.
 let regular=a.mode===0;
 if(regular){const w=regularMaxima(a);regular=a.records.every(r=>r.ws.length===w.length&&r.ws.every((x,i)=>x===w[i]));}
 if(!regular){
   a.mode=2;a.all=null;const ids=new Map();a.lists=[];
   for(const r of a.records){const k=r.ws.map(x=>x.toString(16)).join(',');if(!ids.has(k)){ids.set(k,a.lists.length);a.lists.push(r.ws);}r.wsId=ids.get(k);}
 }
}
await fs.mkdir(out,{recursive:true});
async function emit(file,raw){
 const z=gzipSync(raw,{level:9});await fs.mkdir(path.dirname(path.join(out,file)),{recursive:true});
 await fs.writeFile(path.join(out,file),z);assert.deepEqual(gunzipSync(z),Buffer.from(raw));
 return {file,bytes:raw.length,packedBytes:z.length,sha256:sha(raw),packedSha256:sha(z)};
}
const dictionary=await emit('actions.bin.gz',encodeActions(actions));
const decoded=decodeActions(gunzipSync(await fs.readFile(path.join(out,dictionary.file))));
const browse=new Uint8Array(5*records),kinds=[],ord=new Writer(),chunks=[];
let g=0,id=0,orbits=0;
for(const [ai,a] of actions.entries()){
 const b=decoded[ai];assert.equal(a.key,b.key);
 for(let start=0;start<a.records.length;start+=4096){
  const rs=a.records.slice(start,start+4096),raw=encodeBlock(a,rs);
  const c=await emit('blocks/'+String(ai).padStart(5,'0')+'/'+String(start/4096).padStart(5,'0')+'.bin.gz',raw);
  const ds=decodeBlock(b,gunzipSync(await fs.readFile(path.join(out,c.file))));
  chunks.push({...c,action:ai,first:g,groups:rs.length,firstMask:rs[0].m.toString(16),lastMask:rs.at(-1).m.toString(16)});
  for(const [j,d] of ds.entries()){
   const r=rs[j];assert.equal(d.m,r.m);
   const ws=(await import('../webapp/orbital-recipes.mjs')).witnesses(b,d.m,d.wsId);
   assert.deepEqual(ws,r.ws);
   const f=factsFor(b,d.m,ws);assert.deepEqual(f,r.f);
   browse.set(f.slice(0,5),5*id++);
   if(r.size===2)browse.set(f.slice(5),5*id++);
   kinds.push(r.size);ord.var(r.ordinal);orbits+=ws.length*r.size;g++;
  }
 }
}
assert(g===groups&&id===records);
const groupKinds=await emit('group-kinds.bin.gz',encodeGroupKinds(kinds));
assert.equal(decodeGroupLayout(gunzipSync(await fs.readFile(path.join(out,groupKinds.file))),g,id).singletons,singles);
const search=await emit('search.bin.gz',browse),sourceOrdinals=await emit('source-ordinals.bin.gz',ord.finish());
const manifest={schema:'eppa-orbital-recipes-v2',order:49,scope:'complete-semantic',source_release:507395189,
 source_sha256:'f9a76a2e0b98f65391c84fc4560fccff08e7abbbae6bfa21ed930bc829c509d5',
 records,groups,singletons:singles,actions:actions.length,dictionary,search,browse:search,groupKinds,sourceOrdinals,chunks};
await fs.writeFile(path.join(out,'manifest.json'),JSON.stringify(manifest)+'\n');
const report={schema:'eppa-order49-orbital-build-v2',groups,records,singletons:singles,actions:actions.length,orbits,sourceInventorySha256:digest.digest('hex'),allDecodedWitnessListsEqual:true};
await fs.writeFile(path.join(out,'report.json'),JSON.stringify(report,null,2)+'\n');console.log('BUILT',JSON.stringify(report));
