#!/usr/bin/env node
// Independent readback against every exact checkpoint result. The coloured
// nauty executable compares full automorphism orbits, not just set sizes.
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import {createReadStream} from 'node:fs';
import {createInterface} from 'node:readline';
import {gunzipSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {spawnSync} from 'node:child_process';
import path from 'node:path';
import {decodeActions,decodeBlock,Reader,graphFromMask,graphMask,witnesses,inverse,lex} from '../webapp/orbital-recipes.mjs';
import {decodeGroupLayout} from '../webapp/orbital-record-layout.mjs';
import {mask,imageMask,decode} from '../webapp/core.mjs';
import {relabel} from '../webapp/compact-pairs.mjs';
import {makeNormalizer,locateMask} from './orbital-normalizer.mjs';
const [input,root,actionBinary,setBinary,report]=process.argv.slice(2);
const sha=b=>createHash('sha256').update(b).digest('hex');
const m=JSON.parse(await fs.readFile(path.join(root,'manifest.json'),'utf8'));
assert(m.schema==='eppa-orbital-recipes-v2'&&m.order===49&&m.records===816730&&m.groups===408410&&m.singletons===90);
async function read(s){
 assert(!s.file.includes('..')&&!path.isAbsolute(s.file));
 const z=await fs.readFile(path.join(root,s.file));assert.equal(sha(z),s.packedSha256);assert.equal(z.length,s.packedBytes);
 const b=gunzipSync(z);assert.equal(b.length,s.bytes);assert.equal(sha(b),s.sha256);return b;
}
const actions=decodeActions(await read(m.dictionary)),layout=decodeGroupLayout(await read(m.groupKinds),m.groups,m.records);
const search=await read(m.browse);assert.equal(search.length,5*m.records);
const r=new Reader(await read(m.sourceOrdinals)),loc=new Int32Array(m.groups);loc.fill(-1);
for(let i=0;i<m.groups;i++){const o=r.var();assert(o<m.groups&&loc[o]===-1);loc[o]=i;}r.end();
const actionAt=new Uint32Array(m.groups),maskAt=Array(m.groups),listAt=new Uint32Array(m.groups);
let next=0;
for(const c of m.chunks){
 assert.equal(c.first,next);const rows=decodeBlock(actions[c.action],await read(c));assert.equal(rows.length,c.groups);
 for(const x of rows){actionAt[next]=c.action;maskAt[next]=x.m;listAt[next]=x.wsId;next++;}
}
assert.equal(next,m.groups);
const normal=makeNormalizer(actionBinary),seen=new Uint8Array(m.groups),digest=createHash('sha256');
let groups=0,records=0,singletons=0,checks=0;
let queries=[],comparisons=[];
function flush(){
 if(!queries.length)return;
 const p=spawnSync(setBinary,[],{input:queries.join('\n')+'\n',encoding:'utf8',maxBuffer:64*1024*1024,timeout:180000});
 assert.equal(p.status,0,p.stderr);const keys=p.stdout.trimEnd().split('\n');assert.equal(keys.length,queries.length);
 for(const [start,n,k] of comparisons){
  const a=keys.slice(start,start+n),b=keys.slice(start+n,start+n+k);
  assert.equal(new Set(a).size,n,'Duplicate source selection orbit');
  assert.deepEqual(a.sort(),b.sort(),'Maximal selection orbit mismatch');
 }
 queries=[];comparisons=[];
}
for await(const line of createInterface({input:createReadStream(input),crlfDelay:Infinity})){
 const [ordinal,src,rows]=JSON.parse(line),g=loc[ordinal];
 assert(g>=0&&!seen[ordinal]);seen[ordinal]=1;assert.equal(layout.size(g),src.length);
 const a=actions[actionAt[g]],target=maskAt[g],ws=witnesses(a,target,listAt[g]);
 const all=(1n<<BigInt(a.pairs.length))-1n;
 for(const [j,s] of src.entries()){
  const row=rows[j];assert(row.status==='complete'&&row.host_graph6===s.graph6&&row.canonical_graph6===s.canonical);
  // Locate the exact isomorphism, including a possible normalizer move.
  const q=normal.normalize(49,s.generators);assert.equal(q.action.key,a.key);
  const sm=graphMask(q.action,s.graph6,q.order),tm=j?all^target:target;
  const hit=sm===tm?{vertexMap:Array.from({length:49},(_,i)=>i)}:locateMask(q.action,sm,x=>x===tm?true:undefined);
  assert(hit,'No exact action-coordinate isomorphism');
  const map=q.back.map(v=>hit.vertexMap[v]); // source vertex -> target vertex
  const h=graphFromMask(a,tm);
  assert.equal(relabel(s.graph6,inverse(map)),h);
  const original=row.witnesses.map(w=>imageMask(mask(w.selected_vertices),map));
  const start=queries.length;
  for(const S of [...original,...ws])queries.push(h+' '+S.toString(16));
  comparisons.push([start,original.length,ws.length]);
  assert.equal(original.length,ws.length);
  const id=layout.recordId(g,Boolean(j)),k=5*id,flags=search[k+2];
  assert.equal(search[k],Math.max(...ws.map(x=>x.toString(2).replaceAll('0','').length)));
  assert.equal(search[k+1],1);assert.equal(search[k+3],128);assert(flags&1);
  assert.equal(Boolean(flags&2),row.connected);assert.equal(49*search[k+4],2*row.edges);
  checks++;records++;
  if(queries.length>=4096)flush();
 }
 digest.update(JSON.stringify([ordinal,src.map(x=>x.canonical)])+'\n');
 groups++;singletons+=src.length===1;
 if(groups%50000===0)console.log('AUDITED',groups,records);
}
flush();assert(groups===408410&&records===816730&&singletons===90&&seen.every(Boolean));
const result={schema:'eppa-order49-orbital-independent-audit-v1',groups,records,singletons,checks,
 allSourceOrdinalsUnique:true,allLabelsAndSelectionsVerified:true,allComplementOrientationsVerified:true,
 allBrowseCoreFactsVerified:true,manifestSha256:sha(await fs.readFile(path.join(root,'manifest.json'))),
 sourceInventorySha256:digest.digest('hex')};
await fs.writeFile(report,JSON.stringify(result,null,2)+'\n');console.log('AUDIT_COMPLETE',JSON.stringify(result));
