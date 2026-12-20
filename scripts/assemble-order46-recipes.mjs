#!/usr/bin/env node
// Development-only prototype: merge already independently audited semantic
// batch archives in canonical action/mask coordinates. This is NOT a
// release or retirement certificate. It does not restore raw source bytes.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {gunzipSync,gzipSync} from 'node:zlib';
import {decodeActions,encodeActions,decodeBlock,encodeBlock,Reader,witnesses,lex,permutationKey} from '../webapp/orbital-recipes.mjs';
const [root,out]=process.argv.slice(2);
assert(root&&out&&!fs.existsSync(out));
const sha=b=>createHash('sha256').update(b).digest('hex');
const json=p=>JSON.parse(fs.readFileSync(p,'utf8'));
function raw(dir,s){
 const z=fs.readFileSync(path.join(dir,s.file));
 assert.equal(z.length,s.packedBytes);
 const b=gunzipSync(z);
 assert.equal(b.length,s.bytes);assert.equal(sha(b),s.sha256);
 return b;
}
function packed(file,b){
 const z=gzipSync(b,{level:9});
 const p=path.join(out,file);fs.mkdirSync(path.dirname(p),{recursive:true});fs.writeFileSync(p,z);
 return {file,bytes:b.length,packedBytes:z.length,sha256:sha(b)};
}
const listKey=ws=>ws.map(x=>x.toString(16)).join(',');
const sameWs=(a,b)=>assert.equal(listKey(a),listKey(b),'Witness list changed in assembly');
const all=[],byKey=new Map();
let pairs=0,expectedShard=null,source=null;
for(const part of fs.readdirSync(root).sort()){
 const folder=path.join(root,part),dir=path.join(folder,'orbital46');
 if(!fs.existsSync(dir))continue;
 const m=json(path.join(dir,'manifest.json')),q=json(path.join(folder,'order46-recovery-batch-request.json')),a=json(path.join(folder,'audit46.json'));
 assert.equal(m.groups,q.expected_pairs);assert.equal(m.records,2*m.groups);
 assert.equal(m.source_commit,q.source);assert.equal(m.source_sha256,a.source);
 assert(a.allFiveIndexBytesEqual&&a.allSourceOrdinalsUnique&&a.verifiedBothOrientations);
 assert.equal(a.graphs,m.records);
 source??=q.source;assert.equal(source,q.source);
 assert.equal(q.order,46);assert.equal(m.order,46);assert.equal(q.batch,all.length);expectedShard??=0;assert.equal(q.first_shard,expectedShard);expectedShard+=q.selected_shards.length;
 const actions=decodeActions(raw(dir,m.dictionary)),browse=raw(dir,m.browse),ordReader=new Reader(raw(dir,m.sourceOrdinals));
 const ord=new Uint32Array(m.groups),seen=new Uint8Array(m.groups);
 assert.equal(browse.length,10*m.groups);
 for(let j=0;j<m.groups;j++){let v=ordReader.var();assert(v<2*m.groups&&!seen[v>>>1]);seen[v>>>1]=1;ord[j]=v+2*pairs;}ordReader.end();
 const p={part,dir,m,actions,browse,ord,start:pairs};pairs+=m.groups;all.push(p);
 let first=0;
 for(const c of m.chunks){assert.equal(c.first,first);first+=c.groups;}assert.equal(first,m.groups);
 for(const [idx,a] of actions.entries()){
  let g=byKey.get(a.key);
  if(!g){g={a:{...a},sources:[],templates:new Set(),lists:new Map(),count:0};byKey.set(a.key,g);}
  assert.equal(g.a.mode,a.mode,'Action mode differs; no implicit conversion allowed');
  if(a.mode!==2){
   const full=new Set(g.a.all.map(permutationKey));assert.equal(full.size,a.all.length);
   assert(a.all.every(x=>full.has(permutationKey(x))),'Different small full actions');
  }
  for(const x of a.templates??[])g.templates.add(x);
  for(const ws of a.lists??[])if(!g.lists.has(listKey(ws)))g.lists.set(listKey(ws),ws);
  const chunks=m.chunks.filter(c=>c.action===idx);
  const count=chunks.reduce((n,c)=>n+c.groups,0);assert(count>0);g.count+=count;
  g.sources.push({p,a,chunks});
 }
}
assert.equal(pairs,17166900);assert.equal(expectedShard,4206);
const actions=[...byKey.values()].sort((a,b)=>b.count-a.count||lex(a.a.key,b.a.key));
for(const g of actions){
 const a=g.a;
 if(a.mode===1){a.templates=[...g.templates].sort(lex);delete a.prepared;assert(a.templates.length<=12000);}
 if(a.mode===2){a.lists=[...g.lists.values()];g.listID=new Map(a.lists.map((ws,i)=>[listKey(ws),i]));}
}
fs.mkdirSync(out,{recursive:true});
const dictRaw=encodeActions(actions.map(g=>g.a)),decoded=decodeActions(dictRaw);
const dictionary=packed('actions.bin.gz',dictRaw),browse=Buffer.alloc(10*pairs),ord=Buffer.alloc(5*pairs),ordSeen=new Uint8Array(pairs);
let off=0,ordinalOff=0,bothConnected=0;const chunks=[];
function varint(v){while(v>=128){ord[ordinalOff++]=v%128+128;v=Math.floor(v/128);}ord[ordinalOff++]=v;}
function* stream(s){
 for(const c of s.chunks){
  const rows=decodeBlock(s.a,raw(s.p.dir,c));assert.equal(rows.length,c.groups);
  assert.equal(rows[0].m.toString(16),c.firstMask);assert.equal(rows.at(-1).m.toString(16),c.lastMask);
  for(const [i,r] of rows.entries())yield {r,a:s.a,p:s.p,i:c.first+i};
 }
}
for(const [idx,g] of actions.entries()){
 const a=decoded[idx],src=g.sources.map(s=>stream(s)),heads=src.map(s=>s.next());
 let prev=-1n,block=[],local=0,total=0;
 const emit=()=>{
  if(!block.length)return;
  const data=encodeBlock(a,block),got=decodeBlock(a,data);assert.deepEqual(got,block);
  chunks.push({...packed('blocks/'+String(idx).padStart(5,'0')+'/'+String(local++).padStart(5,'0')+'.bin.gz',data),action:idx,first:off-block.length,groups:block.length,firstMask:block[0].m.toString(16),lastMask:block.at(-1).m.toString(16)});
  block=[];
 };
 // The regular case is invariant per action: compare every source action
 // once. For exceptional actions compare the complete witness set per row.
 if(a.mode===0)for(const s of g.sources)sameWs(witnesses(s.a,0n),witnesses(a,0n));
 for(;;){
  let at=-1;for(let j=0;j<heads.length;j++)if(!heads[j].done&&(at<0||heads[j].value.r.m<heads[at].value.r.m))at=j;
  if(at<0)break;
  const x=heads[at].value,{m,wsId}=x.r;heads[at]=src[at].next();
  assert(m>prev,'Duplicate or unsorted recipe mask across batches');prev=m;
  let id=0;
  if(a.mode===1)sameWs(witnesses(x.a,m,wsId),witnesses(a,m));
  if(a.mode===2){const ws=witnesses(x.a,m,wsId);id=g.listID.get(listKey(ws));assert(Number.isInteger(id));sameWs(ws,witnesses(a,m,id));}
  const rec={m,wsId:id};block.push(rec);
  const v=x.p.ord[x.i];assert(v<2*pairs&&!ordSeen[v>>>1]);ordSeen[v>>>1]=1;varint(v);
  const k=x.i*10; x.p.browse.copy(browse,10*off,k,k+10);
  if((x.p.browse[k+2]&6)===6)bothConnected+=2;
  off++;total++;if(block.length===4096)emit();
 }
 emit();assert.equal(total,g.count);
 console.log('ASSEMBLED_ACTION',idx,total,local);
}
assert.equal(off,pairs);assert(ordSeen.every(Boolean));assert(ordinalOff<=ord.length);
const report={schema:'order46-batch-assembly-probe-v1',scope:'development-only',source,groups:pairs,records:2*pairs,actions:actions.length,bothConnected,batches:all.map(p=>p.part),dictionary,browse:packed('search.bin.gz',browse),sourceOrdinals:packed('source-ordinals.bin.gz',ord.subarray(0,ordinalOff)),chunks};
fs.writeFileSync(path.join(out,'probe-report.json'),JSON.stringify(report)+'\n');console.log('ASSEMBLY_PROBE_OK',pairs,actions.length,bothConnected);
