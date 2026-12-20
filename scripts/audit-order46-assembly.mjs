#!/usr/bin/env node
// Independently audit published-site recipe assembly against the verified
// source-bound parts. Match every pair by global source ordinal, not by
// assembly order. Check mask/action identity, orientation, full witness sets
// and all ten browse bytes using the decoded merged payload.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {gunzipSync} from 'node:zlib';
import {decodeActions,decodeBlock,Reader,witnesses,permutationKey} from '../webapp/orbital-recipes.mjs';
const [root,assembled,reportPath]=process.argv.slice(2);
assert(root&&assembled&&reportPath);
const sha=b=>createHash('sha256').update(b).digest('hex');
const json=p=>JSON.parse(fs.readFileSync(p,'utf8'));
const get=(dir,s)=>{
 const z=fs.readFileSync(path.join(dir,s.file)); assert.equal(z.length,s.packedBytes);
 const b=gunzipSync(z);assert.equal(b.length,s.bytes);assert.equal(sha(b),s.sha256);return b;
};
const m=json(path.join(assembled,'probe-report.json'));
assert.equal(m.records,34333800);assert.equal(m.groups,17166900);
const N=m.groups;
const inverse=new Uint32Array(N);inverse.fill(0xffffffff);
const orientation=new Uint8Array(N);
const ord=new Reader(get(assembled,m.sourceOrdinals));
for(let j=0;j<N;j++){
 const v=ord.var();assert(v<2*N&&inverse[v>>>1]===0xffffffff);
 inverse[v>>>1]=j;orientation[v>>>1]=v&1;
}
ord.end();assert(inverse.every(x=>x!==0xffffffff));
const browse=get(assembled,m.browse),actions=decodeActions(get(assembled,m.dictionary));
assert(actions.length<=65536,'Too many actions for uint16 index');
const keyMap=new Map(actions.map((a,i)=>[a.key,i]));assert.equal(keyMap.size,actions.length);
const maskLo=new Uint32Array(N),maskHi=new Uint32Array(N),action=new Uint16Array(N),wsId=new Uint32Array(N);
let groups=0;
for(const c of m.chunks){
 assert.equal(c.first,groups);
 const rows=decodeBlock(actions[c.action],get(assembled,c));assert.equal(rows.length,c.groups);
 for(let j=0;j<rows.length;j++){
  const r=rows[j],p=groups+j;assert(r.m>=0n&&r.m<=0xffffffffffffffffn,'Mask exceeds independent 64-bit audit capacity');maskLo[p]=Number(r.m&0xffffffffn);maskHi[p]=Number(r.m>>32n);action[p]=c.action;wsId[p]=r.wsId;
 }
 groups+=rows.length;
}
assert.equal(groups,N);
let first=0,parts=0,verifiedOrbits=0,both=0;
const histogram={};
const wkey=ws=>ws.map(x=>x.toString(16)).join(',');
const same=(a,b)=>assert.equal(wkey(a),wkey(b),'Witness set mismatch');
for(const part of fs.readdirSync(root).sort()){
 const dir=path.join(root,part,'orbital46');if(!fs.existsSync(dir))continue;
 const sm=json(path.join(dir,'manifest.json')),a0=json(path.join(root,part,'audit46.json'));
 assert.equal(a0.graphs,2*sm.groups);assert.equal(a0.source,sm.source_sha256);
 assert(a0.verifiedBothOrientations&&a0.allFiveIndexBytesEqual&&a0.allSourceOrdinalsUnique);
 const A=decodeActions(get(dir,sm.dictionary)),B=get(dir,sm.browse),o=new Reader(get(dir,sm.sourceOrdinals));
 const am=A.map(a=>{const id=keyMap.get(a.key);assert(Number.isInteger(id));const v=actions[id];assert.equal(a.mode,v.mode);if(a.mode!==2){const all=new Set(v.all.map(permutationKey));assert.equal(all.size,a.all.length);assert(a.all.every(x=>all.has(permutationKey(x))));}if(a.mode===0)same(witnesses(a,0n),witnesses(v,0n));return id;});
 let count=0;const seen=new Uint8Array(sm.groups);
 for(const c of sm.chunks){
  const aa=A[c.action],i=am[c.action],bb=actions[i],rows=decodeBlock(aa,get(dir,c));
  assert.equal(c.first,count);assert.equal(rows.length,c.groups);
  for(const r of rows){
   const v=o.var();assert(v<2*sm.groups&&!seen[v>>>1]);seen[v>>>1]=1;
   const source=first+(v>>>1),p=inverse[source];
   assert.equal(orientation[source],v&1);assert.equal(action[p],i);
   assert.equal(maskLo[p],Number(r.m&0xffffffffn));assert.equal(maskHi[p],Number(r.m>>32n));
   if(aa.mode!==0)same(witnesses(aa,r.m,r.wsId),witnesses(bb,r.m,wsId[p]));
   for(let j=0;j<10;j++)assert.equal(B[10*count+j],browse[10*p+j]);
   if((B[10*count+2]&6)===6)both+=2;
   count++;
  }
 }
 o.end();assert.equal(count,sm.groups);assert(seen.every(Boolean));
 first+=count;parts++;verifiedOrbits+=a0.witnessOrbits;
 for(const [k,n] of Object.entries(a0.maximumHistogram))histogram[k]=(histogram[k]??0)+n;
 console.log('INDEPENDENT_ASSEMBLY_PART_OK',part,count);
}
assert.equal(first,N);assert.equal(parts,m.batches.length);assert.equal(both,m.bothConnected);
assert.equal(Object.values(histogram).reduce((a,b)=>a+b,0),2*N);
const report={schema:'eppa-order46-assembled-semantic-audit-v1',order:46,graphs:2*N,pairs:N,parts,source_commit:m.source,bothConnected:both,witnessOrbits:verifiedOrbits,maximumHistogram:histogram,allSourceOrdinalsUnique:true,allFiveIndexBytesEqual:true,verifiedBothOrientations:true,allActionMasksEqual:true,allWitnessSetsEqual:true,assembly_manifest_sha256:sha(fs.readFileSync(path.join(assembled,'probe-report.json')))};
fs.writeFileSync(reportPath,JSON.stringify(report,null,2)+'\n');
console.log('ORDER46_INDEPENDENT_ASSEMBLY_OK',JSON.stringify(report));
