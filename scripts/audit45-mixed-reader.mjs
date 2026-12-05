// Independent streaming reader check for the complete mixed order-45 archive.
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import path from 'node:path';
import {pathToFileURL} from 'node:url';
import {openCompact} from '../webapp/compact-catalogue-reader.mjs';
const root=process.argv[2],r=await openCompact(pathToFileURL(path.resolve(root,'manifest.json')),async u=>new Response(await fs.readFile(u)));
const m=r.manifest;assert.equal(m.schema,'eppa-compact-groups-v3');assert.equal(m.order,45);assert.equal(m.records,399420);assert.equal(m.singletons,130);assert.equal(m.pairRecords,399290);
const seen=new Set();let prev=null,singles=0;
for(let i=0;i<m.records;i++){
 const {record:x,facts,annotation}=await r.detailWithFacts(i);
 assert.equal(x.status,'complete');assert.equal(x.minimum_vertices,1);assert.equal(x.order,45);assert(!seen.has(x.host_graph6));seen.add(x.host_graph6);
 const [k,min,flags,cm,d]=r.index.subarray(5*i,5*i+5);
 assert.equal(k,Math.max(...x.witnesses.map(w=>w.selected_vertices.length)));assert.equal(min,1);assert.equal(cm,128);assert.equal(d*45,2*x.edges);assert(flags&1);
 assert.equal(annotation.status,'unavailable');assert.equal(facts.connected,x.connected);
 if(i<m.pairRecords){
  if(i%2===0)prev=x;
  else {assert.equal(prev.complement_graph6,x.host_graph6);assert.equal(x.complement_graph6,prev.host_graph6);prev=null;}
 }else {assert.equal(x.complement_graph6,x.host_graph6);singles++;}
 if(i%512===0||i===m.pairRecords-1||i===m.records-1||i>=m.pairRecords)assert.equal(await r.exactId(x.host_graph6),i);
}
assert.equal(seen.size,m.records);assert.equal(singles,130);assert.equal(prev,null);
const q={mode:'occupancy',querySize:null,required:1,connected:false,coconnected:false,primitive:true,imprimitive:true,nonhomogeneous:false,classMask:255,coherence:'all'};
assert.equal(r.searchRuns(q).total,m.records);
console.log('ORDER45_MIXED_READER_VERIFIED',m.records,singles);
