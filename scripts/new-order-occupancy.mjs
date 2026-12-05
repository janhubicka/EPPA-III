// Read only verified public records; exact comparisons use integer ratios.
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import path from 'node:path';
import {pathToFileURL} from 'node:url';
import {openOrbital} from '../webapp/orbital-reader.mjs';
import {openCompact} from '../webapp/compact-catalogue-reader.mjs';
import {decode,encode,induced,validGenerator} from '../webapp/core.mjs';
const [site,out]=process.argv.slice(2);
const orders=[38,39,41,43,47],expected=[814216,48462,52488,99880,364724];
const read=async p=>JSON.parse(await fs.readFile(p,'utf8'));
const local=async u=>new Response(await fs.readFile(u));
const reg=await read(path.join(site,'compact-catalogue','index.json'));
await fs.mkdir(out,{recursive:true});
const counts=[],candidates=[];
for(let i=0;i<orders.length;i++){
 const n=orders[i],s=reg.orders[n];
 assert.equal(s.records,expected[i]);assert.equal(s.scope,'ordinary-eppa-complete');
 const url=pathToFileURL(path.resolve(site,'compact-catalogue',s.file));
 const r=s.format==='orbital-v1'?await openOrbital(url,local):await openCompact(url,local,s.packedManifest??null);
 assert.equal(r.manifest.order,n);assert.equal(r.manifest.records,s.records);
 assert.equal(r.manifest.source_sha256,s.source_sha256);
 const bins={},band={below:0,exactThird:0,strictThird:0,halfOrMore:0},both={...band},primitiveBoth={...band},degree={};
 const ids=[];
 for(let j=0;j<s.records;j++){
  const [k,min,flags,cm,d]=r.index.subarray(5*j,5*j+5);
  assert(k>=1&&k<=n&&min===1&&(flags&1)&&cm===128&&d<n);
  assert.equal(Boolean(flags&16),k===n);
  const cat=3*k<n?'below':3*k===n?'exactThird':2*k<n?'strictThird':'halfOrMore';
  bins[k]=(bins[k]??0)+1;band[cat]++;degree[d]=(degree[d]??0)+1;
  if((flags&6)===6){both[cat]++;if(flags&8)primitiveBoth[cat]++;}
  if(cat!=='below')ids.push(j);
 }
 assert.equal(Object.values(band).reduce((a,b)=>a+b,0),s.records);
 for(let d=0;d<n;d++)assert.equal(degree[d]??0,degree[n-1-d]??0);
 // All high-occupancy candidates unless the independent reconstruction
 // budget is reached. The full histogram is always exact.
 const lim=512;
 for(const j of ids.slice(0,lim)){
  const {record,facts}=await r.detailWithFacts(j);
  const k=r.index[5*j],H=decode(record.host_graph6);
  assert.equal(H.length,n);assert.equal(Math.max(...record.witnesses.map(w=>w.selected_vertices.length)),k);
  assert(record.generators.every(g=>validGenerator(H,g)));
  for(const w of record.witnesses)assert.equal(encode(induced(H,w.selected_vertices)),w.subgraph_graph6);
  candidates.push({order:n,id:j,maximum:k,primitive:facts.primitive,both:facts.connected&&facts.coconnected,record});
 }
 const row={order:n,records:s.records,source_commit:s.source_commit,maximum_histogram:bins,ratio_counts:band,both_connected:both,primitive_both_connected:primitiveBoth,degree_histogram:degree,high_occupancy_candidates:ids.length,independently_reconstructed:Math.min(ids.length,lim)};
 counts.push(row);console.log('NEW_ORDER_OCCUPANCY',JSON.stringify(row));
}
const report={schema:'eppa-new-order-occupancy-v1',pages:'0f45288d7cc821b3aa006ab2117b41cf13d94892',orders:counts,graphs:counts.reduce((a,b)=>a+b.records,0)};
assert.equal(report.graphs,1379770);
await fs.writeFile(path.join(out,'summary.json'),JSON.stringify(report,null,2)+'\n');
await fs.writeFile(path.join(out,'candidates.jsonl'),candidates.map(x=>JSON.stringify(x)+'\n').join(''));
