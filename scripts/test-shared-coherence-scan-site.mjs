import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {pathToFileURL} from 'node:url';
import {resolve} from 'node:path';
import {compactBrowse,openCompactOrder,canBrowseCompact} from '../webapp/compact-browse.mjs';
import {CLASSIFICATION_GROUPS,occupancyMinimum} from '../webapp/core.mjs';
const root=resolve(process.argv[2]),registry=JSON.parse(await readFile(root+'/compact-catalogue/index.json','utf8'));
registry.url=pathToFileURL(root+'/compact-catalogue/index.json');
globalThis.fetch=async u=>new Response(await readFile(u));
const n=26,r=await openCompactOrder(registry,n);await r.enableSharedCoherence();
const all=[];for(let i=0;i<r.manifest.records;i++)all.push(await r.detailWithFacts(i));
for(const ratio of ['0','1/2','1'])for(const coherence of ['yes','no']){
  const d={coherence,mode:'occupancy',min:n,max:n,availableOrders:[n],query:'',ratio,classification:CLASSIFICATION_GROUPS,primitive:true,imprimitive:true,connected:false,coconnected:false,nonhomogeneous:false};
  const k=occupancyMinimum(ratio,n);
  const expected=all.filter(({record,maximalCoherence})=>record.witnesses.some((w,i)=>w.selected_vertices.length>=k&&maximalCoherence[i]===coherence));
  assert(canBrowseCompact(registry,d));
  const found=await compactBrowse(registry,d);assert.equal(found.total,expected.length);
  const first=await found.page(0,Math.min(25,found.total));
  for(const [i,x] of first.entries()){
    assert.equal(x.record.host_graph6,expected[i].record.host_graph6);
    const e=expected[i];assert.deepEqual(x.matches.map(w=>w.selected_vertices),e.record.witnesses.filter((w,j)=>w.selected_vertices.length>=k&&e.maximalCoherence[j]===coherence).map(w=>w.selected_vertices));
  }
  console.log('SHARED_COHERENCE_SCAN_VERIFIED',n,ratio,coherence,found.total,found.counts.unknown);
}
