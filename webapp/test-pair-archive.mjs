import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {gunzipSync} from 'node:zlib';
import {decode,blockSystems} from './core.mjs';
import {packPair,unpackPair} from './compact-pairs.mjs';
import {primitiveAction} from './compact-primitive.mjs';
import {openCompact} from './compact-catalogue-reader.mjs';
// Compare independent block-system enumeration and published metadata on
// complete small orders, then exercise the production reader for order 34.
const [site,archive]=process.argv.slice(2);
let checks=0;
for(const n of [6,8,12,18]){
  const nn=String(n).padStart(2,'0'),p=site+'/catalogue/eppa'+nn+'.jsonl.gz';
  const rows=gunzipSync(readFileSync(p)).toString('utf8').trim().split('\n').map(JSON.parse);
  const meta=JSON.parse(gunzipSync(readFileSync(site+'/analysis/filters'+nn+'.json.gz')));
  for(const r of rows){
    const p=primitiveAction(n,r.generators);
    assert.equal(p,blockSystems(decode(r.host_graph6),r.generators).length===0);
    assert.equal(p,meta[r.host_graph6].primitive);checks++;
  }
}
const root=new URL('file://'+archive.replace(/\/$/,'')+'/');
const reader=await openCompact(new URL('manifest.json',root),async u=>new Response(readFileSync(u)));
const m=reader.manifest;assert.equal(m.order,34);assert.equal(m.records,132580);
const q={mode:'occupancy',querySize:null,required:17,connected:true,coconnected:true,primitive:true,imprimitive:true,nonhomogeneous:false,classMask:255,coherence:'all'};
const matches=reader.search(q);
assert.equal(matches.counts.match,matches.ids.length);
for(const id of matches.ids.slice(0,25)){
  const a=await reader.detailWithFacts(id);
  assert.equal(a.annotation.status,'unavailable');assert.equal(a.facts.obstacle_count,null);
  assert(a.record.witnesses.some(w=>w.selected_vertices.length>=17));
  assert.deepEqual(await reader.exact(a.record.host_graph6),a.record);
}
const noClassification=reader.search({...q,classMask:64});
assert.equal(noClassification.counts.match,0);
assert(noClassification.counts.unknown>0);
const all=reader.search({...q,required:1,connected:false,coconnected:false});
assert.equal(all.counts.match,m.records);
const page=await reader.page(all.ids,0,25);
assert.equal(page.length,25);
assert.equal(new Set(page.map(r=>r.host_graph6)).size,25);
for(const i of [0,1,511,512,m.records-1]){
  const row=await reader.detail(i);
  assert.deepEqual(await reader.exact(row.host_graph6),row);
}
console.log('PAIR_ARCHIVE_BROWSER_READER',JSON.stringify({primitivityChecks:checks,graphs:m.records,halfConnected:matches.counts.match,unresolvedClassification:noClassification.counts.unknown,pagination:'passed',exactLookup:'passed'}));
