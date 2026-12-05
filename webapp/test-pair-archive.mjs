import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {gunzipSync} from 'node:zlib';
import {decode,blockSystems} from './core.mjs';
import {packPair,unpackPair} from './compact-pairs.mjs';
import {primitiveAction} from './compact-primitive.mjs';
import {openCompact} from './compact-catalogue-reader.mjs';
import {scanIndex,scanIndexRuns,indexAt} from './compact-catalogue.mjs';
// Compare independent block-system enumeration and published metadata on
// complete small orders, then exercise the production reader for order 34.
const [site,archive,order='34']=process.argv.slice(2),n=Number(order),expectedGraphs={32:677402,34:132580,36:1963202,38:814216,39:48462,41:52488,43:99880,45:399420,47:364724}[n];
assert(expectedGraphs);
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
const readArchive=u=>new Response(readFileSync(u));
const archiveReport=JSON.parse(readFileSync(new URL('report.json',root),'utf8'));
const reader=await openCompact(new URL('manifest.json',root),readArchive,archiveReport.packedManifest??null);
if(archiveReport.packedManifest){
  assert.deepEqual(reader.manifest,JSON.parse(readFileSync(new URL('manifest.json',root),'utf8')));
  assert(reader.manifest.detailDirectoryWidth===512);
  for(const [i,c] of reader.manifest.chunks.entries())assert.equal(c.file,'details/'+String(Math.floor(i/512)).padStart(3,'0')+'/'+String(i).padStart(6,'0')+'.pairs.jsonl.gz');
}
const m=reader.manifest;assert.equal(m.order,n);assert.equal(m.records,expectedGraphs);
const q={mode:'occupancy',querySize:null,required:n/2,connected:true,coconnected:true,primitive:true,imprimitive:true,nonhomogeneous:false,classMask:255,coherence:'all'};
const matches=reader.search(q);
assert.equal(matches.counts.match,matches.ids.length);
for(const id of matches.ids.slice(0,25)){
  const a=await reader.detailWithFacts(id);
  assert.equal(a.annotation.status,'unavailable');assert.equal(a.facts.obstacle_count,null);
  assert(a.record.witnesses.some(w=>w.selected_vertices.length>=n/2));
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
// Compare the new range-based browse path with the original index scan
// on the whole new order and on the original published search indexes.
function checkRuns(index,q){
  const old=scanIndex(index,q),fast=scanIndexRuns(index,q);
  assert.deepEqual(fast.counts,old.counts);
  assert.equal(fast.total,old.ids.length);
  for(let i=0;i<fast.total;i++)assert.equal(indexAt(fast.runs,i),old.ids[i]);
  return fast;
}
const queries=[q,{...q,required:1,connected:false,coconnected:false},{...q,classMask:64},{...q,primitive:false},{...q,imprimitive:false},{...q,nonhomogeneous:true}];
for(const query of queries)checkRuns(reader.index,query);
const unrestricted=checkRuns(reader.index,queries[1]);
assert.equal(unrestricted.runs.length,3);
const registry=JSON.parse(readFileSync(site+'/compact-catalogue/index.json','utf8'));
let rangeChecks=queries.length;
for(const [k,s] of Object.entries(registry.orders)){
  if(s.scope==='ordinary-eppa-complete')continue;
  const folder=site+'/compact-catalogue/order'+String(k).padStart(2,'0');
  const m=JSON.parse(readFileSync(folder+'/manifest.json','utf8'));
  const idx=gunzipSync(readFileSync(folder+'/'+m.index.file));
  for(const query of queries){checkRuns(idx,{...query,required:Math.max(1,Math.ceil(Number(k)/2))});rangeChecks++;}
}
console.log('PAIR_ARCHIVE_BROWSER_READER',JSON.stringify({order:n,primitivityChecks:checks,graphs:m.records,halfConnected:matches.counts.match,unresolvedClassification:noClassification.counts.unknown,pagination:'passed',exactLookup:'passed',rangeChecks,unrestrictedResultRanges:unrestricted.runs.length/3,unrestrictedResultIndexBytes:unrestricted.runs.byteLength}));
