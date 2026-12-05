import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import {gunzipSync} from 'node:zlib';
import path from 'node:path';
import {pathToFileURL} from 'node:url';
import {openCompact} from './compact-catalogue-reader.mjs';
import {unpackGroup,groupSize} from './compact-pairs.mjs';
const [source,archive,restored]=process.argv.slice(2);
const read=async p=>JSON.parse(await fs.readFile(p,'utf8'));
const summary=await read(path.join(source,'summary.json'));
const rows=new Map();
const files=(await fs.readdir(source)).sort();
assert.deepEqual((await fs.readdir(restored)).sort(),files);
for(const p of files){
  let a=await fs.readFile(path.join(source,p)),b=await fs.readFile(path.join(restored,p));
  if(p.endsWith('.gz')){a=gunzipSync(a);b=gunzipSync(b);
    for(const l of a.toString('utf8').trimEnd().split('\n')){const r=JSON.parse(l);assert(!rows.has(r.host_graph6));rows.set(r.host_graph6,r);}
  }
  assert(a.equals(b),'Byte-exact restore failed '+p);
}
const reader=await openCompact(pathToFileURL(path.resolve(archive,'manifest.json')),async u=>new Response(await fs.readFile(u)));
const m=reader.manifest;
assert.equal(m.schema,'eppa-compact-groups-v3');assert.equal(m.records,rows.size);
assert.equal(m.singletons,summary.self_complementary);assert.equal(m.pairRecords,m.records-m.singletons);
let i=0,seen=new Set(),crossChunk=false;
for(const c of m.chunks){
  const packed=gunzipSync(await fs.readFile(path.join(archive,c.file))).toString('utf8').trimEnd().split('\n').map(JSON.parse);
  const sizes=packed.map(([,p])=>groupSize(p));assert.equal(sizes.reduce((a,b)=>a+b,0),c.rows);
  if(new Set(sizes).size===2)crossChunk=true;
  for(const [,p] of packed)for(const r of unpackGroup(p)){
    assert(!seen.has(r.host_graph6));seen.add(r.host_graph6);
    assert.deepEqual(r,rows.get(r.host_graph6));
    assert.deepEqual(await reader.detail(i),r);
    const {facts,annotation}=await reader.detailWithFacts(i);
    assert.equal(facts.connected,r.connected);assert.equal(facts.coconnected,rows.get(r.complement_graph6).connected);
    assert.equal(annotation.status,'unavailable');
    if(i===0||i===m.records-1||i%512===0||i%512===511||r.host_graph6===r.complement_graph6){
      assert.equal(await reader.exactId(r.host_graph6),i);
      assert.deepEqual(await reader.exact(r.host_graph6),r);
    }
    i++;
  }
}
assert.equal(i,m.records);assert.equal(seen.size,rows.size);
assert(crossChunk,'Expected a chunk containing both pair and singleton groups');
const q={mode:'occupancy',querySize:null,required:1,connected:false,coconnected:false,primitive:true,imprimitive:true,nonhomogeneous:false,classMask:255,coherence:'all'};
const all=reader.searchRuns(q);assert.equal(all.total,m.records);
assert.equal(all.runs.length,3);
for(const k of [m.pairRecords-1,m.pairRecords,m.records-1])assert.deepEqual(await reader.exact((await reader.detail(k)).host_graph6),await reader.detail(k));
console.log('MIXED_ARCHIVE_EXACT',JSON.stringify({order:m.order,records:m.records,singletons:m.singletons,crossChunk,allOriginalRows:true,byteExact:true,search:true}));
