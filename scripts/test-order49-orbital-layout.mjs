#!/usr/bin/env node
// Regression for the order-49 publication layout.  It consumes the exact
// odd-order sample made by test-order49-odd-regression.py and proves that
// proper complement pairs contribute two records while self-complementary
// groups contribute one.  No census solver, release or Pages writer is used.
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import path from 'node:path';
import {gunzipSync,gzipSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {encodeGroupKinds,decodeGroupLayout} from '../webapp/orbital-record-layout.mjs';

const [sample,out]=process.argv.slice(2);assert(sample&&out);
const sha=b=>createHash('sha256').update(b).digest('hex');
const raw=gunzipSync(await fs.readFile(sample));
const rows=raw.toString('utf8').trimEnd().split('\n').map(JSON.parse);
assert.equal(rows.length,6);assert(rows.every(r=>r.order===49&&r.status==='complete'));
const groups=[];
for(const row of rows){let g=groups.find(x=>x.key===row.computed_from);if(!g){g={key:row.computed_from,rows:[]};groups.push(g);}g.rows.push(row);}
assert.deepEqual(groups.map(g=>g.rows.length),[2,2,1,1]);
for(const g of groups){
  assert(g.rows.every(r=>r.computed_from===g.key));
  assert.equal(new Set(g.rows.map(r=>r.canonical_graph6)).size,g.rows.length);
  if(g.rows.length===2){
    assert.deepEqual(g.rows.map(r=>r.complement_transport),[false,true]);
    assert.equal(g.rows[0].host_graph6,g.rows[1].complement_graph6);
    assert.equal(g.rows[1].host_graph6,g.rows[0].complement_graph6);
  }else{
    assert.equal(g.rows[0].complement_transport,false);
    // Production odd-order records preserve the exact source counterpart.
    // A singleton therefore points to its own literal source label.
    assert.equal(g.rows[0].complement_graph6,g.rows[0].host_graph6);
    assert(g.rows[0].canonical_graph6);
  }
}
const kinds=encodeGroupKinds(groups.map(g=>g.rows.length));
const layout=decodeGroupLayout(kinds,groups.length,rows.length);
assert.equal(layout.singletons,2);assert.deepEqual([...layout.first],[0,2,4,5,6]);
for(let g=0;g<groups.length;g++){
  const n=groups[g].rows.length;assert.equal(layout.size(g),n);
  assert.equal(layout.recordId(g,false),layout.first[g]);
  assert.equal(layout.recordId(g,true),n===1?null:layout.first[g]+1);
}
for(let id=0;id<rows.length;id++){
  const p=layout.locate(id);assert.equal(groups[p.group].rows[p.orientation],rows[id]);
}
// The compact browse stream has one five-byte fact tuple per actual record,
// not two tuples per work unit.
const browse=new Uint8Array(5*rows.length);
rows.forEach((r,id)=>{
  const degree=2*r.edges/49;assert(Number.isInteger(degree)&&degree>=0&&degree<49);
  browse.set([r.minimum_vertices,1,1|(r.connected?2:0),128,degree],5*id);
});
await fs.mkdir(out,{recursive:true});
const emit=async(name,bytes)=>{const packed=gzipSync(bytes,{level:9,mtime:0}),file=path.join(out,name);await fs.writeFile(file,packed);return {file:name,bytes:bytes.length,packedBytes:packed.length,sha256:sha(bytes),packedSha256:sha(packed)};};
const groupKinds=await emit('group-kinds.bin.gz',kinds),search=await emit('search.bin.gz',browse);
const manifest={schema:'eppa-orbital-record-layout-v2',order:49,scope:'sample-semantic',records:rows.length,groups:groups.length,singletons:layout.singletons,groupKinds,search,sourceSampleSha256:sha(raw)};
await fs.writeFile(path.join(out,'manifest.json'),JSON.stringify(manifest,null,2)+'\n');
// Independent decode from the emitted packed bytes.
const decodedKinds=gunzipSync(await fs.readFile(path.join(out,groupKinds.file)));
const decoded=decodeGroupLayout(decodedKinds,manifest.groups,manifest.records);
assert.equal(decoded.singletons,manifest.singletons);
assert.deepEqual([...gunzipSync(await fs.readFile(path.join(out,search.file)))],[...browse]);
const summary={schema:'eppa-order49-orbital-layout-regression-v1',records:rows.length,groups:groups.length,singletons:layout.singletons,properPairs:groups.length-layout.singletons,offsets:[...layout.first],groupKindsSha256:groupKinds.sha256,searchSha256:search.sha256,sourceSampleSha256:sha(raw),v1TwoRecordsPerGroupRejected:rows.length!==2*groups.length,exactPackedLayoutRestore:true};
await fs.writeFile(path.join(out,'summary.json'),JSON.stringify(summary,null,2)+'\n');
console.log(JSON.stringify(summary));
