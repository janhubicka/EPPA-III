import assert from 'node:assert/strict';
import fs from 'node:fs';
import {createHash} from 'node:crypto';
import {join,dirname} from 'node:path';
import {fileURLToPath} from 'node:url';
import {decode,edgeList,validGenerator,induced} from './core.mjs';
import {PaperLayouts,graphLayout} from './layouts.mjs';
const site=process.argv[2],root=dirname(dirname(fileURLToPath(import.meta.url)));
const data=JSON.parse(fs.readFileSync(join(site,'paper-layouts.json'),'utf8'));
assert.equal(data.schema,'eppa-paper-layouts-v1');
assert(data.models.length>=34);
assert(Object.keys(data.records).length>=24);
const registry=new PaperLayouts(data);
for(const m of data.models){
  assert.equal(createHash('sha256').update(fs.readFileSync(join(root,m.source))).digest('hex'),m.source_sha256);
  const Q=decode(m.code);
  assert.equal(m.coords.length,Q.length);
  assert.equal(new Set(m.coords.map(p=>p.join(','))).size,Q.length);
  assert(m.coords.every(p=>p.length===2&&p.every(Number.isFinite)));
}
for(const [code,row] of Object.entries(data.records)){
  const H=decode(code),m=data.models[row.model],Q=decode(m.code);
  for(const P of [row.map,...Object.values(row.pair_maps).map(r=>r.map)]){
    assert.equal(P.length,H.length);
    assert.equal(new Set(P).size,H.length);
    assert(Q.every((r,u)=>r.every((v,w)=>v===H[P[u]][P[w]])));
    assert(registry.transported(m,H,P));
  }
  const info=registry.lookup(code,H);
  assert(info&&info.method.startsWith('Manuscript layout'));
  const points=graphLayout(H,'auto',{template:info.coords}).points;
  assert.equal(points.length,H.length);
  assert.equal(new Set(points.map(p=>p.x.toFixed(5)+','+p.y.toFixed(5))).size,H.length);
}
const gallery=JSON.parse(fs.readFileSync(join(root,'webapp/classification-gallery-examples.json'),'utf8'));
const required=['1-cycle','1-rook','3a-taylor',...Array.from('abcdefghijk',x=>'4'+x)];
for(const e of gallery.filter(e=>required.includes(e.id))){
  const row=data.records[e.code],H=decode(e.code);
  assert(row&&row.pair_maps[e.selection.join(',')],e.id);
  const info=registry.lookup(e.code,H,e.selection);
  assert(info?.coords.length===H.length,e.id);
  if(e.id==='4k'||e.id==='4h')assert(info.adaptation,e.id);
  if(['3a-taylor','4b','4c','4d','4e','4f','4j'].includes(e.id)){
    assert.equal(row.pair_maps[e.selection.join(',')].alignment,'marked source',e.id);
  }
}
console.log('Manuscript layout overlay: original source hashes, all adjacency maps, 19-example registry and marked-layer transports verified.');
