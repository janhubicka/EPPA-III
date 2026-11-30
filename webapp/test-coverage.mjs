import assert from 'node:assert/strict';
import {readFileSync,existsSync} from 'node:fs';
import {join} from 'node:path';
import {coverageModel,coverageCSV} from './coverage-model.mjs';
const site=process.argv[2];assert(site);
const read=p=>JSON.parse(readFileSync(join(site,p),'utf8'));
const c=read('catalogue/index.json'),a=read('analysis/index.json');
const m=coverageModel(c,a);
assert.equal(m.totals.graphs,c.orders.reduce((s,r)=>s+r.hosts,0));
assert.equal(m.totals.both,a.orders.reduce((s,r)=>s+r.both_connected,0));
assert.equal(m.totals.obstacles,a.orders.reduce((s,r)=>s+r.obstacle_orbits,0));
assert.equal(m.totals.strict,a.orders.reduce((s,r)=>s+r.strict_orbits,0));
assert.equal(m.totals.sensitive,m.totals.obstacles-m.totals.strict);
assert.deepEqual(m.gaps,c.missing_orders??[]);
assert.equal(m.prefix,c.complete_through??m.largest);
assert.equal(m.rows.length,m.largest);
const csv=coverageCSV(m).trimEnd().split('\n');
assert.equal(csv.length,m.largest+1);
for(const r of m.rows){
 const row=csv[r.order].split(',');
 assert.equal(row.length,8);
 assert.equal(+row[0],r.order);
 if(r.graphs===undefined){assert.equal(row[1],'unpublished');assert(row.slice(2).every(v=>v===''));}
 else assert.deepEqual(row,[r.order,'complete',r.graphs,r.both,r.obstacles,r.strict,r.sensitive,r.sha256].map(String));
}
for(const mutate of [
 (c,a)=>a.orders.pop(),
 (c,a)=>a.orders[0].hosts++,
 (c,a)=>a.orders[0].strict_orbits=a.orders[0].obstacle_orbits+1,
 (c,a)=>c.orders[0].statuses={complete:0},
 (c,a)=>c.orders[0].min_vertices=[2],
 (c,a)=>c.missing_orders=[1],
 (c,a)=>c.orders[0].sha256='invalid',
 (c,a)=>c.complete=false,
 (c,a)=>c.complete_through=0
]){
 const C=structuredClone(c),A=structuredClone(a);mutate(C,A);assert.throws(()=>coverageModel(C,A));
}
// Also exercise original unexpanded snapshots and a synthetic future gap.
const C={schema:c.schema,complete:true,orders:c.orders.slice(0,2)},A={schema:a.schema,orders:a.orders.slice(0,2)};
assert.equal(coverageModel(C,A).prefix,2);
C.orders=[c.orders[0],c.orders[2]];A.orders=[a.orders[0],a.orders[2]];C.missing_orders=[2];C.complete_through=1;
assert.deepEqual(coverageModel(C,A).gaps,[2]);
for(const f of ['coverage.html','coverage.mjs','coverage-model.mjs'])assert(existsSync(join(site,f)),f);
console.log('Coverage model: exact manifest totals, explicit gaps, CSV and rejection of inconsistent metadata passed.');
