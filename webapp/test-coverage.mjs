import assert from 'node:assert/strict';
import {readFileSync,existsSync} from 'node:fs';
import {join} from 'node:path';
import {coverageModel,fullCoverageModel,coverageCSV} from './coverage-model.mjs';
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

// Exercise the actual extended snapshot, validating its complete obstacle totals
// against the source-bound compact registry, and all missing orders.
if(existsSync(join(site,'large-ordinary.json'))){
  const extra=read('large-ordinary.json').orders,registry=read('compact-catalogue/index.json');
  const f=fullCoverageModel(m,extra,registry);
  assert.equal(f.largest,Math.max(...c.orders.map(r=>r.order),...extra.map(r=>r.order)));
  assert.equal(f.published.length,c.orders.length+extra.length);
  assert.equal(f.totals.graphs,m.totals.graphs+extra.reduce((s,r)=>s+r.hosts,0));
  assert.equal(f.totals.both,m.totals.both+extra.reduce((s,r)=>s+r.both_connected,0));
  let obstacles=m.totals.obstacles,strict=m.totals.strict;
  const lines=coverageCSV(f).trimEnd().split('\n');
  assert.equal(lines.length,f.largest+1);
  for(const o of extra){
    const row=f.rows[o.order-1],p=registry.orders[o.order].auxiliary?.shared_profiles;
    assert.equal(row.graphs,o.hosts);
    if(p?.obstaclesComplete){
      assert.equal(row.status,'complete');assert.equal(row.obstacles,p.obstacleOrbits);
      obstacles+=p.obstacleOrbits;strict+=p.strictOrbits;
    }else{
      assert.equal(row.status,'ordinary-only');assert.equal(row.obstacles,undefined);
      assert.deepEqual(lines[o.order].split(',').slice(4,7),['','','']);
    }
  }
  assert.equal(f.totals.obstacles,obstacles);assert.equal(f.totals.strict,strict);
  assert.equal(f.totals.sensitive,obstacles-strict);
  const wrong=structuredClone(registry);
  delete wrong.orders[extra.at(-1).order];
  assert.throws(()=>fullCoverageModel(m,extra,wrong));
  const withProfiles=extra.find(o=>registry.orders[o.order].auxiliary?.shared_profiles?.obstaclesComplete);
  if(withProfiles){
    const wrong=structuredClone(registry);
    wrong.orders[withProfiles.order].auxiliary.shared_profiles.obstacleHosts--;
    assert.throws(()=>fullCoverageModel(m,extra,wrong));
  }
  console.log('Full coverage:',f.published.length,'orders through',f.largest,'gaps',f.gaps,'graphs',f.totals.graphs,'complete obstacle orders',f.analysed.length,'obstacle orbits',f.totals.obstacles);
}
