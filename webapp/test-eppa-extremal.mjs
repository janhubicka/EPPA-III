import fs from 'node:fs/promises';
import assert from 'node:assert/strict';
import {reportFor,validateData,extremalReport,groupedReport,complementRepresentatives,classTable,graph6For} from './eppa-numbers-model.mjs';
const d=validateData(JSON.parse(await fs.readFile(process.argv[2],'utf8')));
let e=extremalReport(reportFor(d,5,39));
assert(e.maximumExact);assert.equal(e.lower,27);assert.equal(e.proven.length,2);assert.equal(e.candidates.length,0);
e=extremalReport(reportFor(d,5,26));assert(!e.maximumExact);assert.equal(e.lower,27);assert.equal(e.candidates.length,2);
e=extremalReport(reportFor(d,6,47));
assert(!e.maximumExact);assert.equal(e.lower,40);assert.equal(e.candidates.length,14);assert.equal(e.candidates.filter(x=>x.upper===45).length,4);assert.equal(e.largestCertified,36);assert.equal(e.certified.length,8);
let fixture=extremalReport({lower:10,upper:10,rows:[{kind:'exact',lower:10,upper:10},{kind:'upper',lower:9,upper:10},{kind:'exact',lower:7,upper:7}]});
assert(fixture.maximumExact);assert.equal(fixture.proven.length,1);assert.equal(fixture.candidates.length,1);
fixture=extremalReport({lower:10,upper:null,rows:[{kind:'exact',lower:10,upper:10},{kind:'upper',lower:8,upper:9},{kind:'unresolved',lower:8,upper:null}]});
assert(!fixture.maximumExact);assert.equal(fixture.candidates.length,2);
console.log('EXTREMAL_BOUNDS_VERIFIED');

for(let n=1;n<=6;n++){
 const t=classTable(n),full=t.canon.length-1,reps=complementRepresentatives(n);
 for(const m of t.reps){
  const c=t.canon[m^full],a=graph6For(n,m),b=graph6For(n,c),r=reps.get(a);
  assert.equal(r,reps.get(b));assert([a,b].includes(r));assert.equal(reps.get(r),r);
  const pop=m=>m.toString(2).replace(/0/g,'').length;
  if(pop(m)<pop(c))assert.equal(r,a);
  if(pop(m)===pop(c))assert.equal(r,graph6For(n,Math.min(m,c)));
 }
 for(let limit=1;limit<=47;limit++){
  const complete=reportFor(d,n,limit),grouped=groupedReport(complete,n,true);
  assert.equal(grouped.total,new Set(reps.values()).size);
  assert.equal(grouped.lower,complete.lower);assert.equal(grouped.upper,complete.upper);
  assert.equal(grouped.allExact,complete.allExact);assert.equal(grouped.allCovered,complete.allCovered);
  assert.equal(groupedReport(complete,n,false),complete);
  assert(grouped.rows.every(r=>r.edges<=n*(n-1)/4&&complete.rows.includes(r)));
 }
}
let g=groupedReport(reportFor(d,5,39),5,true);
assert.equal(g.total,18);assert.equal(extremalReport(g).proven.length,1);
g=groupedReport(reportFor(d,6,47),6,true);
assert.equal(g.total,78);assert.equal(g.exact,71);assert.equal(extremalReport(g).candidates.length,7);
console.log('COMPLEMENT_CLASS_COUNTS_AND_BOUNDS_VERIFIED');
