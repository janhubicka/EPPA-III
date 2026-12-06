import assert from 'node:assert/strict';
import {classTable,CLASS_COUNTS,edges,smallMask,twinClasses,visitSubsets,graph6For,coverage,statusFor,reportFor,validateData} from './eppa-numbers-model.mjs';
const tables=Array.from({length:6},(_,i)=>classTable(i+1));
assert.deepEqual(tables.map(t=>t.reps.length),CLASS_COUNTS.slice(1));
function matrix(n,m){const A=Array.from({length:n},()=>Array(n).fill(0));edges(n).forEach(([i,j],k)=>{A[i][j]=A[j][i]=(m>>>k)&1;});return A;}
for(let n=1;n<=5;n++)for(let m=0;m<(1<<(n*(n-1)/2));m++){
 const A=matrix(n,m),groups=twinClasses(A);
 for(let k=1;k<=n;k++){
  const t=tables[k-1],brute=new Set(),reduced=new Set();
  for(let s=0;s<1<<n;s++){const v=Array.from({length:n},(_,i)=>i).filter(i=>s>>i&1);if(v.length===k)brute.add(t.canon[smallMask(A,v)]);}
  visitSubsets(groups,k,v=>{reduced.add(t.canon[smallMask(A,v)]);return false;});
  assert.deepEqual(reduced,brute);
 }
}
const d={publishedOrders:[...Array.from({length:39},(_,i)=>i+1),41,43],scannedOrders:[...Array.from({length:39},(_,i)=>({order:i+1})),{order:41},{order:43}]};
const r={n:6,witness:{order:41,host:'fixture',vertices:[0,1,2,3,4,5]}};
assert.equal(statusFor(d,r,39).kind,'unresolved');assert.equal(statusFor(d,r,39).lower,40);
assert.deepEqual(statusFor(d,r,43),{kind:'upper',lower:40,upper:41,witness:r.witness});
assert.equal(statusFor(d,{...r,witness:{...r.witness,order:27}},43).kind,'exact');
assert.equal(statusFor(d,{...r,witness:null},43).lower,40);
assert.deepEqual(coverage(d,6,43).gaps,[40,42]);
console.log('EXACT_SMALL_GRAPH_CLASS_ENUMERATION_AND_COVERAGE_TESTS_PASSED');
