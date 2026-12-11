import assert from 'node:assert/strict';
import {closeAction,createAction,graphFromMask,identity,witnesses,prepareTemplates} from '../webapp/orbital-recipes.mjs';
import {intrinsicTemplates} from '../webapp/orbital-intrinsic.mjs';
import {mask,decode,encode,fromMask,coherent,budget} from '../webapp/core.mjs';
import {certifySmallActionCoherence} from '../webapp/coherence-action-certificate.mjs';
import {makeActionCoherence} from './action-coherence-cache.mjs';
const failNative=()=>{throw Error('Unexpected native marked orbit call');};
const n=6,g=[[1,2,3,0,5,4]],a={n,gs:g,all:closeAction(n,g),mode:1,pairs:[0,1],cache:new Map()};
const A=Array.from({length:n},()=>Array(n).fill(false));const edge=(i,j)=>A[i][j]=A[j][i]=true;
for(let i=0;i<4;i++){edge(i,(i+1)%4);edge(i,4+i%2);}
assert.equal(certifySmallActionCoherence(a),null);
const solver=makeActionCoherence(a,failNative,{gapBudget:0});
const bad=mask([4,5]),good=mask([0]),asserted=solver.lookup([bad,good],()=>({A,code:encode(A)}));
assert.deepEqual(asserted,[{status:'no',complete:true},{status:'yes',complete:true}]);
assert.deepEqual(solver.lookup([bad,good],()=>{throw Error('Cache miss');}),asserted);
let tested=0;
for(const n of [5,6,7,8,9,10]){
 const a=createAction(n,[identity(n).map(i=>(i+1)%n),identity(n).map(i=>(n-i)%n)]);assert(certifySmallActionCoherence(a));
 a.templates=intrinsicTemplates(a).masks;a.prepared=prepareTemplates(a,a.templates);
 const solver=makeActionCoherence(a,failNative);
 for(let m=0n;m<(1n<<BigInt(a.pairs.length));m++){
  const code=graphFromMask(a,m),A=decode(code),ws=witnesses(a,m),out=solver.lookup(ws,()=>({A,code}));
  assert(out.every(x=>x.status==='yes'&&x.complete));
  for(const S of ws){const r=coherent(A,fromMask(S,n),a.gs,true,budget(200,2000000),1000,false);assert.notEqual(r.status,'no');tested++;}
 }
}
console.log('ACTION_COHERENCE_CACHE_VERIFIED',tested);
