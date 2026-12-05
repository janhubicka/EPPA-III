import assert from 'node:assert/strict';
import {fromMask,mask,imageMask} from './core.mjs';
import {createAction,graphFromMask,canonicalSelection,identity,sortedUnique,prepareTemplates,witnesses,bit,pairPos,lex} from './orbital-recipes.mjs';
import {intrinsicTemplates,IntrinsicBudget} from './orbital-intrinsic.mjs';
// Independent graph-relative brute force. No orbital-colour restrictions
// or intrinsic solver used in this oracle.
function exhaustive(a,m){
  const n=a.n,H=graphFromMask(a,m),edge=(u,v)=>{
    if(u===v)return false;if(u>v)[u,v]=[v,u];
    const k=v*(v-1)/2+u;return Boolean((H.charCodeAt(1+Math.floor(k/6))-63)>>(5-k%6)&1);
  };
  function good(S){
    const v=fromMask(S,n),D=[],R=[];
    function visit(i,used){
      if(i===v.length)return true;
      if(!visit(i+1,used))return false;
      for(const y of v)if(!used.has(y)&&D.every((x,j)=>edge(x,v[i])===edge(R[j],y))){
        D.push(v[i]);R.push(y);used.add(y);
        if(!a.all.some(p=>D.every((x,j)=>p[x]===R[j]))||!visit(i+1,used))return false;
        used.delete(y);D.pop();R.pop();
      }
      return true;
    }
    return visit(0,new Set());
  }
  const positive=new Set();
  for(let S=1n;S<(1n<<BigInt(n));S++)if(good(S))positive.add(S);
  const maxima=[...positive].filter(S=>!identity(n).some(v=>!(S&(1n<<BigInt(v)))&&positive.has(S|(1n<<BigInt(v)))));
  return sortedUnique(maxima.map(S=>a.all.reduce((min,g)=>{const t=imageMask(S,g);return t<min?t:min;},S)));
}
const cyclic=n=>[identity(n).map(i=>(i+1)%n)];
const dihedral=n=>[...cyclic(n),identity(n).map(i=>(n-i)%n)];
const S4=[[1,0,2,3],[1,2,3,0]],A4=[[1,2,0,3],[1,0,3,2]];
const rectangular=[[2,3,4,5,0,1],[2,3,0,1,4,5],[1,0,3,2,5,4]];
let comparisons=0;
for(const [n,gs] of [[5,cyclic(5)],[6,cyclic(6)],[7,cyclic(7)],[5,dihedral(5)],[6,dihedral(6)],[7,dihedral(7)],[8,dihedral(8)],[4,S4],[4,A4],[6,rectangular],[5,[...cyclic(5),identity(5).map(i=>2*i%5)]]]){
  const a=createAction(n,gs,1),t=intrinsicTemplates(a);
  a.templates=t.masks;a.prepared=prepareTemplates(a,t.masks);
  for(let m=0n;m<(1n<<BigInt(a.pairs.length));m++){
    assert.deepEqual(witnesses(a,m),exhaustive(a,m),JSON.stringify({n,group:a.all.length,m:m.toString(16)}));
    comparisons++;
  }
  console.log('INTRINSIC_ACTION',JSON.stringify({order:n,group:a.all.length,orbitals:a.pairs.length,templates:t.masks.length,positiveOrbits:t.positiveOrbits,steps:t.steps}));
}
const a=createAction(8,dihedral(8),1);
assert.throws(()=>intrinsicTemplates(a,{maxSteps:1}),IntrinsicBudget);
console.log('INTRINSIC_EXHAUSTIVE_VERIFIED',comparisons);
