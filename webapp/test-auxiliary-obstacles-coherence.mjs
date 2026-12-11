import assert from 'node:assert/strict';
import {createAction,identity,graphFromMask,canonicalSelection,witnesses,prepareTemplates} from './orbital-recipes.mjs';
import {intrinsicTemplates} from './orbital-intrinsic.mjs';
import {downwardProfile} from './orbital-auxiliary.mjs';
import {selectionPattern,strictCounter,reconstructObstacles} from './auxiliary-obstacle-patterns.mjs';
import {gapRestrictions,sharedCoherence} from '../scripts/shared_coherence.mjs';
import {decode,encode,induced,mask,fromMask,count,coherent,budget} from './core.mjs';
function canonical(g){
  const A=decode(g),n=A.length;
  let best=null;
  function visit(p,unused){
    if(!unused.length){const c=encode(induced(A,p));if(best===null||c<best)best=c;return;}
    for(const v of unused)visit([...p,v],unused.filter(w=>v!==w));
  }
  visit([],identity(n));return best;
}
let comparisons=0;
const cyclic=n=>[identity(n).map(i=>(i+1)%n)];
const dihedral=n=>[...cyclic(n),identity(n).map(i=>(n-i)%n)];
for(const [n,gens] of [[5,cyclic(5)],[6,cyclic(6)],[5,dihedral(5)],[6,dihedral(6)]]){
  const a=createAction(n,gens);
  if(a.mode===1){a.templates=intrinsicTemplates(a).masks;a.prepared=prepareTemplates(a,a.templates);}
  const typeIds=new Map(),types=[],memo=new Map();
  function type(g){
    if(!memo.has(g))memo.set(g,canonical(g));
    const c=memo.get(g);if(!typeIds.has(c)){typeIds.set(c,types.length);types.push(c);}
    return typeIds.get(c);
  }
  for(let m=0n;m<(1n<<BigInt(a.pairs.length));m++){
    const ws=witnesses(a,m),q=downwardProfile(n,ws,xs=>xs.map(S=>canonicalSelection(a,S)));
    const pack=(xs,good)=>xs.map(S=>{const p=selectionPattern(a,S,good);return {...p,types:p.codes.map(g=>g===null?null:type(g))};});
    const p={positive:pack(q.positive.filter(S=>S),true),obstacles:pack(q.obstacles,false)};
    const f=strictCounter(p);
    for(const comp of [false,true]){
      const actual=comp?m^((1n<<BigInt(a.pairs.length))-1n):m,A=decode(graphFromMask(a,m,comp));
      const code=S=>encode(induced(A,fromMask(S,n)));
      const good=new Set(q.positive.filter(S=>S).map(S=>type(code(S))));
      const expected=q.obstacles.filter(S=>!good.has(type(code(S)))).length;
      assert.equal(f(actual),expected);
      const rs=reconstructObstacles(p,actual,types);
      assert.equal(rs.filter(x=>x.strict).length,expected);
      for(const o of rs){
        const S=BigInt('0x'+o.mask);assert.equal(o.canonical_graph6,canonical(code(S)));
        if(!o.strict)assert.equal(canonical(code(BigInt('0x'+o.positive_mask))),o.canonical_graph6);
      }
      const coh=sharedCoherence(a,A,q,new Map(),{gap:false});
      // The synthetic action may be a proper subgroup of Aut(H).
      // Avoid family shortcuts here when the graph is not a full action
      // example; splitting itself is checked by the GAP regression below.
      assert.equal(coh.status.length,q.positive.length);
      comparisons++;
    }
  }
}
// The quotient on the last two points of a C4 action is C2, but all
// lifts of its nonidentity element have order four. The faithful
// restriction on the first four points splits trivially.
const a={n:6,gs:[[1,2,3,0,5,4]]};
const bad=mask([4,5]),good=mask([0,1,2,3]),one=mask([0]);
const r=gapRestrictions(a,[bad,good,one],20000);
assert.equal(r.get(bad),'no');assert.equal(r.get(good),'yes');assert.equal(r.get(one),'yes');
console.log('AUXILIARY_PATTERNS_AND_GAP_VERIFIED',comparisons);
