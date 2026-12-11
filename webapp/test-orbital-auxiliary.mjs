import assert from 'node:assert/strict';
import {count,mask,fromMask,imageMask,decode,encode,induced,findInduced,budget} from './core.mjs';
import {createAction,identity,canonicalSelection,graphFromMask,regularMaxima,prepareTemplates,witnesses,lex} from './orbital-recipes.mjs';
import {intrinsicTemplates} from './orbital-intrinsic.mjs';
import {actionMasks,selectionPatterns,actionPatternMap,recipeTypes,matchRecipe} from './orbital-reverse.mjs';
import {downwardProfile,AuxiliaryBudget} from './orbital-auxiliary.mjs';
const cyclic=n=>[identity(n).map(i=>(i+1)%n)];
const dihedral=n=>[...cyclic(n),identity(n).map(i=>(n-i)%n)];
let checked=0;
for(const [n,gens] of [[5,cyclic(5)],[6,cyclic(6)],[7,dihedral(7)],[8,dihedral(8)]]){
  const a=createAction(n,gens);
  if(a.mode===1){a.templates=intrinsicTemplates(a).masks;a.prepared=prepareTemplates(a,a.templates);}
  const types=[],ids=new Map(),type=g=>{if(!ids.has(g)){ids.set(g,types.length);types.push(g);}return ids.get(g);};
  const patterns=actionPatternMap(actionMasks(a).map(S=>{
    const p=selectionPatterns(a,S);return {...p,types:p.codes.map(g=>g===null?null:type(g))};
  }));
  for(let m=0n;m<(1n<<BigInt(a.pairs.length));m++){
    const ws=witnesses(a,m),profile=downwardProfile(n,ws,xs=>xs.map(S=>canonicalSelection(a,S)));
    const all=Array.from({length:1<<n},(_,i)=>BigInt(i));
    const positives=all.filter(S=>ws.some(W=>a.all.some(g=>(imageMask(W,g)&S)===S)));
    const good=new Set(positives);
    const negatives=all.filter(S=>!good.has(S)&&fromMask(S,n).every(v=>good.has(S^(1n<<BigInt(v)))));
    const orbitSet=xs=>[...new Set(xs.map(S=>canonicalSelection(a,S)))].sort(lex);
    assert.deepEqual(orbitSet(profile.positive),orbitSet(positives));
    assert.deepEqual(orbitSet(profile.obstacles),orbitSet(negatives));
    for(const c of [false,true]){
      const A=decode(graphFromMask(a,m,c)),codes=ws.map(S=>encode(induced(A,fromMask(S,n))));
      assert.deepEqual(recipeTypes(a,m,0,patterns,c).map(i=>types[i]),codes);
      for(const query of ['@','A?','A_','B?','Bw']){
        const Q=decode(query);
        const matched=new Set(types.flatMap((g,i)=>findInduced(Q,decode(g),budget(1000,1e6))?[i]:[]));
        assert.equal(matchRecipe(a,m,0,patterns,matched,c),codes.some(g=>!!findInduced(Q,decode(g),budget(1000,1e6))));
      }
    }
    checked++;
  }
  assert.throws(()=>downwardProfile(n,[1n],xs=>xs,{maxQueries:1}),AuxiliaryBudget);
}
console.log('AUXILIARY_REVERSE_AND_DUAL_FIXTURES_VERIFIED',checked);
