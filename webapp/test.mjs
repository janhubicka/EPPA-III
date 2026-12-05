import assert from 'node:assert/strict';
import {edgeList,decode,encode,induced,findInduced,orbitVariants,coherent,score,checkSelected,budget,validGenerator,fullGroup,familyCoherence,occupancyMinimum,complement} from './core.mjs';
import {execFileSync} from 'node:child_process';
const edge=decode('A_'),empty=decode('A?'),path=decode('BW'),triangle=decode('Bw');
assert.equal(encode(path),'BW');
assert.equal(findInduced(path,triangle),null);
assert.equal(findInduced(empty,path).length,2);
assert.equal(findInduced(edge,path).length,2);
const cyc=decode('Cl');
const rot=[1,2,3,0]; // use a valid generator chosen from native index below
const native=process.argv[2];
function indexed(s){return JSON.parse(execFileSync(native,{input:s+'\n',encoding:'utf8'}));}
for(const s of ['@','A?','A_','Bw','DUW','C?','G?zTb_']){
  const r=indexed(s);assert(r.generators.every(p=>validGenerator(decode(s),p)));
}
const C=decode('DUW'),g=indexed('DUW').generators;
assert.equal(coherent(C,[0,1,2,3,4],g,true,budget(2000,2000000)).status,'yes');
assert.equal(coherent(triangle,[0,1,2],[],true).status,'yes');
const R={status:'complete',order:2,minimum_vertices:1,generators:[[1,0]],witnesses:[{selected_vertices:[0]}]};
assert.equal(checkSelected(R,[1]).status,'yes');
assert.equal(checkSelected(R,[0,1]).status,'no');
assert.equal(orbitVariants(R.witnesses,R.generators,2).variants.length,2);
assert.equal(score(edge,[0,1],[{x:0,y:0},{x:20,y:0}]),.9/8);
// The Fano-incidence-derived 14-vertex example: verify ordinary EPPA
// independently by enumerating all partial maps of its selected C4.
const badCode='M???EVc[doJ_J_d_?',bad=decode(badCode),S=[0,1,7,8],badGens=indexed(badCode).generators;
const aut=fullGroup(bad,badGens,budget(3000,4000000));
function partial(k,p,used){
  if(k===S.length){assert(aut.some(g=>p.every(([a,b])=>g[a]===b)),'nonextendible partial automorphism');return;}
  partial(k+1,p,used);
  for(const b of S)if(!used.has(b)&&p.every(([a,c])=>bad[a][S[k]]===bad[c][b])){
    used.add(b);partial(k+1,[...p,[S[k],b]],used);used.delete(b);
  }
}
partial(0,[],new Set());
const badResult=coherent(bad,S,badGens,true,budget(8000,8000000));
assert.equal(badResult.status,'no',JSON.stringify(badResult));
assert.equal(badResult.obstruction_vertices.length,4);
console.log('Verified non-coherent C4 embedding: '+JSON.stringify(badResult));
console.log('Browser algorithms: graph6, induced search, exact coherence, orbit and score tests passed.');

assert.throws(()=>decode('A@'));
assert.equal(occupancyMinimum('1/3',25),9);
assert.equal(occupancyMinimum('0.500000000000000001',24),13);
assert.equal(occupancyMinimum('0',24),1);
assert.throws(()=>occupancyMinimum('',24));
function crown(m){return Array.from({length:2*m},(_,i)=>Array.from({length:2*m},(_,j)=>(i<m)!==(j<m)&&i%m!==j%m));}
function blowup(t){return Array.from({length:5*t},(_,i)=>Array.from({length:5*t},(_,j)=>[1,4].includes((Math.floor(i/t)-Math.floor(j/t)+5)%5)));}
for(const [A,sets] of [[crown(4),[[0,1,6,7],[0,4]]],[blowup(2),[[0,1,2,3],[0,2,4,6,8]]]]){
  for(const H of [A,complement(A)])for(const S of sets){
    assert(familyCoherence(H,S));
    const exact=coherent(H,S,indexed(encode(H)).generators,true,budget(10000,20000000),80000,false);
    assert.equal(exact.status,'yes',JSON.stringify(exact));
  }
}
assert.equal(familyCoherence(crown(4),[0,4,1]),null);
assert.equal(familyCoherence(blowup(2),[0,1,4]),null);
assert(familyCoherence(crown(12),[0,1,2,15,16,17,18,19,20,21,22,23]));
assert(familyCoherence(blowup(5),[0,1,2,3,4,5,6,7,8,9]));
console.log('Exact fractions, graph6 validation and coherent-family certificates passed.');

import {GraphEditorModel,presetGraph,addVertex,removeVertex,toggleEdge} from './graph-editor.mjs';
{
  const m=new GraphEditorModel(presetGraph('empty',3));
  assert.equal(m.graph6,'B?');
  m.toggle(0,2);assert.equal(m.graph6,'BO');
  assert.equal(m.A[0][2],true);assert.equal(m.A[2][0],true);
  m.add();assert.equal(m.A.length,4);assert.equal(m.A[3].some(Boolean),false);
  m.remove(1);assert.equal(m.A.length,3);assert.equal(m.A[0][1],true);assert.equal(m.A[1][0],true);
  const code=m.graph6;assert(m.undo());assert.equal(m.A.length,4);assert(m.redo());assert.equal(m.graph6,code);
  assert(m.undo());m.toggle(0,3);assert.equal(m.redo(),false);
  assert.throws(()=>toggleEdge(m.A,0,0));assert.throws(()=>removeVertex(presetGraph('empty',1),0));
  assert.throws(()=>addVertex(presetGraph('empty',MAX_CATALOGUE_ORDER)));assert.throws(()=>presetGraph('cycle',2));
  assert.equal(edgeList(presetGraph('cycle',5)).length,5);
  assert.equal(edgeList(presetGraph('path',5)).length,4);
  assert.equal(edgeList(presetGraph('complete',5)).length,10);
  m.replace(presetGraph('cycle',5),{reset:true});assert.equal(m.undo(),false);
  assert.deepEqual(decode(m.graph6),m.A);
}
console.log('Graph editor model: symmetric edge toggles, vertex renumbering, limits, presets and undo/redo passed.');


import {blockSystems} from './core.mjs';
// Independent small-order oracle: every subset containing 0 is tested
// against its entire orbit as a block. It does not use the join lattice.
function bruteBlocks(A,gens){
  const n=A.length,result=[];
  for(let S=3;S<(1<<n)-1;S+=2){
    const seen=new Set([S]),todo=[S];let ok=true;
    for(let i=0;i<todo.length&&ok;i++)for(const g of gens){
      let T=0;for(let v=0;v<n;v++)if(todo[i]&(1<<v))T|=1<<g[v];
      if(T!==S&&(T&S)){ok=false;break;}
      if(!seen.has(T)){seen.add(T);todo.push(T);}
    }
    if(ok)result.push(S);
  }
  return result.sort((a,b)=>a-b);
}
const zeroMasks=systems=>systems.map(B=>B[0].reduce((a,v)=>a|(1<<v),0)).sort((a,b)=>a-b);
for(const A of [presetGraph('cycle',5),presetGraph('cycle',6),presetGraph('cycle',8),presetGraph('cycle',12),crown(4),blowup(2),presetGraph('complete',6)]){
  const gens=indexed(encode(A)).generators;
  assert.deepEqual(zeroMasks(blockSystems(A,gens)),bruteBlocks(A,gens));
  assert.deepEqual(blockSystems(A,gens),blockSystems(complement(A),gens));
}
// A regular elementary abelian action: some four-element blocks are
// joins of two principal pair partitions, not principal themselves.
const regular=presetGraph('empty',8),translations=[1,2,4].map(a=>Array.from({length:8},(_,i)=>i^a));
const regularSystems=blockSystems(regular,translations);
assert.equal(regularSystems.length,14);
assert.equal(regularSystems.filter(b=>b[0].length===4).length,7);
assert.deepEqual(zeroMasks(regularSystems),bruteBlocks(regular,translations));
const crown22=crown(11),crownSystems=blockSystems(crown22,indexed(encode(crown22)).generators);
assert.deepEqual(crownSystems.map(B=>B[0].length),[2,11]);
assert.throws(()=>blockSystems(presetGraph('cycle',5),[]));
assert.throws(()=>blockSystems(presetGraph('cycle',5),[[0,0,2,3,4]]));
assert.deepEqual(blockSystems(presetGraph('empty',1),[]),[]);
console.log('All invariant block systems: independent subset oracle, join-only systems, complement invariance, crown and validation passed.');

// Regressions at order 30 and at the current supported query boundary.
import {mask,fromMask,imageMask,MAX_CATALOGUE_ORDER} from './core.mjs';
const G30=presetGraph('cycle',30),rotation30=Array.from({length:30},(_,i)=>(i+1)%30);
assert.equal(MAX_CATALOGUE_ORDER,47);
assert.equal(addVertex(presetGraph('empty',MAX_CATALOGUE_ORDER-1)).length,MAX_CATALOGUE_ORDER);
assert.deepEqual(decode(encode(presetGraph('cycle',MAX_CATALOGUE_ORDER))),presetGraph('cycle',MAX_CATALOGUE_ORDER));
assert.equal(mask(Array.from({length:MAX_CATALOGUE_ORDER},(_,i)=>i)),(1n<<BigInt(MAX_CATALOGUE_ORDER))-1n);
assert.deepEqual(decode(encode(G30)),G30);
assert.deepEqual(fromMask(mask([0,26,29]),30),[0,26,29]);
assert.deepEqual(fromMask(imageMask(mask([0,26,29]),rotation30),30),[0,1,27]);
assert.equal(mask(Array.from({length:30},(_,i)=>i)),1073741823n);
assert.equal(occupancyMinimum('1/2',30),15);
assert.equal(addVertex(presetGraph('empty',29)).length,30);
assert(blockSystems(G30,indexed(encode(G30)).generators).length>0);
console.log('Order-30 graph6, bitmask, editor and block-system checks passed.');

import {classificationGroups,CLASSIFICATION_GROUPS,orderRanges} from './core.mjs';
assert.deepEqual(classificationGroups(undefined),['other']);
assert.deepEqual(classificationGroups(null),['unknown']);
assert.deepEqual(classificationGroups({status:'complete',outer_cases:[]}),['other']);
assert.deepEqual(classificationGroups({status:'timeout',outer_cases:[]}),['unknown']);
assert.deepEqual(classificationGroups({status:'complete',outer_cases:['Complement orientation of [Case 3(b): generalised clique cover]','Case 3(c) outer form: matching','Case 4(k): Schlaefli','Case 4(i): Clebsch']}),['3b','3c','4']);
assert.deepEqual(classificationGroups({status:'error',outer_cases:['Case 2: triangular graph']}),['2','unknown']);
assert.deepEqual(classificationGroups({status:'complete',outer_cases:['unexpected label']}),['unknown']);
assert.deepEqual(CLASSIFICATION_GROUPS,['1','2','3a','3b','3c','4','other','unknown']);
assert.equal(orderRanges([...Array.from({length:31},(_,i)=>i+1),33,35,37]),'1–31, 33, 35, 37');
const G37=presetGraph('cycle',37),rot37=Array.from({length:37},(_,i)=>(i+1)%37);
assert.deepEqual(decode(encode(G37)),G37);
assert.deepEqual(fromMask(mask([0,30,31,32,36]),37),[0,30,31,32,36]);
assert.deepEqual(fromMask(imageMask(mask([0,31,32,36]),rot37),37),[0,1,32,33]);
assert.equal(mask(Array.from({length:37},(_,i)=>i)),(1n<<37n)-1n);
assert.equal(addVertex(presetGraph('empty',36)).length,37);
const H37={status:'complete',order:37,minimum_vertices:1,generators:[rot37],witnesses:[{selected_vertices:[0,36]}]};
assert.equal(checkSelected(H37,[31,32]).status,'yes');
assert.equal(checkSelected(H37,[0,32]).status,'no');
assert.equal(orbitVariants(H37.witnesses,H37.generators,37).variants.length,37);
assert.equal(coherent(G37,[0,36],indexed(encode(G37)).generators,true,budget(2000,2000000)).status,'yes');
console.log('Wide masks, sparse-order coverage and classification groups passed.');
