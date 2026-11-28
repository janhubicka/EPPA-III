import assert from 'node:assert/strict';
import {decode,encode,induced,findInduced,orbitVariants,coherent,score,checkSelected,budget,validGenerator,fullGroup,familyCoherence,occupancyMinimum,complement} from './core.mjs';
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
