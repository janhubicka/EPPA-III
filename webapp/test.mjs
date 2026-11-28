import assert from 'node:assert/strict';
import {decode,encode,induced,findInduced,orbitVariants,coherent,score,checkSelected,budget,validGenerator} from './core.mjs';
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
console.log('Browser algorithms: graph6, induced search, exact coherence, orbit and score tests passed.');
