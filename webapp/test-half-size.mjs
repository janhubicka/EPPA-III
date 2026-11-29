// Verify both educational examples against the existing census and
// independently enumerate the partial automorphisms and the orbital bound.
import assert from 'node:assert/strict';
import {readFileSync,existsSync} from 'node:fs';
import {join} from 'node:path';
import {gunzipSync} from 'node:zlib';
import {decode,induced,encode,validGenerator,classificationGroups} from './core.mjs';
import {checkedCycle,matchingExperiment,dihedral} from './half-size-model.mjs';
const site=process.argv[2];assert(site);
function read(path){const p=join(site,path);return existsSync(p)?readFileSync(p,'utf8'):gunzipSync(readFileSync(p+'.gz')).toString('utf8');}
for(const [name,size] of [['third',3],['quarter',2]]){
  const e=checkedCycle(name),H=e.H,S=e.selection,n=H.length,group=dihedral(e.cycle);
  assert.equal(S.length,size);assert.equal(n,size*(name==='third'?3:4));
  assert.equal(group.length,2*n);assert(group.every(p=>validGenerator(H,p)));
  let count=0;
  function visit(i,D,E){
    if(i===S.length){
      assert(group.some(g=>D.every((u,j)=>g[u]===E[j])));
      count++;return;
    }
    visit(i+1,D,E);
    for(const v of S)if(!E.includes(v))visit(i+1,[...D,S[i]],[...E,v]);
  }
  visit(0,[],[]);
  assert.equal(count,size===3?34:7);
  const rows=read('catalogue/eppa'+String(n).padStart(2,'0')+'.jsonl').trim().split('\n').map(JSON.parse);
  const row=rows.find(r=>r.host_graph6===e.code);
  assert(row&&row.status==='complete'&&row.minimum_vertices===1);
  assert(row.witnesses.some(w=>w.selected_vertices.join(',')===S.join(',')&&w.subgraph_graph6===encode(induced(H,S))));
  const cases=JSON.parse(read('cases/cases'+String(n).padStart(2,'0')+'.json'));
  assert.deepEqual(classificationGroups(cases[e.code]),['other']);
  console.log('HALF_SIZE_EXAMPLE',name,e.code,S,'verified partial maps',count);
}
// The selected subsets in the interactive experiment attain the lower
// bound; check all 256 possible subsets independently.
const {H,pairs,cycle}=matchingExperiment(4);
const group=dihedral(cycle),key=([u,v])=>[u,v].sort((a,b)=>a-b).join(',');
const relation=new Set(pairs.map(key));
assert.equal(relation.size,4);
assert(pairs.every(([u,v])=>u!==v&&!H[u][v]));
for(const g of group)assert.deepEqual(new Set(pairs.map(([u,v])=>key([g[u],g[v]]))),relation);
for(let m=0;m<1<<H.length;m++){
  const S=new Set(Array.from({length:H.length},(_,v)=>v).filter(v=>m&(1<<v)));
  const internal=pairs.filter(([u,v])=>S.has(u)&&S.has(v)).length;
  assert(internal>=Math.max(0,S.size-4));
}
for(let k=1;k<=8;k++){
  const d=matchingExperiment(k);
  assert.equal(d.internal,Math.max(0,k-4));
  assert.equal(d.crossing,Math.min(k,8-k));
  assert.equal(2*d.internal+d.crossing,k);
}
console.log('HALF_SIZE_ORBITAL_BOUND verified every subset of C8, exact antipodal orbital and all slider states.');
