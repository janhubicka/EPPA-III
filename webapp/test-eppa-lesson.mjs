// Independent finite verification: all ambient permutations, all partial maps
// of the selected path, original catalogue rows and the negative certificate.
import assert from 'node:assert/strict';
import {readFileSync,existsSync} from 'node:fs';
import {join} from 'node:path';
import {gunzipSync} from 'node:zlib';
import {decode,encode,induced,vertices,validGenerator} from './core.mjs';
import {examples,checked,coordinates} from './eppa-lesson-model.mjs';
const site=process.argv[2];assert(site);
function read(path){const p=join(site,path);return existsSync(p)?readFileSync(p,'utf8'):gunzipSync(readFileSync(p+'.gz')).toString('utf8');}
function permutations(B){
  const P=[],used=new Set(),all=[];
  function visit(){
    if(P.length===B.length){all.push(P.slice());return;}
    const u=P.length;
    for(const v of vertices(B))if(!used.has(v)&&P.every((w,i)=>B[u][i]===B[v][w])){
      used.add(v);P.push(v);visit();P.pop();used.delete(v);
    }
  }
  visit();return all;
}
function verifyAllPartialMaps(B,S,G){
  let count=0;
  function rec(i,D,E){
    if(i===S.length){
      assert(G.some(p=>D.every((u,j)=>p[u]===E[j])));
      count++;return;
    }
    rec(i+1,D,E);
    const u=S[i];
    for(const v of S)if(!E.includes(v)&&D.every((w,j)=>B[u][w]===B[v][E[j]]))rec(i+1,[...D,u],[...E,v]);
  }
  rec(0,[],[]);return count;
}
const c=checked('cycle'),p=checked('petersen');
const G=permutations(c.B),H=permutations(p.B);
assert.equal(G.length,10);assert.equal(H.length,120);
assert(validGenerator(c.B,c.extension));
const partialCount=verifyAllPartialMaps(c.B,c.selection,G);
assert(!H.some(g=>p.domain.every((u,i)=>g[u]===p.image[i])));
assert.deepEqual(p.source,[9]);assert.deepEqual(p.target,[]);
assert.equal(p.A.flat().filter(Boolean).length,2);
for(let u=0;u<10;u++)for(let v=0;v<10;v++){
  assert.equal(p.B[u][v],u!==v&&[...p.labels[u]].every(x=>!p.labels[v].includes(x)));
}
const setKey=S=>S.slice().sort((a,b)=>a-b).join(',');
for(const [name,e] of Object.entries(examples)){
  const B=decode(e.code),n=B.length,d=checked(name);
  const rows=read('catalogue/eppa'+String(n).padStart(2,'0')+'.jsonl').trim().split('\n').map(JSON.parse);
  const row=rows.find(r=>r.host_graph6===e.code);
  assert(row&&row.status==='complete'&&row.minimum_vertices===1);
  for(const w of row.witnesses)assert.equal(encode(induced(B,w.selected_vertices)),w.subgraph_graph6);
  const inPositiveOrbit=row.witnesses.some(w=>(name==='cycle'?G:H).some(g=>{
    const image=new Set(w.selected_vertices.map(v=>g[v]));
    return e.selection.every(v=>image.has(v));
  }));
  assert.equal(inPositiveOrbit,name==='cycle');
  const points=coordinates(d);assert.equal(new Set(points.map(q=>q.x+','+q.y)).size,n);
  assert.equal(setKey(e.selection),e.selection.join(','));
}
console.log('EPPA lesson: '+partialCount+' partial maps of the path, 10 cycle automorphisms, 120 Petersen automorphisms, exact catalogue selections verified.');
