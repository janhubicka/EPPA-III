// Deterministic population spread plus rare-action stratification.
import fs from 'node:fs/promises';
import {resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {openOrbital} from '../webapp/orbital-reader.mjs';
import {decode} from '../webapp/core.mjs';
import {pairPos} from '../webapp/orbital-recipes.mjs';
const [root,out]=process.argv.slice(2);if(!root||!out)throw Error('usage: root output');
let state=126834612;function random(){state=(Math.imul(state,1664525)+1013904223)>>>0;return state;}
function shuffled(n){let p=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){const j=random()%(i+1);[p[i],p[j]]=[p[j],p[i]];}return p;}
function inverse(p){const q=[];p.forEach((v,i)=>q[v]=i);return q;}
function emit(id,colour,p,edges){
 const n=colour.length;
 // Relabel within each colour class, preserving the faithful projected set.
 const perm=Array(n);for(const c of new Set(colour)){
  const vs=colour.map((x,i)=>x===c?i:-1).filter(i=>i>=0),q=shuffled(vs.length);vs.forEach((v,j)=>perm[v]=vs[q[j]]);
 }
 const E=edges.map(([u,v])=>[perm[u],perm[v]].sort((a,b)=>a-b)).sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
 return `${id} ${n} ${p} ${E.length} ${colour.join(' ')} ${E.flat().join(' ')}\n`;
}
const rows=[];const info=[];
for(const n of [32,34,36,38,39]){
 const reader=await openOrbital(pathToFileURL(resolve(root,'full'+n,'manifest.json')),async u=>new Response(await fs.readFile(u)));
 const first=new Map();for(const c of reader.manifest.chunks)if(!first.has(c.action))first.set(c.action,2*c.first);
 const ids=new Set();for(let i=0;i<128;i++)ids.add(Math.floor(i*(reader.manifest.records-1)/127));
 const actionIDs=[...first.keys()],selected=new Set();
 // Up to 64 actions spanning the dictionary sorted by population.
 const count=Math.min(actionIDs.length,64);
 for(let i=0;i<count;i++)selected.add(actionIDs[Math.floor(i*(actionIDs.length-1)/Math.max(1,count-1))]);
 for(const action of selected){ids.add(first.get(action));ids.add(first.get(action)+1);}
 for(const id of ids){const r=await reader.detail(id),A=decode(r.host_graph6),E=[];
  for(let j=1;j<n;j++)for(let i=0;i<j;i++)if(A[i][j])E.push([i,j]);
  rows.push(emit(`graph-${n}-${id}`,Array(n).fill(0),n,E));
 }
 let inc=0;
 for(const action of selected){const a=reader.actions[action],r=a.pairs.length,e=n*(n-1)/2;
  // The one-colour action already has a trivial canonical partition and
  // the production action-index explicitly skips this incidence graph.
  if(r===1)continue;
  const E=[];for(let j=1;j<n;j++)for(let i=0;i<j;i++){
   const k=pairPos(i,j);E.push([i,n+k],[j,n+k],[n+k,n+e+a.ids[k]]);
  }
  rows.push(emit(`incidence-${n}-${action}`,[...Array(n).fill(0),...Array(e).fill(1),...Array(r).fill(2)],n,E));inc++;
 }
 info.push({order:n,graphs:ids.size,incidence:inc,fullActions:actionIDs.length});
}
await fs.writeFile(out,rows.join(''));console.log('DEJAVU_BENCHMARK_POPULATION',JSON.stringify(info));
