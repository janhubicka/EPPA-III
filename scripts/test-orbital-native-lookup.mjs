// End-to-end check: start only with arbitrary labelled graph6; no original
// automorphism generators or original source archive are passed to lookup.
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import {pathToFileURL} from 'node:url';
import {resolve} from 'node:path';
import {openOrbital} from '../webapp/orbital-reader.mjs';
import {lookupGraph6} from '../webapp/orbital-lookup.mjs';
import {relabel} from '../webapp/compact-pairs.mjs';
import {nativeBackend} from './orbital-native-backend.mjs';
const [root,graphIndex,actionIndex]=process.argv.slice(2);
assert(root&&graphIndex&&actionIndex,'Usage: test-orbital-native-lookup.mjs archive graph-index action-index');
const reader=await openOrbital(pathToFileURL(resolve(root,'manifest.json')),async url=>new Response(await fs.readFile(url)));
const backend=nativeBackend(graphIndex,actionIndex),m=reader.manifest,n=m.order;
// Every action, both complementary orientations, plus a deterministic
// spread through the full order. The exceptional actions are not skipped.
const ids=new Set();
const seen=new Set();for(const c of m.chunks)if(!seen.has(c.action)){seen.add(c.action);ids.add(2*c.first);ids.add(2*c.first+1);}
for(let i=0;i<128;i++)ids.add(Math.floor(i*(m.records-1)/127));
let state=123456789;function random(){state=(Math.imul(state,1664525)+1013904223)>>>0;return state;}
let max=0;
for(const id of ids){
  const r=await reader.detail(id),p=Array.from({length:n},(_,i)=>i);
  for(let i=n-1;i>0;i--){const j=random()%(i+1);[p[i],p[j]]=[p[j],p[i]];}
  const code=relabel(r.host_graph6,p),hit=await lookupGraph6(reader,code,backend);
  assert.equal(hit.status,'found',JSON.stringify({id,hit}));assert.equal(hit.id,id,'Incorrect record identity');
  assert.equal(relabel(code,hit.archiveToQuery),r.host_graph6);max=Math.max(max,hit.examined);
}
console.log('ORBITAL_NATIVE_LOOKUP_VERIFIED',JSON.stringify({order:n,queries:ids.size,actions:seen.size,maxOrbit:max}));
