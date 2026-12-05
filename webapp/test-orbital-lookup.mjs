import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {gzipSync} from 'node:zlib';
import {openOrbital} from './orbital-reader.mjs';
import {lookupGraph6} from './orbital-lookup.mjs';
import {identity,inverse,createAction,orbitals,pairPos,graphFromMask,encodeActions,encodeBlock,factsFor,Writer,witnesses} from './orbital-recipes.mjs';
import {relabel} from './compact-pairs.mjs';
import {decode,encode} from './core.mjs';
const n=7,I=identity(n),gs=[I.map(i=>(i+1)%n),I.map(i=>(n-i)%n)];
const a=createAction(n,gs,2);a.lists=[[3n]];
const m=1n,all=(1n<<BigInt(a.pairs.length))-1n;
// The fixture uses a singleton list pair and validates archive framing,
// not the mathematical completeness of its witness table.
const data=new Map(),requests=[];
function emit(file,bytes){data.set('/'+file,gzipSync(bytes));return {file,bytes:bytes.length,sha256:createHash('sha256').update(bytes).digest('hex')};}
const w=new Writer();w.var(0);
const dict=emit('actions.bin.gz',encodeActions([a])),browse=emit('search.bin.gz',factsFor(a,m,witnesses(a,m))),sourceOrdinals=emit('source.bin.gz',w.finish());
const chunk=emit('block.bin.gz',encodeBlock(a,[{m,wsId:0}]));
const manifest={schema:'eppa-orbital-recipes-v1',order:n,scope:'sample-semantic',records:2,groups:1,actions:1,dictionary:dict,browse,sourceOrdinals,chunks:[{...chunk,action:0,first:0,groups:1,firstMask:'1',lastMask:'1'}]};
data.set('/manifest.json',JSON.stringify(manifest));
const fetcher=async url=>{requests.push(url.pathname);return data.has(url.pathname)?new Response(data.get(url.pathname)):new Response('',{status:404});};
const reader=await openOrbital('https://fixture.invalid/manifest.json',fetcher);
const p=I.map(i=>2*i%n),normalizer=[p,I.map(i=>i)];
normalizer[1]=a.pairs.map(P=>a.ids[pairPos(p[P[0][0]],p[P[0][1]])]);
const shuffled=[3,1,6,0,5,4,2],back=inverse(shuffled);
const transported=gs.map(g=>shuffled.map(v=>back[g[v]]));
const backend={generators:async()=>transported,canonicalize:async(n,r,key)=>({vertices:back,key:a.key,normalizer:[normalizer]})};
const other=1n<<BigInt(normalizer[1][0]);assert.notEqual(other,m);
for(const [x,expected] of [[m,0],[all^m,1],[other,0],[all^other,1]]){
  const code=relabel(graphFromMask(a,x),shuffled),hit=await lookupGraph6(reader,code,backend);
  assert.equal(hit.status,'found');assert.equal(hit.id,expected);assert.equal(relabel(code,hit.archiveToQuery),(await reader.detail(expected)).host_graph6);
  assert.deepEqual(hit.archiveToQuery.map(v=>hit.queryToArchive[v]),I);
}
const notFound=await lookupGraph6(reader,graphFromMask(a,0n),{...backend,generators:async()=>gs,canonicalize:async()=>({vertices:I,key:a.key,normalizer:[normalizer]})});
assert.equal(notFound.status,'not-found');
assert.equal((await lookupGraph6(reader,relabel(graphFromMask(a,other),shuffled),backend,{cap:1})).status,'unresolved');
await assert.rejects(lookupGraph6(reader,relabel(graphFromMask(a,m),shuffled),{...backend,canonicalize:async()=>({vertices:back,key:a.key,normalizer:[[p,[0,1,2]]]})}),/Normalizer/);
const irregular=decode(graphFromMask(a,m));irregular[0][1]=irregular[1][0]=!irregular[0][1];
assert.equal((await lookupGraph6(reader,encode(irregular),{generators:()=>{throw Error('should not call backend');}})).status,'not-found');
assert.equal(requests.filter(x=>x==='/block.bin.gz').length,1);assert(!requests.includes('/source.bin.gz'));
console.log('ORBITAL_LOOKUP_FIXTURE_VERIFIED');
// Migration-facing API: rebuild the original query's exact numbering,
// retaining the edge structure, generators and induced selection labels.
const {openOrbitalCompact}=await import('./orbital-compact-adapter.mjs');
const adapted=await openOrbitalCompact('https://fixture.invalid/manifest.json',fetcher,async()=>backend);
const query=relabel(graphFromMask(a,other),shuffled),item=await adapted.lookupWithFacts(query);
assert.equal(item.record.host_graph6,query);
for(const w of item.record.witnesses)assert.equal(w.subgraph_graph6,encode(w.selected_vertices.map(i=>w.selected_vertices.map(j=>decode(query)[i][j]))));
let fallbackCalls=0;
const fallback=await openOrbitalCompact('https://fixture.invalid/manifest.json',fetcher,async()=>{throw Error('Wasm unavailable');},async code=>{fallbackCalls++;assert.equal(code,query);return item;});
assert.equal((await fallback.lookupWithFacts(query)).record.host_graph6,query);assert.equal(fallbackCalls,1);
console.log('ORBITAL_QUERY_LABEL_TRANSPORT_VERIFIED');
