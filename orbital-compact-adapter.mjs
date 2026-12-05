// Public reader adapter. Keep the exact query's numbering, including saved
// selected vertices and block-system preferences. Only ordinary large-order
// records are represented by the semantic archive.
import {openOrbital} from './orbital-reader.mjs';
import {lookupGraph6} from './orbital-lookup.mjs';
import {wasmBackend} from './orbital-wasm-backend.mjs';
import {decode,encode,induced,complement,validGenerator} from './core.mjs';
import {relabel} from './compact-pairs.mjs';
let backendTask;
async function backend(){if(!backendTask)backendTask=import('./orbital-nauty.mjs').then(m=>wasmBackend(m.default)).catch(e=>{backendTask=null;throw e;});return backendTask;}
export function transportRecord(record,code,archiveToQuery,queryToArchive){
  const A=decode(code),n=A.length;
  if(archiveToQuery.length!==n||archiveToQuery.some((v,i)=>queryToArchive[v]!==i)||relabel(code,archiveToQuery)!==record.host_graph6)throw Error('Invalid graph6 label transport');
  const generators=record.generators.map(g=>queryToArchive.map(i=>archiveToQuery[g[i]]));
  if(!generators.every(g=>validGenerator(A,g)))throw Error('Invalid transported automorphism');
  const witnesses=record.witnesses.map(w=>{const selected_vertices=w.selected_vertices.map(i=>archiveToQuery[i]).sort((a,b)=>a-b);return {selected_vertices,subgraph_graph6:encode(induced(A,selected_vertices))};});
  return {...record,host_graph6:code,complement_graph6:encode(complement(A)),generators,witnesses};
}
export async function openOrbitalCompact(url,fetcher=fetch,backendProvider=backend,fallback=null){
  const r=await openOrbital(url,fetcher);
  async function lookupWithFacts(code){
    let hit;
    try{hit=await lookupGraph6(r,code,await backendProvider());
      if(hit.status==='found'){
        const item=await r.detailWithFacts(hit.id);
        return {...item,record:transportRecord(item.record,code,hit.archiveToQuery,hit.queryToArchive)};
      }
      if(hit.status==='not-found'&&['Different order','Not regular','Not vertex-transitive'].includes(hit.reason))return null;
    }catch(e){hit={status:'unresolved',reason:e.message};}
    // Historical exact-labelled URLs remain recoverable from the immutable
    // old public archive even if a browser has no Wasm or the orbit budget
    // is exhausted. Do not claim nonexistence on an unresolved search.
    if(fallback){const item=await fallback(code);if(item)return item;}
    if(hit.status==='unresolved')throw Error('Exact graph6 lookup unresolved: '+hit.reason);
    return null;
  }
  return {...r,manifest:{...r.manifest,chunkSize:128},orbital:true,lookupWithFacts};
}
