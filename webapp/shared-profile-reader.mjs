// Read-only coherent EPPA overlay. A missing or unresolved result is unknown,
// never evidence of noncoherence; precise marked-set alignment is checked.
import {readPacked} from './compact-catalogue-reader.mjs';
import {mask} from './core.mjs';
import {closeAction,canonicalSelection} from './orbital-recipes.mjs';
const require=(ok,msg)=>{if(!ok)throw Error(msg);};
const validStatus=s=>['yes','no','unknown'].includes(s);
export async function loadSharedProfiles(reader,aux,base,fetcher){
  const p=aux.shared_profiles;
  require(p&&p.order===aux.order&&p.records===aux.records&&p.source_sha256===aux.source_sha256&&p.archive_manifest_sha256===aux.archive_manifest_sha256,'Shared profile provenance mismatch');
  const [raw,ids,transport]=await Promise.all([
    readPacked(base,p.coherence_payload??p.payload,fetcher),readPacked(base,p.locators,fetcher),
    p.transport?readPacked(base,p.transport,fetcher):null
  ]);
  const data=JSON.parse(new TextDecoder('utf-8',{fatal:true}).decode(raw));
  const n=p.order,semantic=!!reader.orbital;
  require(data.schema==='eppa-shared-obstacles-coherence-v1'&&data.order===n&&data.source_sha256===p.source_sha256&&data.archive_manifest_sha256===p.archive_manifest_sha256&&data.semantic===semantic,'Shared profile payload identity mismatch');
  require(data.profiles.length===p.profiles&&data.actions.length===p.actions&&ids.length===4*p.records/(semantic?2:1)&&(semantic?!transport:transport?.length===n*p.records),'Shared profile locator coverage mismatch');
  const view=new DataView(ids.buffer,ids.byteOffset,ids.byteLength);
  const actions=new Map(),maxima=new Map();
  function action(i){
    if(!actions.has(i)){
      const a=data.actions[i];require(a?.n===n&&[0,1,2].includes(a.mode),'Invalid shared action');
      const all=a.mode===2?null:closeAction(n,a.gs);
      require(a.mode===2||all,'Shared small action did not close');
      actions.set(i,{all,cache:new Map()});
    }
    return actions.get(i);
  }
  function statuses(id,record){
    require(Number.isSafeInteger(id)&&id>=0&&id<p.records&&record.order===n,'Invalid shared profile record');
    const i=view.getUint32(4*(semantic?Math.floor(id/2):id),true),prof=data.profiles[i];
    require(prof?.id===i&&prof.maxima.length===prof.maximal_statuses.length&&prof.maximal_statuses.every(validStatus),'Invalid shared profile');
    if(!maxima.has(i)){
      const m=new Map(prof.maxima.map((s,j)=>[BigInt('0x'+s),prof.maximal_statuses[j]]));
      require(m.size===prof.maxima.length,'Duplicate shared maximal selection');maxima.set(i,m);
    }
    const table=maxima.get(i),a=action(prof.action),back=Array.from({length:n},(_,j)=>j);
    if(transport){
      const order=Array.from(transport.subarray(n*id,n*(id+1)));
      require(new Set(order).size===n&&order.every(v=>v<n),'Invalid shared coordinate transport');
      order.forEach((v,j)=>back[v]=j);
    }
    const keys=record.witnesses.map(w=>canonicalSelection(a,mask(w.selected_vertices.map(v=>back[v]))));
    require(keys.length===table.size&&new Set(keys).size===keys.length&&keys.every(k=>table.has(k)),'Shared maximal selection does not match ordinary archive');
    return keys.map(k=>table.get(k));
  }
  return {statuses};
}
// Coherence is hereditary, but noncoherence is not hereditary downwards.
// A failed query embedding also cannot exclude other embeddings.
export function savedCoherence(record,w,statuses){
  if(!statuses)return 'unknown';
  const key=w.selected_vertices.join(','),i=record.witnesses.findIndex(v=>v.selected_vertices.join(',')===key);
  if(i<0)return 'unknown';
  const status=statuses[i]??'unknown';
  return status==='yes'||!w.query_embedding||w.query_embedding.length===w.selected_vertices.length?status:'unknown';
}
