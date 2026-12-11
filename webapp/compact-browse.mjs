import {matchInduced} from './auxiliary-query.mjs';
// Read-only, indexed browsing of a complete published catalogue.
// More expensive search modes use the same checked index in the search worker.
import {openCompact} from './compact-catalogue-reader.mjs';
import {openOrbitalCompact} from './orbital-compact-adapter.mjs?v=auxiliary-1';
import {attachAuxiliary,reverseSearchRuns} from './auxiliary-reader.mjs?v=auxiliary-1';
import {indexAt} from './compact-catalogue.mjs';
import {CLASSIFICATION_GROUPS,occupancyMinimum,MAX_CATALOGUE_ORDER,decode,findInduced,budget,Limit} from './core.mjs';
const keys=['match','candidate','negative','excluded','unknown'];
function require(ok,msg){if(!ok)throw Error(msg);}
// Separate scope from the legacy complete obstacle/classification dataset.
// An ordinary-only order is searchable in full, not a sample or a negative.
export async function loadOrdinaryExtension(base,legacy){
  const r=await fetch(new URL('large-ordinary.json',base),{cache:'no-cache'});
  if(r.status===404)return [];
  require(r.ok,'Ordinary census extension unavailable');
  const m=await r.json();
  require(m.schema==='eppa-ordinary-extension-v1'&&Array.isArray(m.orders),'Bad ordinary extension');
  const seen=new Set(legacy.orders.map(o=>o.order)),out=[];
  for(const x of m.orders){
    require(Number.isInteger(x.order)&&x.order>=1&&x.order<=MAX_CATALOGUE_ORDER&&!seen.has(x.order)&&Number.isSafeInteger(x.hosts)&&x.hosts>0&&x.complete===true&&x.scope==='ordinary-eppa-complete'&&x.classification==='unavailable'&&x.obstacles==='unavailable'&&/^[0-9a-f]{64}$/.test(x.sha256)&&/^[0-9a-f]{40}$/.test(x.source_commit)&&Number.isSafeInteger(x.both_connected)&&x.both_connected>=0&&x.both_connected<=x.hosts,'Invalid ordinary extension order');
    seen.add(x.order);out.push({...x,statuses:{complete:x.hosts},min_vertices:[1]});
  }
  return out;
}
export async function loadCompactRegistry(base,manifest){
  const url=new URL('compact-catalogue/index.json',base);
  const r=await fetch(url,{cache:'no-cache'});
  if(r.status===404)return null;
  require(r.ok,'Compact registry unavailable');
  const reg=await r.json();
  require(reg.schema==='eppa-compact-registry-v1'&&reg.orders&&typeof reg.orders==='object','Bad compact registry');
  for(const [k,s] of Object.entries(reg.orders)){
    const o=manifest.orders.find(x=>String(x.order)===k);
    require(o&&s.order===o.order&&s.source_sha256===o.sha256&&s.records===o.hosts&&s.file==='order'+k.padStart(2,'0')+'/manifest.json'&&(!s.format||s.format==='orbital-labelled-v2'||(s.format==='orbital-v1'&&o.scope==='ordinary-eppa-complete'&&(/^[0-9a-f]{40}$/.test(s.legacyPages)||(s.exactLookup==='wasm-v1'&&!('legacyPages' in s)))))&&(!o.scope||(o.scope===s.scope&&o.source_commit===s.source_commit)),'Compact registry differs from census');
  }
  return {url,orders:reg.orders};
}
export function canBrowseCompact(reg,d){
  if(!reg||!['all','yes','no'].includes(d.coherence)||!['occupancy','extension'].includes(d.mode))return false;
  const query=d.mode==='extension';
  const min=query?Math.max(d.min,decode(d.query).length):d.min;
  return d.availableOrders.filter(n=>n>=min&&n<=d.max).every(n=>reg.orders[n]&&(!query||reg.orders[n].auxiliary)&&(d.coherence==='all'||reg.orders[n].auxiliary?.coherence_certificate?.allPositiveCoherent===true||(!query&&!!reg.orders[n].auxiliary?.shared_profiles)));
}
export async function compactBrowse(reg,d,onProgress=()=>{},signal){
  require(canBrowseCompact(reg,d),'No exact compact coverage for this query');
  const ranges=[],counts=Object.fromEntries(keys.map(k=>[k,0])),missingOrders=[];
  const Q=d.mode==='extension'?decode(d.query):null;
  const published=new Set(d.availableOrders),orders=[];
  for(let n=Math.max(d.min,Q?.length??1);n<=d.max;n++){if(published.has(n))orders.push(n);else missingOrders.push(n);}
  const classMask=CLASSIFICATION_GROUPS.reduce((m,k,i)=>m|(d.classification.includes(k)?1<<i:0),0);
  let checked=0,total=0;
  const fetcher=(u,o)=>fetch(u,{...o,signal});
  for(let offset=0;offset<orders.length;offset+=4){
    const group=orders.slice(offset,offset+4);
    const readers=await Promise.all(group.map(async n=>{
      return openCompactOrder(reg,n,fetcher);
    }));
    for(let i=0;i<group.length;i++){
      const n=group[i],reader=readers[i],required=occupancyMinimum(d.ratio,n);
      const q={...d,coherence:'all',querySize:Q?.length??null,required,classMask};
      let found;
      if(d.coherence!=='all'&&!reader.allSelectionsCoherent){
        require(!Q&&reader.enableSharedCoherence,'Shared coherence coverage missing');
        const overlay=await reader.enableSharedCoherence();
        found=overlay.filterRuns(reader.searchRuns(q),required,d.coherence,signal);
      }else if(d.coherence==='no'){
        // Every ordinary positive selection is coherent, so no extension or
        // occupancy query can have a noncoherent match. Preserve exclusions.
        const r=reader.searchRuns(q),c=r.counts;
        found={total:0,runs:new Uint32Array(),counts:{...c,match:0,candidate:0,negative:c.negative+c.match+c.candidate}};
      }else if(Q){await reader.ensureReverse();found=await reverseSearchRuns(reader,q,Q,signal);}
      else found=reader.searchRuns(q);
      require(found.counts.candidate===0&&keys.reduce((a,k)=>a+found.counts[k],0)===reader.manifest.records,'Incomplete compact scan');
      for(const k of keys)counts[k]+=found.counts[k];
      if(found.total){ranges.push({n,reader,runs:found.runs,start:total,end:total+found.total,required});total+=found.total;}
      checked+=reader.manifest.records;
      onProgress({n,checked,matches:total});
    }
    // Allow progress and cancellation to paint before the next group.
    await new Promise(resolve=>setTimeout(resolve,0));
  }
  async function page(offset,size=25){
    require(Number.isSafeInteger(offset)&&offset>=0&&Number.isSafeInteger(size)&&size>=0&&size<=100,'Invalid compact page');
    const tasks=[];
    for(const range of ranges){
      for(let p=Math.max(offset,range.start);p<Math.min(offset+size,range.end);p++){
        const id=indexAt(range.runs,p-range.start),index=range.reader.index,cm=index[id*5+3];
        tasks.push(range.reader.detailWithFacts(id).then(({record,facts,annotation,maximalCoherence})=>{
          let limited=false,matches=[];
          for(const [wi,w] of record.witnesses.entries()){
            if(w.selected_vertices.length<(Q?Q.length:range.required))continue;
            if(!Q){
              if(d.coherence!=='all'&&!range.reader.allSelectionsCoherent){
                const s=maximalCoherence?.[wi];require(s,'Missing marked coherence status');
                if(s==='unknown')limited=true;
                if(s!==d.coherence)continue;
              }
              matches.push(w);continue;
            }
            try{const p=matchInduced(Q,decode(w.subgraph_graph6),budget(2000,10000000));
              if(p)matches.push({...w,query_embedding:p.map(i=>w.selected_vertices[i])});
            }catch(e){if(e instanceof Limit)limited=true;else throw e;}
          }
          require(matches.length>0,limited?'Page embedding unresolved; reverse index certifies existence but the labelled embedding budget was exhausted':'Reverse index/detail mismatch');
          const classification=CLASSIFICATION_GROUPS.filter((_,i)=>cm&(1<<i));
          return {record,matches,classification,partial:limited||record.minimum_vertices>(Q?Q.length:range.required),compactFacts:facts,compactAnnotation:annotation};
        }));
      }
    }
    return Promise.all(tasks);
  }
  return {total,counts,checked,missingOrders,page};
}

export async function openCompactOrder(reg,n,fetcher=fetch){
  const spec=reg?.orders[n];if(!spec)return null;
  let reader;
  if(spec.format==='orbital-v1'){
    let legacyTask;
    const legacyLookup=spec.legacyPages?async code=>{
      if(!legacyTask){const oldURL=new URL('https://raw.githubusercontent.com/janhubicka/EPPA-III/'+spec.legacyPages+'/compact-catalogue/'+spec.file);
        legacyTask=openCompact(oldURL,fetcher,spec.legacyPackedManifest??null).then(old=>{
          require(old.manifest.order===n&&old.manifest.source_sha256===spec.source_sha256&&old.manifest.source_commit===spec.source_commit&&old.manifest.records===spec.records,'Legacy archive identity mismatch');return old;
        }).catch(e=>{legacyTask=null;throw e;});}
      const old=await legacyTask,id=await old.exactId(code);return id===null?null:old.detailWithFacts(id);
    }:null;
    reader=await openOrbitalCompact(new URL(spec.file,reg.url),fetcher,undefined,legacyLookup);
  }else reader=await openCompact(new URL(spec.file,reg.url),fetcher,spec.packedManifest??null);
  require(reader.manifest.order===n&&reader.manifest.source_sha256===spec.source_sha256&&reader.manifest.records===spec.records&&(!spec.scope||((reader.orbital?reader.manifest.scope==='complete-semantic'&&spec.scope==='ordinary-eppa-complete':reader.manifest.scope===spec.scope)&&reader.manifest.source_commit===spec.source_commit)),'Compact order differs from census');
  return attachAuxiliary(reader,reg,n,fetcher);
}
export async function lookupCompactRecord(reg,n,code){
  const reader=await openCompactOrder(reg,n);if(!reader)return null;
  if(reader.orbital)return reader.lookupWithFacts(code);
  const id=await reader.exactId(code);
  return id===null?null:reader.detailWithFacts(id);
}
