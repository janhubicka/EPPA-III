import {decode,encode,induced,findInduced,budget,Limit,orbitVariants,score,coherent,checkSelected,occupancyMinimum,MAX_CATALOGUE_ORDER,CLASSIFICATION_GROUPS,classificationGroups} from './core.mjs?v=manuscript-notation-1';

import {recordParts,readDataJSON} from './catalogue-io.mjs';
import {openCompactOrder} from './compact-browse.mjs?v=shared-profiles-2';
import {savedCoherence} from './shared-profile-reader.mjs';
const pad=n=>String(n).padStart(2,'0');
function fraction(s){const a=s.trim().split('/').map(Number);if(a.length>2||a.some(x=>!Number.isFinite(x))||a[0]<0||(a.length===2&&a[1]<=0))throw Error("Invalid size ratio");const q=a.length===2?a[0]/a[1]:a[0];if(q>1)throw Error("Size ratio must be between zero and one");return q;}
// All candidate decisions are still made by the original exact algorithms below.
// The index only removes rows that those algorithms would never need to inspect.
async function* indexedParts(d,n,Q){
  const reader=await openCompactOrder(d.compactRegistry,n);
  if(!reader)throw Error('Missing compact order');
  if(d.coherence==='no'&&reader.allSelectionsCoherent){
    const count=reader.manifest.records;
    yield {items:[],part:1,total:1,skipped:count,counts:{negative:count,excluded:0,unknown:0}};return;
  }
  if(d.coherence!=='all'&&reader.enableSharedCoherence)await reader.enableSharedCoherence();
  const classMask=CLASSIFICATION_GROUPS.reduce((m,k,i)=>m|((d.classification||CLASSIFICATION_GROUPS).includes(k)?1<<i:0),0);
  const q={...d,required:occupancyMinimum(d.ratio,n),querySize:Q?.length??null,classMask};
  if(d.mode==='host'){
    if(reader.orbital){
      const item=await reader.lookupWithFacts(encode(Q));
      if(item){yield {items:[item],part:1,total:1,exact:true};return;}
      const count=reader.manifest.records;
      yield {items:[],part:1,total:1,skipped:count,counts:{negative:count,excluded:0,unknown:0}};return;
    }
    const id=await reader.exactId(encode(Q));
    if(id!==null){
      yield {items:[await reader.detailWithFacts(id)],part:1,total:1,exact:true};return;
    }
    // No identical labelling: retain isomorphism search over every candidate.
  }
  const found=reader.search(q),counts=found.counts;
  const skipped=counts.negative+counts.excluded+counts.unknown;
  yield {items:[],part:0,total:1,skipped,counts};
  // Group by detail shard and bound the memory used by unpacked candidate records.
  const ids=found.ids,chunkSize=reader.manifest.chunkSize;
  for(let i=0;i<ids.length;){
    const first=i,chunk=Math.floor(ids[i]/chunkSize);
    while(i<ids.length&&Math.floor(ids[i]/chunkSize)===chunk)i++;
    const batch=ids.slice(first,i);
    const items=await Promise.all(batch.map(id=>reader.detailWithFacts(id)));
    yield {items,part:chunk+1,total:Math.ceil(reader.manifest.records/chunkSize)};
  }
}
async function* legacyParts(d,n,Q){
  const meta=await readDataJSON(d.analysisBase+'/filters'+pad(n)+'.json',d.packed);
  // Missing case file is unresolved; a missing entry in a present file is other.
  let cases=null;try{cases=await readDataJSON(d.caseBase+'/cases'+pad(n)+'.json',d.packed);}catch{}
  for await(const {rows,part,total,exact} of recordParts(d.base,n,d.shards?.[n],d.mode==='host'?encode(Q):null,d.packed)){
    yield {items:rows.map(record=>({record,facts:meta[record.host_graph6],annotation:cases===null?null:cases[record.host_graph6]})),part,total,exact};
  }
}
async function search(d){
  const Q=d.query?decode(d.query):null,min=Math.max(1,d.min),max=Math.min(MAX_CATALOGUE_ORDER,d.max);
  occupancyMinimum(d.ratio,1);
  let matches=0,unknown=0,negative=0,excluded=0,checked=0,exact=false;
  const published=new Set(d.availableOrders||Array.from({length:MAX_CATALOGUE_ORDER},(_,i)=>i+1));
  const enabled=new Set(d.classification||CLASSIFICATION_GROUPS),missingOrders=[];
  for(let n=min;n<=max;n++){
    if(Q&&(d.mode==='host'?Q.length!==n:Q.length>n))continue;
    if(!published.has(n)){missingOrders.push(n);continue;}
    postMessage({type:'loading',n,checked});
    const indexed=!!d.compactRegistry?.orders[n];
    for await(const {items,part,total,exact:found,skipped=0,counts} of (indexed?indexedParts(d,n,Q):legacyParts(d,n,Q))){
      exact=exact||!!found;
      checked+=skipped;
      if(counts){negative+=counts.negative;excluded+=counts.excluded;unknown+=counts.unknown;}
      const rows=[];let last=Date.now();
      const flush=()=>{postMessage({type:'batch',rows:rows.splice(0),n,part,total,matches,unknown,negative,excluded,checked,exact});last=Date.now();};
      for(const item of items){
      const {record:r,facts:f}=item,annotation=indexed?(item.annotation===null?undefined:item.annotation):item.annotation;
      const extra=indexed?{compactFacts:f,compactAnnotation:item.annotation}:{};
      // Flush completed records periodically even during expensive coherence / isomorphism searches.
      if(Date.now()-last>=250)flush();
      checked++;
      if(!f)throw Error('Missing metadata for graph H: '+r.host_graph6);
      if((d.connected&&!f.connected)||(d.coconnected&&!f.coconnected)||(f.primitive&&!d.primitive)||(!f.primitive&&!d.imprimitive)||(d.nonhomogeneous&&f.homogeneous)){excluded++;continue;}
      const classification=classificationGroups(annotation);
      if(!classification.some(k=>enabled.has(k))){if(classification.includes('unknown'))unknown++;else excluded++;continue;}
      const filterCoherence=(w)=>{
        if(d.coherence==='all')return 'yes';
        const certificate=annotation?.pairs?.[w.selected_vertices.join(',')]?.coherent_certificate;
        const saved=savedCoherence(r,w,item.maximalCoherence);
        const status=certificate?'yes':saved!=='unknown'?saved:coherent(decode(r.host_graph6),w.query_embedding||w.selected_vertices,r.generators||[],true,budget(120,300000),10000).status;
        // A single query embedding in a larger maximal witness need not
        // represent every possible query embedding. A failed filter
        // cannot establish nonexistence of a matching coherent copy.
        if(status===d.coherence)return 'yes';
        return status==='unknown'||(w.query_embedding&&w.query_embedding.length<w.selected_vertices.length)?'unknown':'no';
      };
      if(d.mode==='host'){
        try{if(r.host_graph6!==encode(Q)&&!findInduced(Q,decode(r.host_graph6),budget(100,100000)))continue;
          const ws=[];let limited=false;
          for(const w of r.witnesses||[]){const s=filterCoherence(w);if(s==='yes')ws.push(w);else if(s==='unknown')limited=true;}
          if(d.coherence==='all'||ws.length){rows.push({record:r,matches:ws,classification,hostLookup:true,partial:limited,...extra});matches++;}else if(limited)unknown++;else negative++;
        }catch(e){if(e instanceof Limit)unknown++;else throw e;}
        continue;
      }
      const required=occupancyMinimum(d.ratio,n);
      if(Q&&Q.length<required){excluded++;continue;}
      if(r.status!=='complete'){unknown++;continue;}
      const ws=[];let limited=false;
      for(const w of r.witnesses){
        if(w.selected_vertices.length<(Q?Q.length:required))continue;
        if(!Q){const s=filterCoherence(w);if(s==='yes')ws.push(w);else if(s==='unknown')limited=true;continue;}
        try{const p=findInduced(Q,decode(w.subgraph_graph6),budget(120,120000));if(p){const a={...w,query_embedding:p.map(i=>w.selected_vertices[i])},s=filterCoherence(a);if(s==='yes')ws.push(a);else if(s==='unknown')limited=true;}}
        catch(e){if(e instanceof Limit)limited=true;else throw e;}
      }
      if(ws.length){rows.push({record:r,matches:ws,classification,partial:limited||r.minimum_vertices>(Q?Q.length:required),...extra});matches++;}
      else if(limited||r.minimum_vertices>(Q?Q.length:required))unknown++;else negative++;
    }
      flush();
    }
  }
  postMessage({type:'done',matches,unknown,negative,excluded,missingOrders,checked,exact});
}
onmessage=async ({data:d})=>{
  try{
    if(d.type==='search')return await search(d);
    if(d.type==='variants'){
      const r=orbitVariants(d.witnesses,d.generators,d.n,d.cap,budget(5000,4000000));
      postMessage({type:'variants',...r});return;
    }
    if(d.type==='rank'){
      const A=decode(d.host),deadline=Date.now()+4000;const variants=[];let truncated=false;
      try{for(const v of d.variants){if(Date.now()>deadline)throw new Limit('ranking limit');variants.push({...v,score:score(A,d.showQuery&&v.query.length?v.query:v.vertices,d.coords,d.goodness)});}}
      catch(e){if(e instanceof Limit)truncated=true;else throw e;}
      variants.sort((a,b)=>a.score-b.score||a.orbit-b.orbit||a.vertices.join(',').localeCompare(b.vertices.join(',')));
      postMessage({type:'rank',variants,truncated});return;
    }
    if(d.type==='check'){
      const A=decode(d.record.host_graph6),ordinary=d.known?{status:'yes'}:checkSelected(d.record,d.selected,budget(d.long?20000:3000,d.long?20000000:3000000));
      postMessage({type:'ordinary',result:ordinary});
      let result;
      if(ordinary.status==='no')result={status:'no',reason:'The selection does not have ordinary EPPA.'};
      else if(d.certificate&&ordinary.status==='yes')result={status:'yes',reason:d.certificate};
      else result=coherent(A,d.selected,d.record.generators||[],ordinary.status==='yes',budget(d.long?30000:6000,d.long?30000000:5000000),d.long?300000:80000);
      postMessage({type:'coherence',result});return;
    }
  }catch(e){postMessage({type:'error',message:e.message});}
};
