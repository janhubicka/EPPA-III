// Read-only experimental browser reader. The deployed explorer still uses v1.
import {unpackRecord,scanIndex,scanIndexRuns} from './compact-catalogue.mjs';
import {unpackPair,unpackGroup,groupSize} from './compact-pairs.mjs?v=mixed-2';
import {dictionary,decodeLabelledGraph,transformLabelledRow} from './orbital-labelled.mjs?v=whole-1';
function require(ok,message){if(!ok)throw Error(message);}
export function hash32(code){
  let h=2166136261;
  for(let i=0;i<code.length;i++)h=Math.imul(h^code.charCodeAt(i),16777619)>>>0;
  return h;
}
export function lookupIds(bytes,hash){
  require(bytes.length%8===0,'Bad lookup table length');
  const v=new DataView(bytes.buffer,bytes.byteOffset,bytes.byteLength),n=bytes.length/8;
  let lo=0,hi=n;
  while(lo<hi){const m=(lo+hi)>>>1;if(v.getUint32(m*8,true)<hash)lo=m+1;else hi=m;}
  const ids=[];
  for(let i=lo;i<n&&v.getUint32(i*8,true)===hash;i++)ids.push(v.getUint32(i*8+4,true));
  return ids;
}
export async function readPacked(base,spec,fetcher=fetch){
  const r=await fetcher(new URL(spec.file,base));require(r.ok,'Cannot read '+spec.file);
  let a=new Uint8Array(await r.arrayBuffer());
  if(a[0]===31&&a[1]===139)a=new Uint8Array(await new Response(new Blob([a]).stream().pipeThrough(new DecompressionStream('gzip'))).arrayBuffer());
  const digest=Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',a)),b=>b.toString(16).padStart(2,'0')).join('');
  require(a.length===spec.bytes&&digest===spec.sha256,'Incorrect compact payload: '+spec.file);
  return a;
}
export async function openCompact(manifestURL,fetcher=fetch,packedManifest=null){
  const url=new URL(manifestURL),base=new URL('.',url);
  let m;
  if(packedManifest){
    require(packedManifest.file==='manifest.json.gz','Invalid packed manifest path');
    m=JSON.parse(new TextDecoder('utf-8',{fatal:true}).decode(await readPacked(base,packedManifest,fetcher)));
  }else{
    const r=await fetcher(url);require(r.ok,'Cannot read compact manifest');m=await r.json();
  }
  const mixed=m.schema==='eppa-compact-groups-v3',paired=m.schema==='eppa-compact-pairs-v2'||mixed;
  require((m.schema==='eppa-compact-pilot-v1'||paired)&&Number.isSafeInteger(m.records)&&m.records>=0&&Number.isInteger(m.order)&&m.order>=1&&m.order<=62&&Number.isInteger(m.chunkSize)&&m.chunkSize>0&&m.chunks.length===Math.ceil(m.records/m.chunkSize)&&m.lookup.buckets===m.lookup.files.length&&m.lookup.buckets>0,'Invalid compact manifest');
  if(paired)require(m.chunkSize%2===0&&m.scope==='ordinary-eppa-complete'&&(mixed?Number.isSafeInteger(m.singletons)&&m.singletons>0&&m.singletons<=m.records&&m.pairRecords===m.records-m.singletons&&m.pairRecords%2===0:m.records%2===0),'Invalid pair manifest');
  const index=await readPacked(base,m.index,fetcher);require(index.length===5*m.records,'Index coverage mismatch');
  let labelled=null;
  if(m.orbitalLabels){
    require(m.orbitalLabels.schema==='eppa-labelled-orbits-v1'&&m.orbitalLabels.dictionary.file==='labelled-actions.json.gz','Invalid labelled orbit schema');
    labelled=dictionary(m.order,JSON.parse(new TextDecoder('utf-8',{fatal:true}).decode(await readPacked(base,m.orbitalLabels.dictionary,fetcher))));
  }
  const cache=new Map(),factsCache=new Map();
  async function chunk(j){
    if(cache.has(j)){const data=cache.get(j);cache.delete(j);cache.set(j,data);return data;}
    const spec=m.chunks[j];require(spec,'Invalid chunk');
    const task=(async()=>{
      const text=new TextDecoder('utf-8',{fatal:true}).decode(await readPacked(base,spec,fetcher));
      const rows=text.trimEnd().split('\n').filter(Boolean).map(JSON.parse);
      if(labelled)for(const row of rows)transformLabelledRow(row,paired,h=>decodeLabelledGraph(h,labelled));
      if(mixed){
        const pairCount=Math.max(0,Math.min(spec.rows,m.pairRecords-j*m.chunkSize))/2;
        require(Number.isInteger(pairCount)&&rows.length===spec.rows-pairCount&&rows.every((r,i)=>groupSize(r[1])===(i<pairCount?2:1)),'Invalid group chunk');
      }
      require((mixed?rows.reduce((n,r)=>n+groupSize(r[1]),0):rows.length*(paired?2:1))===spec.rows&&spec.rows===Math.min(m.chunkSize,m.records-j*m.chunkSize),'Detail coverage mismatch');
      return rows;
    })();
    cache.set(j,task);
    while(cache.size>4)cache.delete(cache.keys().next().value);
    try{return await task;}catch(e){if(cache.get(j)===task)cache.delete(j);throw e;}
  }
  async function factsChunk(j){
    const spec=m.chunks[j]?.facts;require(spec,'Compact facts are unavailable');
    if(factsCache.has(j)){const task=factsCache.get(j);factsCache.delete(j);factsCache.set(j,task);return task;}
    const task=(async()=>{
      const rows=JSON.parse(new TextDecoder('utf-8',{fatal:true}).decode(await readPacked(base,spec,fetcher)));
      require(Array.isArray(rows)&&rows.length===m.chunks[j].rows&&rows.every(x=>Array.isArray(x)&&x.length===2&&x[0]&&typeof x[0]==='object'),'Incorrect compact facts');
      return rows;
    })();
    factsCache.set(j,task);while(factsCache.size>4)factsCache.delete(factsCache.keys().next().value);
    try{return await task;}catch(e){if(factsCache.get(j)===task)factsCache.delete(j);throw e;}
  }
  async function detail(id){
    require(Number.isSafeInteger(id)&&id>=0&&id<m.records,'Invalid record identifier');
    const rows=await chunk(Math.floor(id/m.chunkSize)),offset=id%m.chunkSize;
    let row;
    if(mixed){const start=Math.floor(id/m.chunkSize)*m.chunkSize,pairCount=Math.max(0,Math.min(m.chunkSize,m.pairRecords-start))/2;
      row=id<m.pairRecords?unpackGroup(rows[Math.floor(offset/2)][1])[offset%2]:unpackGroup(rows[offset-pairCount][1])[0];
    }else row=paired?unpackPair(rows[Math.floor(offset/2)][1])[offset%2]:unpackRecord(rows[offset]);
    require(row.order===m.order,'Detail order mismatch');return row;
  }
  async function page(ids,offset=0,size=25){
    require(Number.isSafeInteger(offset)&&offset>=0&&Number.isSafeInteger(size)&&size>=0&&size<=100,'Invalid page');
    return Promise.all(ids.slice(offset,offset+size).map(detail));
  }
  async function detailWithFacts(id){
    const record=await detail(id);
    if(paired){
      const flags=index[5*id+2],cm=index[5*id+3];
      require(flags&1&&cm===128,'Incorrect ordinary-only metadata');
      const facts={connected:!!(flags&2),coconnected:!!(flags&4),primitive:!!(flags&8),homogeneous:!!(flags&16),obstacle_count:null,obstacle_shard:null};
      require(facts.connected===record.connected&&facts.homogeneous===record.witnesses.some(w=>w.selected_vertices.length===record.order),'Index/detail mismatch');
      return {record,facts,annotation:{status:'unavailable',outer_cases:[],pairs:{},error:'The ordinary census is complete; classification and obstacle annotations are not yet published for this order.'}};
    }
    const [facts,annotation]=(await factsChunk(Math.floor(id/m.chunkSize)))[id%m.chunkSize];
    return {record,facts,annotation};
  }
  async function exactId(code){
    const hash=hash32(code),spec=m.lookup.files[hash%m.lookup.buckets];
    const ids=lookupIds(await readPacked(base,spec,fetcher),hash);
    const rows=await Promise.all(ids.map(detail)),hits=ids.filter((_,i)=>rows[i].host_graph6===code);
    require(hits.length<=1,'Duplicate graph6 in compact index');
    return hits[0]??null; // exact labelling only, not a claim of nonisomorphism
  }
  async function exact(code){const id=await exactId(code);return id===null?null:detail(id);}
  return {manifest:m,index,search:q=>scanIndex(index,q),searchRuns:q=>scanIndexRuns(index,q),detail,page,detailWithFacts,exactId,exact};
}
