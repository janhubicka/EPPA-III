// Read-only semantic pilot reader. Does not alter the production catalogue.
// The source archive's graph6 labels are not part of this archive.
// Recipe IDs and source-group ordinals are two independent locators.
import {decodeGroupLayout} from './orbital-record-layout.mjs';
import {readPacked} from './compact-catalogue-reader.mjs';
import {scanIndex,scanIndexRuns,indexAt} from './compact-catalogue.mjs';
import {decodeActions,decodeBlock,witnesses,record,Reader,require} from './orbital-recipes.mjs';
export async function openOrbital(manifestURL,fetcher=fetch){
  const url=new URL(manifestURL),base=new URL('.',url),response=await fetcher(url);
  require(response.ok,'Cannot load orbital manifest');
  const m=await response.json();
  const mixed=m.schema==='eppa-orbital-recipes-v2';
  require((m.schema==='eppa-orbital-recipes-v1'||mixed)&&Number.isInteger(m.order)&&m.order>=2&&m.order<=(mixed?49:47)&&
    Number.isSafeInteger(m.groups)&&m.groups>0&&(mixed?Number.isSafeInteger(m.singletons)&&m.singletons>=0&&m.records===2*m.groups-m.singletons:m.records===2*m.groups)&&
    Number.isSafeInteger(m.actions)&&m.actions>0&&Array.isArray(m.chunks)&&m.chunks.length>0&&
    ['complete-semantic','sample-semantic'].includes(m.scope),'Invalid orbital manifest');
  const [dictionary,index]=await Promise.all([readPacked(base,m.dictionary,fetcher),readPacked(base,m.browse,fetcher)]);
  require(index.length===5*m.records,'Orbital browse index coverage mismatch');
  const layout=mixed?decodeGroupLayout(await readPacked(base,m.groupKinds,fetcher),m.groups,m.records):null;
  const locate=id=>layout?layout.locate(id):{group:Math.floor(id/2),orientation:id%2};
  const recordId=(g,c=false)=>layout?layout.recordId(g,c):2*g+Number(c);

  const actions=decodeActions(dictionary);
  require(actions.length===m.actions&&actions.every(a=>a.n===m.order),'Invalid action dictionary');
  const byAction=Array.from({length:actions.length},()=>[]);
  let total=0,lastAction=-1,lastMask=-1n;
  for(const [j,c] of m.chunks.entries()){
    require(Number.isInteger(c.action)&&c.action>=0&&c.action<actions.length&&c.action>=lastAction&&
      Number.isInteger(c.groups)&&c.groups>=1&&c.groups<=4096&&c.first===total&&
      /^[0-9a-f]+$/.test(c.firstMask)&&/^[0-9a-f]+$/.test(c.lastMask),'Invalid orbital block index');
    const lo=BigInt('0x'+c.firstMask),hi=BigInt('0x'+c.lastMask);
    require(lo<=hi&&hi<(1n<<BigInt(actions[c.action].pairs.length)),'Invalid orbital mask bounds');
    if(c.action===lastAction)require(lo>lastMask,'Overlapping orbital blocks');
    byAction[c.action].push({j,lo,hi});lastMask=hi;lastAction=c.action;total+=c.groups;
  }
  require(total===m.groups&&byAction.every(x=>x.length>0),'Incomplete action coverage');
  const cache=new Map();
  async function load(j){
    if(cache.has(j)){const old=cache.get(j);cache.delete(j);cache.set(j,old);return old;}
    const c=m.chunks[j];require(c,'Invalid recipe block');
    const task=(async()=>{
      const rows=decodeBlock(actions[c.action],await readPacked(base,c,fetcher));
      require(rows.length===c.groups&&rows[0].m.toString(16)===c.firstMask&&rows.at(-1).m.toString(16)===c.lastMask,'Recipe block does not match manifest');
      return rows;
    })();
    cache.set(j,task);while(cache.size>4)cache.delete(cache.keys().next().value);
    try{return await task;}catch(e){if(cache.get(j)===task)cache.delete(j);throw e;}
  }
  function blockOf(group){
    let lo=0,hi=m.chunks.length;
    while(lo<hi){const j=(lo+hi)>>>1;if(m.chunks[j].first<=group)lo=j+1;else hi=j;}
    const j=lo-1,c=m.chunks[j];require(c&&group<c.first+c.groups,'Invalid recipe group');return j;
  }
  async function detailWithFacts(id){
    require(Number.isSafeInteger(id)&&id>=0&&id<m.records,'Invalid recipe record');
    const {group,orientation}=locate(id),j=blockOf(group),c=m.chunks[j],a=actions[c.action],row=(await load(j))[group-c.first];
    const ws=witnesses(a,row.m,row.wsId),r=record(a,row.m,ws,Boolean(orientation));
    const k=5*id,flags=index[k+2],facts={connected:!!(flags&2),coconnected:!!(flags&4),primitive:!!(flags&8),homogeneous:!!(flags&16),obstacle_count:null,obstacle_shard:null};
    require(index[k]===Math.max(...r.witnesses.map(w=>w.selected_vertices.length))&&index[k+1]===1&&index[k+3]===128&&r.connected===facts.connected&&r.edges*2===m.order*index[k+4],'Recipe detail/index mismatch');
    return {record:r,facts,annotation:{status:'unavailable',outer_cases:[],pairs:{},error:'Ordinary semantic archive; historical labels and auxiliary annotations are unavailable.'},
      recipe:{action:c.action,mask:row.m.toString(16),complement:Boolean(orientation)}};
  }
  async function detail(id){return (await detailWithFacts(id)).record;}
  function maskBlock(action,x){
    const list=byAction[action];let lo=0,hi=list.length;
    while(lo<hi){const k=(lo+hi)>>>1;if(list[k].hi<x)lo=k+1;else hi=k;}
    const b=list[lo];return b&&x>=b.lo?b.j:null;
  }
  function maskIndex(rows,x){
    let lo=0,hi=rows.length;
    while(lo<hi){const k=(lo+hi)>>>1;if(rows[k].m<x)lo=k+1;else hi=k;}
    return lo<rows.length&&rows[lo].m===x?lo:null;
  }
  async function recipeId(action,hex,complement=false){
    require(Number.isInteger(action)&&action>=0&&action<actions.length&&typeof hex==='string'&&/^[0-9a-f]+$/.test(hex),'Invalid recipe locator');
    const x=BigInt('0x'+hex),j=maskBlock(action,x);if(j===null)return null;
    const i=maskIndex(await load(j),x);return i===null?null:recordId(m.chunks[j].first+i,complement);
  }
  async function findRecipeCandidates(action,candidates){
    require(Number.isInteger(action)&&action>=0&&action<actions.length&&Array.isArray(candidates),'Invalid candidate lookup');
    const byBlock=new Map();let best=null;
    for(const c of candidates){
      require(typeof c.mask==='bigint'&&c.mask>=0n&&Number.isSafeInteger(c.tag)&&c.tag>=0,'Invalid recipe candidate');
      const j=maskBlock(action,c.mask);if(j===null)continue;
      if(!byBlock.has(j))byBlock.set(j,[]);byBlock.get(j).push(c);
    }
    // Keep traversal deterministic, prioritizing the first candidate in
    // each block. Once a hit exists, later candidates cannot improve it.
    for(const [j,cs] of byBlock){
      if(best&&cs.every(c=>c.tag>=best.tag))continue;
      const rows=await load(j);
      for(const c of cs){if(best&&c.tag>=best.tag)continue;const i=maskIndex(rows,c.mask);
        if(i!==null&&recordId(m.chunks[j].first+i,Boolean(c.tag%2))!==null)best={tag:c.tag,group:m.chunks[j].first+i};}
    }
    return best;
  }
  let sourceTask=null;
  async function sourceOrdinals(){
    if(!sourceTask)sourceTask=(async()=>{
      const bytes=await readPacked(base,m.sourceOrdinals,fetcher),r=new Reader(bytes),source=new Uint32Array(m.groups),seen=new Set();
      for(let i=0;i<m.groups;i++){
        const v=r.var();const ordinal=mixed?v:Math.floor(v/2);require(v<=0xffffffff&&!seen.has(ordinal),'Invalid source ordinal');source[i]=v;seen.add(ordinal);
      }
      r.end();return source;
    })().catch(e=>{sourceTask=null;throw e;});
    return sourceTask;
  }
  async function sourceLocator(id){
    require(Number.isSafeInteger(id)&&id>=0&&id<m.records,'Invalid recipe record');
    const {group,orientation}=locate(id),v=(await sourceOrdinals())[group];
    return mixed?{group:v,orientation}:{group:Math.floor(v/2),orientation:orientation^(v%2)};
  }
  async function page(ids,offset=0,size=25){
    require(Number.isSafeInteger(offset)&&offset>=0&&Number.isSafeInteger(size)&&size>=0&&size<=100,'Invalid page request');
    return Promise.all(Array.from(ids.slice(offset,offset+size),detail));
  }
  // Visit compressed recipe blocks in archive order. The caller can skip
  // blocks whose half-open record ID interval has no query candidates.
  async function* recipeBlocks(needed=()=>true){
    for(const [j,c] of m.chunks.entries())if(needed(recordId(c.first,false),c.first+c.groups===m.groups?m.records:recordId(c.first+c.groups,false)))
      yield {first:c.first,action:c.action,rows:await load(j)};
  }
  return {manifest:m,index,actions,search:q=>scanIndex(index,q),searchRuns:q=>scanIndexRuns(index,q),
    detail,detailWithFacts,recipeId,findRecipeCandidates,page,sourceLocator,recordId,recipeBlocks};
}


