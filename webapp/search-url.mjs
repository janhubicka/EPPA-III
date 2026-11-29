// Omitted parameters mean unrestricted filters. Legacy graph links retain their meaning.
import {decode,encode,occupancyMinimum,MAX_CATALOGUE_ORDER,CLASSIFICATION_GROUPS} from './core.mjs';
export function parseSearchURL(params){
  const get=key=>{
    const values=params.getAll(key);
    if(values.length>1)throw Error('Repeated search parameter: '+key);
    return values.length?values[0]:null;
  };
  const flag=key=>{
    const value=get(key);
    if(value===null||value==='0')return false;
    if(value==='1')return true;
    throw Error('Invalid '+key+' filter (use 1 or omit it).');
  };
  const host=get('host'),query=get('query'),rawVertices=get('vertices');
  if(host!==null&&query!==null)throw Error('Choose a host or a query graph, not both.');
  const mode=host!==null?'host':query!==null?'extension':'occupancy';
  const code=host??query,A=code===null?null:decode(code);
  let vertices=null;
  if(rawVertices!==null){
    if(mode!=='host'||!/^\d+(,\d+)*$/.test(rawVertices))throw Error('Invalid shared vertex list.');
    vertices=rawVertices.split(',').map(Number).sort((a,b)=>a-b);
    if(new Set(vertices).size!==vertices.length||vertices.some(v=>!Number.isSafeInteger(v)||v<0||v>=A.length))throw Error('Invalid shared vertex selection.');
  }
  const lo=get('min'),hi=get('max'),occupancy=get('occupancy');
  let order=null;
  if(lo!==null||hi!==null){
    if(!/^\d+$/.test(lo??'')||!/^\d+$/.test(hi??''))throw Error('Both min and max witness orders must be integers.');
    order=[Number(lo),Number(hi)];
    if(order[0]<1||order[0]>order[1]||order[1]>MAX_CATALOGUE_ORDER)throw Error('Invalid witness-order range.');
  }
  if(occupancy!==null)occupancyMinimum(occupancy,1);
  if(mode==='host'&&(order!==null||occupancy!==null))throw Error('Host lookup determines order from graph6 and does not use occupancy.');
  const group=get('group')??'all',coherence=get('coherence')??'all';
  if(!['all','primitive','imprimitive'].includes(group))throw Error('Unknown group filter.');
  if(!['all','yes','no'].includes(coherence))throw Error('Unknown coherence filter.');
  const rawClasses=get('classes'),classification=rawClasses===null?[...CLASSIFICATION_GROUPS]:rawClasses.split(',');
  if(!classification.length||new Set(classification).size!==classification.length||classification.some(k=>!CLASSIFICATION_GROUPS.includes(k)))throw Error('Invalid classification groups.');
  return {mode,query:A?encode(A):'',vertices,order,occupancy:occupancy===null?null:occupancy.trim(),
    connected:flag('connected'),coconnected:flag('coconnected'),primitive:group!=='imprimitive',imprimitive:group!=='primitive',
    nonhomogeneous:flag('nonhomogeneous'),coherence,classification:CLASSIFICATION_GROUPS.filter(k=>classification.includes(k))};
}
export function buildSearchURL(base,s){
  const url=new URL(base);url.search='';
  const p=url.searchParams;
  if(s.mode==='host'){
    p.set('host',s.query);
    if(s.vertices!==null&&s.vertices!==undefined)p.set('vertices',s.vertices.join(','));
  }else{
    if(s.mode==='extension')p.set('query',s.query);
    if(s.order){p.set('min',String(s.order[0]));p.set('max',String(s.order[1]));}
    if(s.occupancy!==null&&s.occupancy!==undefined)p.set('occupancy',s.occupancy);
  }
  if(s.connected)p.set('connected','1');
  if(s.coconnected)p.set('coconnected','1');
  if(s.primitive!==s.imprimitive)p.set('group',s.primitive?'primitive':'imprimitive');
  if(s.nonhomogeneous)p.set('nonhomogeneous','1');
  if(s.coherence!=='all')p.set('coherence',s.coherence);
  if(s.classification.length!==CLASSIFICATION_GROUPS.length)p.set('classes',CLASSIFICATION_GROUPS.filter(k=>s.classification.includes(k)).join(','));
  return url;
}
