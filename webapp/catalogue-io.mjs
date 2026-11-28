// Browser-only shards; archival catalogue JSONL stays immutable.
const pad=n=>String(n).padStart(2,'0');
// GitHub Pages serves .gz files as ordinary static payloads. If a server
// applies HTTP Content-Encoding instead, fetch may already have decoded them.
export async function loadStorage(base){
  const r=await fetch(new URL('../site-storage.json',base+'/'),{cache:'no-cache'});
  if(r.status===404)return false;
  if(!r.ok)throw Error('Cannot read catalogue storage manifest ('+r.status+')');
  const m=await r.json();
  if(m.schema!=='eppa-site-gzip-v1'||m.codec!=='gzip')throw Error('Unsupported catalogue storage format');
  if(typeof DecompressionStream!=='function')throw Error('This browser does not support gzip decompression; please use a current browser.');
  return true;
}
export async function readDataText(url,packed=false){
  const path=String(url)+(packed?'.gz':'');
  const r=await fetch(path);
  if(!r.ok)throw Error('Cannot read '+path+' ('+r.status+')');
  if(!packed)return r.text();
  const bytes=new Uint8Array(await r.arrayBuffer());
  if(bytes[0]===0x1f&&bytes[1]===0x8b){
    try{return await new Response(new Blob([bytes]).stream().pipeThrough(new DecompressionStream('gzip'))).text();}
    catch(e){throw Error('Invalid gzip payload: '+path+' ('+e.message+')');}
  }
  if((r.headers.get('Content-Encoding')||'').toLowerCase().split(',').some(s=>s.trim()==='gzip'))
    return new TextDecoder('utf-8',{fatal:true}).decode(bytes);
  throw Error('Missing gzip header: '+path);
}
export async function readDataJSON(url,packed=false){return JSON.parse(await readDataText(url,packed));}
export function bucketFor(code,count){
  let h=2166136261;
  for(let i=0;i<code.length;i++)h=Math.imul(h^code.charCodeAt(i),16777619)>>>0;
  return h%count;
}
export async function loadShardIndex(base,manifest){
  const r=await fetch(base+'/../browser-catalogue/index.json',{cache:'no-cache'});
  if(r.status===404)return {};
  if(!r.ok)throw Error('Cannot read browser catalogue index ('+r.status+')');
  const index=await r.json();
  if(index.schema!=='eppa-browser-shards-v1'||!index.orders||typeof index.orders!=='object')throw Error('Invalid browser catalogue index');
  for(const [n,s] of Object.entries(index.orders)){
    const o=manifest.orders.find(o=>String(o.order)===n);
    if(!o||s.source_sha256!==o.sha256||!Number.isInteger(s.buckets)||s.buckets<1||s.buckets>1024||
       !Array.isArray(s.counts)||s.counts.length!==s.buckets||s.counts.some(c=>!Number.isSafeInteger(c)||c<0)||
       s.counts.reduce((a,b)=>a+b,0)!==o.hosts)throw Error('Invalid browser shard coverage for order '+n);
  }
  return index.orders;
}
async function readPart(url,n,count=null,bucket=null,buckets=null,packed=false){
  const rows=(await readDataText(url,packed)).split('\n').filter(Boolean).map(JSON.parse);
  if(count!==null&&(rows.length!==count||rows.some(r=>r.order!==n||bucketFor(r.host_graph6,buckets)!==bucket)))
    throw Error('Incomplete or misplaced browser shard for order '+n);
  return rows;
}
async function shard(base,n,spec,j,packed){
  if(spec.counts[j]===0)return [];
  return readPart(base+'/../browser-catalogue/'+pad(n)+'/'+String(j).padStart(3,'0')+'.jsonl',n,spec.counts[j],j,spec.buckets,packed);
}
export async function* recordParts(base,n,spec,preferred=null,packed=false){
  if(!spec){
    let rows=await readPart(base+'/eppa'+pad(n)+'.jsonl',n,null,null,null,packed);
    let exact=false;
    if(preferred!==null){const found=rows.find(r=>r.host_graph6===preferred);if(found){rows=[found];exact=true;}}
    yield {rows,part:1,total:1,exact};return;
  }
  const ids=Array.from({length:spec.buckets},(_,i)=>i).filter(i=>spec.counts[i]>0);
  let first=-1,initial=[];
  if(preferred!==null){
    first=bucketFor(preferred,spec.buckets);initial=await shard(base,n,spec,first,packed);
    const found=initial.find(r=>r.host_graph6===preferred);
    if(found){yield {rows:[found],part:1,total:1,exact:true};return;}
    // A differently labelled isomorphic query still requires a full search.
    if(ids.includes(first)){ids.splice(ids.indexOf(first),1);ids.unshift(first);}
  }
  for(let i=0;i<ids.length;i+=4){
    const parts=await Promise.all(ids.slice(i,i+4).map(j=>j===first?initial:shard(base,n,spec,j,packed)));
    for(let k=0;k<parts.length;k++)yield {rows:parts[k],part:i+k+1,total:ids.length};
  }
}
export async function exactRecord(base,n,spec,code,packed=false){
  const rows=spec?await shard(base,n,spec,bucketFor(code,spec.buckets),packed):await readPart(base+'/eppa'+pad(n)+'.jsonl',n,null,null,null,packed);
  return rows.find(r=>r.host_graph6===code);
}
