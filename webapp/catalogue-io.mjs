// Browser-only shards; archival catalogue JSONL stays immutable.
const pad=n=>String(n).padStart(2,'0');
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
async function readPart(url,n,count=null,bucket=null,buckets=null){
  const r=await fetch(url);
  if(!r.ok)throw Error('Catalogue order '+n+' file unavailable ('+r.status+'): '+url);
  const rows=(await r.text()).split('\n').filter(Boolean).map(JSON.parse);
  if(count!==null&&(rows.length!==count||rows.some(r=>r.order!==n||bucketFor(r.host_graph6,buckets)!==bucket)))
    throw Error('Incomplete or misplaced browser shard for order '+n);
  return rows;
}
async function shard(base,n,spec,j){
  if(spec.counts[j]===0)return [];
  return readPart(base+'/../browser-catalogue/'+pad(n)+'/'+String(j).padStart(3,'0')+'.jsonl',n,spec.counts[j],j,spec.buckets);
}
export async function* recordParts(base,n,spec,preferred=null){
  if(!spec){
    let rows=await readPart(base+'/eppa'+pad(n)+'.jsonl',n);
    let exact=false;
    if(preferred!==null){const found=rows.find(r=>r.host_graph6===preferred);if(found){rows=[found];exact=true;}}
    yield {rows,part:1,total:1,exact};return;
  }
  const ids=Array.from({length:spec.buckets},(_,i)=>i).filter(i=>spec.counts[i]>0);
  let first=-1,initial=[];
  if(preferred!==null){
    first=bucketFor(preferred,spec.buckets);initial=await shard(base,n,spec,first);
    const found=initial.find(r=>r.host_graph6===preferred);
    if(found){yield {rows:[found],part:1,total:1,exact:true};return;}
    // A differently labelled isomorphic query still requires a full search.
    if(ids.includes(first)){ids.splice(ids.indexOf(first),1);ids.unshift(first);}
  }
  for(let i=0;i<ids.length;i+=4){
    const parts=await Promise.all(ids.slice(i,i+4).map(j=>j===first?initial:shard(base,n,spec,j)));
    for(let k=0;k<parts.length;k++)yield {rows:parts[k],part:i+k+1,total:ids.length};
  }
}
export async function exactRecord(base,n,spec,code){
  const rows=spec?await shard(base,n,spec,bucketFor(code,spec.buckets)):await readPart(base+'/eppa'+pad(n)+'.jsonl',n);
  return rows.find(r=>r.host_graph6===code);
}
