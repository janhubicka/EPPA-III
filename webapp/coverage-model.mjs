// Read-only summary of the published manifests, with explicit gaps.
// This validates metadata consistency, not the graph payloads themselves.
const nat=n=>Number.isSafeInteger(n)&&n>=0;
export const isDigest=s=>typeof s==='string'&&/^[a-f0-9]{64}$/.test(s);
export const isRevision=s=>typeof s==='string'&&/^[a-f0-9]{40}$/.test(s);
function require(ok,message){if(!ok)throw Error(message);}
const sum=(rows,key)=>rows.reduce((a,r)=>a+r[key],0);
export function coverageModel(catalogue,analysis){
  require(catalogue?.schema==='eppa-catalogue-index-v1'&&analysis?.schema==='eppa-obstacles-v2','Unsupported census manifest format.');
  const c=catalogue.orders,a=analysis.orders;
  require(Array.isArray(c)&&c.length>0&&Array.isArray(a)&&a.length===c.length,'Inconsistent published order coverage.');
  require(catalogue.complete===true,'Published catalogue is not marked complete.');
  const published=[];
  let last=0;
  for(let i=0;i<c.length;i++){
    const x=c[i],y=a[i],n=x.order;
    require(Number.isSafeInteger(n)&&n>last&&n<=37&&y.order===n,'Invalid or inconsistent order coverage.');
    require(nat(x.hosts)&&x.hosts>0&&x.hosts===y.hosts&&x.statuses?.complete===x.hosts&&Object.keys(x.statuses).length===1&&JSON.stringify(x.min_vertices)==='[1]','Incomplete ordinary EPPA census at order '+n+'.');
    require(nat(y.both_connected)&&y.both_connected<=x.hosts&&nat(y.obstacle_orbits)&&nat(y.strict_orbits)&&y.strict_orbits<=y.obstacle_orbits,'Invalid analysis counts at order '+n+'.');
    require(x.file==='eppa'+String(n).padStart(2,'0')+'.jsonl'&&isDigest(x.sha256),'Invalid original catalogue digest at order '+n+'.');
    if(x.expansion_data_commit!==undefined)require(isRevision(x.expansion_data_commit),'Invalid expansion input revision.');
    published.push({order:n,graphs:x.hosts,both:y.both_connected,obstacles:y.obstacle_orbits,strict:y.strict_orbits,sensitive:y.obstacle_orbits-y.strict_orbits,sha256:x.sha256,expansion:x.expansion_data_commit??null});
    last=n;
  }
  const byOrder=new Map(published.map(r=>[r.order,r]));
  const rows=Array.from({length:last},(_,i)=>byOrder.get(i+1)??{order:i+1});
  const gaps=rows.filter(r=>r.graphs===undefined).map(r=>r.order);
  const prefix=gaps.length?gaps[0]-1:last;
  require(JSON.stringify(catalogue.missing_orders??[])===JSON.stringify(gaps),'Inconsistent missing orders.');
  require((catalogue.complete_through??last)===prefix,'Inconsistent consecutive coverage.');
  const totals=Object.fromEntries(['graphs','both','obstacles','strict','sensitive'].map(k=>[k,sum(published,k)]));
  require(Object.values(totals).every(nat),'Invalid aggregate count.');
  return {rows,published,gaps,prefix,largest:last,totals};
}
export function coverageCSV(model){
  const lines=['order,status,graphs,connected_and_coconnected,minimal_obstacle_orbits,strict_orbits,embedding_sensitive_orbits,catalogue_sha256'];
  for(const r of model.rows)lines.push(r.graphs===undefined?[r.order,'unpublished','','','','','',''].join(','):[r.order,'complete',r.graphs,r.both,r.obstacles,r.strict,r.sensitive,r.sha256].join(','));
  return lines.join('\n')+'\n';
}
