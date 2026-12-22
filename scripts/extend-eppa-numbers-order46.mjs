// Incremental reverse audit for newly published order 46. Retain the previous
// reverse snapshot and coherent-index binding; record the extension separately.
import fs from 'node:fs/promises';
import path from 'node:path';
import assert from 'node:assert/strict';
import {pathToFileURL} from 'node:url';
const [site,source,mode]=process.argv.slice(2);
assert(site&&/^[a-f0-9]{40}$/.test(source)&&['availability','scan'].includes(mode));
const fromSite=name=>import(pathToFileURL(path.resolve(site,name)).href);
const {classTable,graph6For,smallMask,twinClasses,visitSubsets,validateData,reportFor,groupedReport,canonicalGraph6}=await fromSite('eppa-numbers-model.mjs');
const {decode}=await fromSite('core.mjs');
const {validateCoherentData,coherentReport}=await fromSite('coherent-numbers-model.mjs');
const read=async p=>JSON.parse(await fs.readFile(path.join(site,p),'utf8'));
const file='eppa-numbers-data.json',d=validateData(await read(file));
const original=structuredClone(d);
const registry=await read('compact-catalogue/index.json'),legacy=await read('catalogue/index.json'),extra=await read('large-ordinary.json');
assert.equal(registry.schema,'eppa-compact-registry-v1');assert.equal(legacy.complete,true);
assert.equal(extra.schema,'eppa-ordinary-extension-v1');
const coverage=new Map([...legacy.orders,...extra.orders].map(x=>[x.order,x]));
assert.equal(coverage.size,legacy.orders.length+extra.orders.length);
assert.equal(coverage.size,Object.keys(registry.orders).length);
const published=[...coverage.keys()].sort((a,b)=>a-b);
for(const n of published){
  const c=coverage.get(n),r=registry.orders[n];assert.equal(r.order,n);assert.equal(r.records,c.hosts);assert.equal(r.source_sha256,c.sha256);
  assert(c.scope==='ordinary-eppa-complete'?c.complete===true:c.statuses.complete===c.hosts&&Object.keys(c.statuses).length===1&&JSON.stringify(c.min_vertices)==='[1]');
}
assert(d.publishedOrders.every(n=>published.includes(n)));
for(const s of d.scannedOrders){const c=coverage.get(s.order);assert(c);assert.equal(s.hosts,c.hosts);assert.equal(s.source_sha256,c.sha256);assert.equal(s.qualifying,s.checked);}
const h=46,c=coverage.get(h),spec=registry.orders[h];
assert.equal(c.hosts,34333800);assert.equal(c.sha256,'fde2f0f4cb141be46f276bc220df0c6cabd78f869f986f2f0e553c428029c582');
assert.equal(c.source_commit,'88f43f90d5e1732a1805324aa2bfd94fc4c94685');assert.equal(spec.format,'orbital-v1');
d.publishedOrders=published;d.publicationPagesCommit=source;
if(mode==='scan'){
  assert(!d.scannedOrders.some(s=>s.order===h),'Order46 already scanned');
  assert(d.graphs.every(r=>r.witness===null||r.witness.order<h),'Must reconsider higher minima before increment');
  const tables=Array.from({length:6},(_,i)=>classTable(i+1));
  assert(d.graphs.filter(r=>!r.witness).every(r=>r.n===6));
  const pending=new Map(d.graphs.filter(r=>!r.witness).map(r=>[r.graph6,r])),seen=new Set(),t=tables[5];
  const {openOrbital}=await fromSite('orbital-reader.mjs');
  const url=pathToFileURL(path.resolve(site,'compact-catalogue',spec.file));
  const reader=await openOrbital(url,async u=>new Response(await fs.readFile(u)));
  assert.equal(reader.manifest.scope,'complete-semantic');assert.equal(reader.manifest.order,h);
  assert.equal(reader.manifest.records,c.hosts);assert.equal(reader.manifest.source_sha256,c.sha256);assert.equal(reader.manifest.source_commit,c.source_commit);
  let qualifying=0,checked=0;
  const n=reader.manifest.records,idx=reader.index;
  assert.equal(idx.length,5*n);
  for(let id=0;id<n;id++){
    const k=5*id,max=idx[k];assert(idx[k+1]===1&&(idx[k+2]&1)&&max>=1&&max<=h);
    if(max<6)continue;
    qualifying++;
    const row=await reader.detail(id);
    assert.equal(row.order,h);assert.equal(row.status,'complete');assert.equal(row.minimum_vertices,1);
    assert.equal(Math.max(...row.witnesses.map(w=>w.selected_vertices.length)),max);
    checked++;
    for(const w of row.witnesses){
      const ws=w.selected_vertices,code=w.subgraph_graph6;
      if(ws.length<6||seen.has(code)||!pending.size)continue;
      seen.add(code);const A=decode(code);assert.equal(A.length,ws.length);
      const groups=twinClasses(A);
      visitSubsets(groups,6,vs=>{
        const mask=t.canon[smallMask(A,vs)],key=graph6For(6,mask),target=pending.get(key);
        if(target){
          const vertices=vs.map(i=>ws[i]).sort((a,b)=>a-b);
          assert.equal(t.canon[smallMask(decode(row.host_graph6),vertices)],mask);
          target.witness={order:h,host:row.host_graph6,vertices};pending.delete(key);
          console.log('NEW_WITNESS',key,JSON.stringify(target.witness));
        }
        return !pending.size;
      });
    }
  }
  assert.equal(qualifying,checked);
  // Complete record counts alone are insufficient: complements must agree.
  const table=t,full=(1<<table.es.length)-1;
  for(const r of d.graphs.filter(r=>r.n===6)){
    const mask=smallMask(decode(r.graph6),[0,1,2,3,4,5]);
    const other=graph6For(6,table.canon[mask^full]);
    const comp=d.graphs.find(x=>x.graph6===other);
    assert(comp);assert.equal(r.witness?.order,comp.witness?.order);
  }
  const receipt={order:h,hosts:n,qualifying,checked,source_sha256:c.sha256,sourcePagesCommit:source};
  d.scannedOrders.push(receipt);d.scannedOrders.sort((a,b)=>a.order-b.order);
  console.log('ORDER46_REVERSE_AUDIT',JSON.stringify(receipt),'unresolved',JSON.stringify([...pending.keys()]));
}
for(const r of original.graphs){const next=d.graphs.find(x=>x.graph6===r.graph6);if(r.witness)assert.deepEqual(next,r);}
validateData(d);
assert.deepEqual(d.publishedOrders,Array.from({length:47},(_,i)=>i+1));
if(mode==='scan')assert.deepEqual(d.scannedOrders.map(s=>s.order),d.publishedOrders);
const tablesCache=new Map();
const canon=A=>{let t=tablesCache.get(A.length);if(!t){t=classTable(A.length);tablesCache.set(A.length,t);}return canonicalGraph6(A,t);};
const co=await read('coherent-eppa-numbers-data.json'),coMap=validateCoherentData(co,d,decode,canon);
for(const limit of [43,44,45,46,47])for(let n=1;n<=6;n++){
  const report=reportFor(d,n,limit);groupedReport(report,n,true);coherentReport(report,coMap,limit);
}
await fs.writeFile(path.join(site,file),JSON.stringify(d)+'\n');
if(mode==='scan'){
  const stats=[];
  for(let n=1;n<=6;n++){
    const r=reportFor(d,n,47),c=coherentReport(r,coMap,47);
    stats.push({n,ordinaryExact:r.exact,coherentExact:c.exact,strict:c.rows.filter(x=>x.strict).length,
      ordinaryLower:r.lower,ordinaryUpper:r.upper,coherentLower:c.lower,coherentUpper:c.upper,
      unresolvedOrdinary:r.rows.filter(x=>x.kind!=='exact').map(x=>[x.graph6,x.lower,x.upper]),
      possibleMaximizers:r.rows.filter(x=>x.upper===null||x.upper>=r.lower).map(x=>x.graph6),
      unresolvedCoherent:c.rows.filter(x=>!x.exact).map(x=>[x.graph6,x.lower,x.upper])});
  }
  const sr={schema:'eppa-order46-reverse-extension-v1',sourcePagesCommit:source,ordinary:d.scannedOrders,unchangedCoherentSource:co.sourcePagesCommit,stats};
  await fs.writeFile('order46-reverse-audit.json',JSON.stringify(sr,null,2)+'\n');
  console.log('ORDER46_REVERSE_RESULTS',JSON.stringify(stats));
}
console.log('PUBLISHED_ORDERS',published.join(','),'SCANNED_ORDERS',d.scannedOrders.map(s=>s.order).join(','));
