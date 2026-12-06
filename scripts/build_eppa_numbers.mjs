// Invert the immutable complete ordinary catalogue, in increasing host order.
import fs from 'node:fs/promises';
import path from 'node:path';
import {pathToFileURL} from 'node:url';
import assert from 'node:assert/strict';
import {MAX_SMALL,CLASS_COUNTS,classTable,graph6For,smallMask,twinClasses,visitSubsets,reportFor,validateData} from '../webapp/eppa-numbers-model.mjs';
const [site,out,source]=process.argv.slice(2);assert(site&&out&&/^[0-9a-f]{40}$/.test(source));
const fromSite=name=>import(pathToFileURL(path.resolve(site,name)).href);
const {openCompactOrder}=await fromSite('compact-browse.mjs');
const {decode,encode,induced}=await fromSite('core.mjs');
const read=async p=>JSON.parse(await fs.readFile(path.join(site,p),'utf8'));
const registry=await read('compact-catalogue/index.json'),legacy=await read('catalogue/index.json'),extra=await read('large-ordinary.json');
assert.equal(registry.schema,'eppa-compact-registry-v1');assert.equal(legacy.complete,true);
const coverage=new Map([...legacy.orders,...extra.orders].map(x=>[x.order,x]));
assert.equal(coverage.size,Object.keys(registry.orders).length);
const published=[...coverage.keys()].sort((a,b)=>a-b);
for(const n of published){
  const c=coverage.get(n),r=registry.orders[n];assert.equal(r.order,n);assert.equal(r.records,c.hosts);assert.equal(r.source_sha256,c.sha256);
  assert(c.scope==='ordinary-eppa-complete'?c.complete===true:c.statuses.complete===c.hosts&&Object.keys(c.statuses).length===1&&JSON.stringify(c.min_vertices)==='[1]');
}
const reg={url:pathToFileURL(path.resolve(site,'compact-catalogue/index.json')),orders:registry.orders};
const fetcher=async u=>new Response(await fs.readFile(u));
const tables=Array.from({length:MAX_SMALL},(_,i)=>classTable(i+1)),found=tables.map(()=>new Map()),seen=new Set(),scanned=[];
function data(){
 const graphs=tables.flatMap((t,i)=>t.reps.map(mask=>({n:t.n,graph6:graph6For(t.n,mask),edges:mask.toString(2).replace(/0/g,'').length,witness:found[i].get(mask)??null})));
 return {schema:'eppa-numbers-v1',maxGraphOrder:MAX_SMALL,sourcePagesCommit:source,publishedOrders:published,scannedOrders:scanned,graphs};
}
async function save(){
 const d=validateData(data());await fs.writeFile(out,JSON.stringify(d)+'\n');return d;
}
function unfinished(){return tables.filter((t,i)=>found[i].size<t.reps.length);}
for(const h of published){
  const targets=unfinished();if(!targets.length)break;
  const reader=await openCompactOrder(reg,h,fetcher);assert(reader&&reader.index.length===5*reader.manifest.records);
  let qualifying=0,checked=0;const start=Date.now();
  const n=reader.manifest.records;
  // Scan the certified witness size index for every host, without decompressing
  // records which cannot contain any still-unresolved graph.
  for(let id=0;id<n;id++){
    const k=5*id,max=reader.index[k];assert(reader.index[k+1]===1&&(reader.index[k+2]&1)&&max>=1&&max<=h);
    const todo=unfinished();if(!todo.length)continue;
    if(max<todo[0].n)continue;
    qualifying++;
    const row=await reader.detail(id);
    assert.equal(row.order,h);assert.equal(row.status,'complete');assert.equal(row.minimum_vertices,1);
    assert.equal(Math.max(...row.witnesses.map(w=>w.selected_vertices.length)),max);
    checked++;
    for(const w of row.witnesses){
      const ws=w.selected_vertices,code=w.subgraph_graph6;
      if(ws.length<todo[0].n||seen.has(code))continue;
      seen.add(code);const A=decode(code);assert.equal(A.length,ws.length);
      const groups=twinClasses(A);
      for(const t of unfinished()){
        if(t.n>A.length)continue;
        const f=found[t.n-1];
        visitSubsets(groups,t.n,vs=>{
          const mask=t.canon[smallMask(A,vs)];
          if(!f.has(mask)){
            const vertices=vs.map(i=>ws[i]).sort((a,b)=>a-b);
            // Check the precise original host labels used by the public link.
            assert.equal(t.canon[smallMask(decode(row.host_graph6),vertices)],mask);
            f.set(mask,{order:h,host:row.host_graph6,vertices});
          }
          return f.size===t.reps.length;
        });
      }
    }
  }
  scanned.push({order:h,hosts:n,qualifying,checked,source_sha256:registry.orders[h].source_sha256});
  assert.equal(qualifying,checked);
  const d=await save();
  console.log('INVERSE_EPPA_ORDER',h,'hosts',n,'details',checked,'classes',found.map(f=>f.size),'seconds',(Date.now()-start)/1000);
  if(h===27){
    assert.deepEqual(found.map(f=>f.size),[1,2,4,11,34,112],'Independent local reverse-census checkpoint mismatch');
    assert.equal(reportFor(d,5,27).upper,27);
  }
}
const d=await save();
for(const t of tables){
  const f=found[t.n-1],full=(1<<t.es.length)-1;
  for(const m of t.reps){const a=f.get(m),b=f.get(t.canon[m^full]);assert.equal(a?.order,b?.order,'Complement number disagreement');}
  const r=reportFor(d,t.n,Math.max(...published));
  console.log('EPPA_NUMBER_RESULT',JSON.stringify({n:t.n,total:r.total,exact:r.exact,covered:r.covered,lower:r.lower,upper:r.upper,unresolved:r.rows.filter(x=>x.kind!=='exact').map(x=>[x.graph6,x.lower,x.upper])}));
}
