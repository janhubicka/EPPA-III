// Catalogue-only bounds for coherent EPPA, including exact negative certificates.
import fs from 'node:fs/promises';
import path from 'node:path';
import {pathToFileURL} from 'node:url';
import assert from 'node:assert/strict';
const [site,out,source]=process.argv.slice(2);
assert(site&&out&&/^[0-9a-f]{40}$/.test(source));
const imp=f=>import(pathToFileURL(path.resolve(site,f)).href);
const {decode,encode,coherent,budget}=await imp('core.mjs');
const {openCompactOrder}=await imp('compact-browse.mjs');
const {classTable,graph6For,smallMask,twinClasses,visitSubsets,statusFor,validateData}=await imp('eppa-numbers-model.mjs');
const read=async f=>JSON.parse(await fs.readFile(path.join(site,f),'utf8'));
const ordinary=validateData(await read('eppa-numbers-data.json'));
const registry=await read('compact-catalogue/index.json');
const aux=await read('auxiliary/index.json');
const reg={url:pathToFileURL(path.resolve(site,'compact-catalogue/index.json')),orders:registry.orders};
const fetcher=async u=>new Response(await fs.readFile(u));
const tables=Array.from({length:6},(_,i)=>classTable(i+1));
const rows=ordinary.graphs.map(r=>({n:r.n,graph6:r.graph6,ordinaryLower:statusFor(ordinary,r,Math.max(...ordinary.publishedOrders)).lower,checks:{}}));
const byCode=new Map(rows.map(r=>[r.graph6,r]));
const scanned=[];
const complement=r=>{const t=tables[r.n-1],A=decode(r.graph6),m=smallMask(A,Array.from({length:r.n},(_,i)=>i));return byCode.get(graph6For(r.n,t.canon[m^(t.canon.length-1)]));};
const positive=r=>Object.values(r.checks).some(x=>x.status==='yes');
const deadline=Date.now()+18*60*1000;
const save=async()=>fs.writeFile(out,JSON.stringify({schema:'coherent-eppa-numbers-v1',sourcePagesCommit:source,ordinarySource:ordinary.sourcePagesCommit,scannedOrders:scanned,graphs:rows})+'\n');
for(let h=1;h<=39;h++){
 if(Date.now()>deadline)break;
 const spec=registry.orders[h],cert=aux.orders.find(x=>x.order===h),oc=ordinary.scannedOrders.find(x=>x.order===h);
 assert(spec&&cert&&oc&&spec.records===cert.records&&spec.records===oc.hosts&&spec.source_sha256===oc.source_sha256&&spec.source_sha256===cert.source_sha256);
 const active=rows.filter(r=>r.n<=h&&r.ordinaryLower<=h&&!positive(r));
 if(!active.length)continue;
 const wanted=new Map(active.map(r=>[r.graph6,r])),results=new Map();
 const end=Math.min(deadline,Date.now()+150000);
 let examined=0,complete=true,checks=0;
 const reader=await openCompactOrder(reg,h,fetcher);
 assert(reader&&reader.index.length===5*spec.records);
 for(let id=0;id<spec.records;id++){
   if(Date.now()>end){complete=false;break;}
   const k=5*id,max=reader.index[k];
   assert(reader.index[k+1]===1&&(reader.index[k+2]&1)&&max>=1&&max<=h);
   if(active.every(r=>results.get(r.graph6)?.status==='yes')){examined=spec.records;break;}
   examined++;
   if(!active.some(r=>r.n<=max&&results.get(r.graph6)?.status!=='yes'))continue;
   const record=await reader.detail(id);
   assert(record.status==='complete'&&record.order===h&&record.minimum_vertices===1);
   assert.equal(Math.max(...record.witnesses.map(w=>w.selected_vertices.length)),max);
   const A=decode(record.host_graph6),groups=twinClasses(A),tested=new Set();
   assert.equal(A.length,h);
   for(const w of record.witnesses){
     const S=new Set(w.selected_vertices);
     // Only collapse twins of the HOST, not twins of the selected graph.
     // Permutations within these classes are genuine host automorphisms.
     const restricted=groups.map(g=>g.filter(v=>S.has(v))).filter(g=>g.length);
     for(const t of tables){
       if(t.n>S.size||!active.some(r=>r.n===t.n&&results.get(r.graph6)?.status!=='yes'))continue;
       visitSubsets(restricted,t.n,V=>{
         if(Date.now()>end){complete=false;return true;}
         const v=[...V].sort((a,b)=>a-b),key=v.join(',');
         if(tested.has(key))return false;
         tested.add(key);
         const code=graph6For(t.n,t.canon[smallMask(A,v)]);
         if(!wanted.has(code)||results.get(code)?.status==='yes')return false;
         // All subsets of a certified ordinary maximal selection are EPPA.
         const check=coherent(A,v,record.generators||[],true,budget(150,1000000),80000);
         checks++;
         assert(['yes','no','unknown'].includes(check.status));
         if(check.status==='yes')results.set(code,{status:'yes',witness:{order:h,host:record.host_graph6,vertices:v},reason:check.reason});
         else if(check.status==='unknown')results.set(code,{status:'unknown'});
         // A negative on just one embedding never rules out its graph.
         return false;
       });
       if(!complete)break;
     }
     if(!complete)break;
   }
   if(!complete)break;
 }
 // Only a complete host sweep may certify absence. Unknowns block negatives.
 for(const r of active){
   const value=results.get(r.graph6)??{status:complete?'no':'unknown'};
   r.checks[h]=value;
 }
 // Coherence and ordinary EPPA both transport under complementation.
 for(const r of active){
   const other=complement(r);assert(other);
   if(other===r)continue;
   const a=r.checks[h],b=other.checks[h];
   if(!b)continue;
   assert(!(a.status==='yes'&&b.status==='no'||a.status==='no'&&b.status==='yes'),'Complement contradiction');
   if(a.status==='yes'&&b.status!=='yes'){
     const A=decode(a.witness.host),host=encode(A.map((row,i)=>row.map((v,j)=>i!==j&&!v)));
     const vertices=a.witness.vertices,t=tables[other.n-1];
     assert.equal(graph6For(other.n,t.canon[smallMask(decode(host),vertices)]),other.graph6);
     other.checks[h]={...a,witness:{order:h,host,vertices}};
   }else if(a.status==='no'&&b.status==='unknown')other.checks[h]={status:'no'};
 }
 scanned.push({order:h,hosts:spec.records,examined,complete,checks,source_sha256:spec.source_sha256});
 await save();
 console.log('COHERENT_ORDER',h,JSON.stringify({complete,examined,checks,yes:active.filter(r=>r.checks[h].status==='yes').length,no:active.filter(r=>r.checks[h].status==='no').length,unknown:active.filter(r=>r.checks[h].status==='unknown').length}));
}
assert(scanned.length>0);
await save();
