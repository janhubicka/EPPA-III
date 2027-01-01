// Invert all maximal ordinary EPPA selections, including coherent proper
// subsets of noncoherent/unknown maxima. EPPA gives ambient transports
// between any two isomorphic subsets of the SAME maximal selection.
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import path from 'node:path';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
import {classTable,graph6For,smallMask,twinClasses,visitSubsets,canonicalGraph6,validateData,reportFor} from '../webapp/eppa-numbers-model.mjs';
import {coherentBounds,validateCoherentData} from '../webapp/coherent-numbers-model.mjs';
import {gapDecide} from './residual-coherence-gap.mjs';
const [site,ordinaryPath,out,source,seconds='3600']=process.argv.slice(2);
assert(site&&ordinaryPath&&out&&/^[a-f0-9]{40}$/.test(source));
const root=path.resolve(site),fromSite=name=>import(pathToFileURL(path.join(root,name)).href);
const {openCompactOrder}=await fromSite('compact-browse.mjs');
const {decode,encode,complement,coherent,budget,mask}=await fromSite('core.mjs');
const read=async p=>JSON.parse(await fs.readFile(p,'utf8'));
const ordinary=validateData(await read(ordinaryPath)),registry=await read(path.join(root,'compact-catalogue/index.json'));
const reg={orders:registry.orders,url:pathToFileURL(path.join(root,'compact-catalogue/index.json'))};
const fetcher=async u=>new Response(await fs.readFile(u));
const tables=Array.from({length:6},(_,i)=>classTable(i+1));
const tableByN=n=>tables[n-1],key=(A,v)=>graph6For(v.length,tableByN(v.length).canon[smallMask(A,v)]);
const ordinaryByCode=new Map(ordinary.graphs.map(r=>[r.graph6,r]));
const rows=ordinary.graphs.map(({n,graph6})=>({n,graph6,checks:{}})),byCode=new Map(rows.map(r=>[r.graph6,r]));
const compCode=code=>canonicalGraph6(complement(decode(code)),tableByN(decode(code).length));
const comps=new Map(rows.map(r=>[r.graph6,compCode(r.graph6)]));
const scanned=[],firstYes=new Set(),oldScan=new Set(ordinary.scannedOrders.map(x=>x.order));
const end=Date.now()+Number(seconds)*1000,exampleCap=32;
let subsetTests=0,gapCalls=0;
const hash=x=>createHash('sha256').update(JSON.stringify(x)).digest('hex');
function saveData(){
  return {schema:'coherent-eppa-numbers-v2',ordinarySource:ordinary.sourcePagesCommit,sourcePagesCommit:source,
    scannedOrders:scanned,graphs:rows,exampleCap,method:'all relevant isomorphism types in every maximal selection; exact marked-set splitting or hereditary certificate'};
}
async function save(){
  const d=saveData();validateCoherentData(d,ordinary,decode,canonicalGraph6);
  await fs.writeFile(out+'.tmp',JSON.stringify(d)+'\n');await fs.rename(out+'.tmp',out);
}
function invertWitness(w){
  return {...w,host:encode(complement(decode(w.host))),method:'complement-transport'};
}
function addResult(res,code,w){
  const x=res.get(code);assert(x);
  if(!x.hosts.has(w.host)){
    x.hosts.add(w.host);
    if(x.examples.length<exampleCap)x.examples.push(w);
  }
}
for(const h of ordinary.publishedOrders){
  if(Date.now()>=end)break;
  const targets=rows.filter(r=>r.n<=h&&!firstYes.has(r.graph6));
  if(!targets.length)break;
  const spec=registry.orders[h];assert(spec&&spec.records>0);
  // The ordinary reverse index scanned all hosts at these orders. Before
  // the first ordinary hit, a coherent hit is impossible as well.
  const impossible=r=>oldScan.has(h)&&(!ordinaryByCode.get(r.graph6).witness||ordinaryByCode.get(r.graph6).witness.order>h);
  const todo=targets.filter(r=>!impossible(r)),wanted=new Set(todo.map(r=>r.graph6));
  const state=new Map(todo.map(r=>[r.graph6,{hosts:new Set(),examples:[],unknownHosts:0}]));
  let examined=0,qualifying=0,complete=true;const started=Date.now();
  if(!todo.length)examined=spec.records;
  else {
    const reader=await openCompactOrder(reg,h,fetcher);assert(reader&&reader.index.length===5*spec.records);
    if(reader.enableSharedCoherence)await reader.enableSharedCoherence();
    const minN=Math.min(...todo.map(r=>r.n)),sizes=[...new Set(todo.map(r=>r.n))].sort((a,b)=>a-b);
    for(let id=0;id<spec.records;id++){
      if((id&4095)===0&&Date.now()>=end){complete=false;break;}
      const k=5*id,max=reader.index[k];
      assert(reader.index[k+1]===1&&(reader.index[k+2]&1)&&max>=1&&max<=h,'invalid ordinary index');
      if(max<minN){examined++;continue;}
      qualifying++;
      const item=await reader.detailWithFacts(id),r=item.record;
      assert(r.order===h&&r.status==='complete'&&r.minimum_vertices===1&&Math.max(...r.witnesses.map(w=>w.selected_vertices.length))===max);
      const A=decode(r.host_graph6),known=item.maximalCoherence??(reader.allSelectionsCoherent?r.witnesses.map(()=>'yes'):r.witnesses.map(()=>'unknown'));
      assert(known.length===r.witnesses.length);
      const hostYes=new Map(),hostUnknown=new Set(),pending=new Map(),masks=new Map();
      for(const [wi,w] of r.witnesses.entries()){
        const ws=w.selected_vertices,sub=decode(w.subgraph_graph6),groups=twinClasses(sub),seen=new Set();
        assert(sub.length===ws.length&&['yes','no','unknown'].includes(known[wi]));
        for(const n of sizes){
          if(n>ws.length)continue;
          visitSubsets(groups,n,vs=>{
            const code=key(sub,vs);
            if(!wanted.has(code)||seen.has(code)||hostYes.has(code))return false;
            seen.add(code);
            const vertices=vs.map(i=>ws[i]).sort((a,b)=>a-b);
            assert.equal(key(A,vertices),code);
            const w0={order:h,host:r.host_graph6,vertices};
            // Hereditary positive; a negative applies only to the very
            // same maximal mark, not to a smaller induced graph.
            if(known[wi]==='yes'||vertices.length===1){hostYes.set(code,{...w0,method:'hereditary-certificate'});return false;}
            if(vertices.length===ws.length&&known[wi]==='no')return false;
            const S=mask(vertices);
            if(!masks.has(S))masks.set(S,{code,w:w0});
            return false;
          });
        }
      }
      for(const [S,x] of masks){
        if(hostYes.has(x.code))continue;
        subsetTests++;
        const test=coherent(A,x.w.vertices,r.generators,true,budget(80,150000),10000);
        if(test.status==='yes')hostYes.set(x.code,{...x.w,method:'exact-restriction'});
        else if(test.status==='unknown')pending.set(S,x);
        else assert.equal(test.status,'no');
      }
      const marks=[...pending].filter(([,x])=>!hostYes.has(x.code)).map(([S])=>S);
      if(marks.length){
        if(Date.now()<end){
          gapCalls++;
          const ret=gapDecide(h,r.generators,marks,new Map(),Math.min(10000,Math.max(100, end-Date.now())));
          for(const S of marks){
            const x=pending.get(S),s=ret.results.get(S)??'unknown';
            if(s==='yes')hostYes.set(x.code,{...x.w,method:'exact-GAP-restriction'});
            else if(s==='unknown')hostUnknown.add(x.code);
          }
        }else for(const S of marks)hostUnknown.add(pending.get(S).code);
      }
      for(const [code,w] of hostYes)addResult(state,code,w);
      for(const code of hostUnknown)if(!hostYes.has(code))state.get(code).unknownHosts++;
      examined++;
      if(qualifying%1000===0)console.log('COHERENT_PROGRESS',h,id,qualifying,subsetTests,gapCalls,Math.round((Date.now()-started)/1000));
    }
  }
  if(examined!==spec.records)complete=false;
  const aux=spec.auxiliary;
  scanned.push({order:h,hosts:spec.records,examined,qualifying,complete,source_sha256:spec.source_sha256,
    profile_sha256:aux?.shared_profiles?.payload.sha256??null,action_certificate_sha256:aux?.coherence_certificate?hash(aux.coherence_certificate):null});
  for(const r of targets){
    const x=state.get(r.graph6);
    if(x?.examples.length)r.checks[h]={status:'yes',witness:x.examples[0],examples:x.examples,certifiedHosts:x.hosts.size,unknownHosts:x.unknownHosts,hostListComplete:complete&&x.unknownHosts===0&&x.hosts.size===x.examples.length};
    else r.checks[h]={status:complete&&(impossible(r)||x.unknownHosts===0)?'no':'unknown'};
  }
  // Complement invariance is exact. Never discard a known positive; a
  // disagreement of two definite answers is an audit error.
  for(const r of targets){
    const t=byCode.get(comps.get(r.graph6)),a=r.checks[h],b=t.checks[h];
    if(!b)continue;
    assert(a.status==='unknown'||b.status==='unknown'||a.status===b.status,'complement coherence disagreement');
    if(a.status==='unknown'&&b.status==='yes'){
      const examples=b.examples.map(invertWitness);
      r.checks[h]={...b,witness:examples[0],examples,hostListComplete:false};
    }else if(a.status==='unknown'&&b.status==='no'&&complete)r.checks[h]={status:'no'};
  }
  for(const r of targets)if(r.checks[h].status==='yes')firstYes.add(r.graph6);
  await save();
  console.log('COHERENT_ORDER',h,JSON.stringify({hosts:spec.records,examined,qualifying,complete,firstYes:firstYes.size,subsetTests,gapCalls,seconds:Math.round((Date.now()-started)/1000)}));
  if(!complete)break;
}
await save();
const result=saveData(),map=validateCoherentData(result,ordinary,decode,canonicalGraph6),limit=Math.max(...ordinary.publishedOrders);
for(let n=1;n<=6;n++){
  const o=reportFor(ordinary,n,limit),c=o.rows.map(r=>({...r,c:coherentBounds(r,map.get(r.graph6),limit)}));
  console.log('COHERENT_NUMBER_RESULT',JSON.stringify({n,ordinary:[o.lower,o.upper],coherent:[Math.max(...c.map(r=>r.c.lower)),c.every(r=>r.c.upper!==null)?Math.max(...c.map(r=>r.c.upper)):null],exact:c.filter(r=>r.c.exact).length,separations:c.filter(r=>r.c.strict).map(r=>[r.graph6,r.lower,r.upper,r.c.lower,r.c.upper]),unknown:c.filter(r=>!r.c.exact).length}));
}
