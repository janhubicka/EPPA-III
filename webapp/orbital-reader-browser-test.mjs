import assert from 'node:assert/strict';
import {chromium} from 'playwright';
import fs from 'node:fs/promises';
const [n='38']=process.argv.slice(2);
const browser=await chromium.launch({headless:true}),page=await browser.newPage({viewport:{width:1100,height:800}});
const requests=[],errors=[];
page.on('request',r=>requests.push(new URL(r.url()).pathname));
page.on('pageerror',e=>errors.push(e.message));
try{
  const base='http://127.0.0.1:8765/';
  await page.goto(base+'webapp/orbital-pilot.html');
  requests.length=0;
  const result=await page.evaluate(async({n,base})=>{
    const {openOrbital}=await import('./orbital-reader.mjs');
    const {indexAt}=await import('./compact-catalogue.mjs');
    const {decode,complement,encode}=await import('./core.mjs');
    const now=performance.now(),reader=await openOrbital(base+'result/full'+n+'/manifest.json');
    const m=reader.manifest;
    function ok(x,msg){if(!x)throw Error(msg);}
    const q={mode:'occupancy',querySize:null,required:1,connected:false,coconnected:false,primitive:true,imprimitive:true,nonhomogeneous:false,classMask:255,coherence:'all'};
    const all=reader.searchRuns(q);ok(all.total===m.records,'Full browse coverage');
    const selected=[0,1,25,4095,8191,m.records-2,m.records-1].filter(i=>i<m.records);
    // Compare the exact occupancy filters with the underlying index.
    const counts=[];
    for(const k of [1,Math.ceil(m.order/3),Math.ceil(m.order/2),m.order]){
      const r=reader.searchRuns({...q,required:k}),expected=Array.from({length:m.records},(_,i)=>reader.index[5*i]).filter(v=>v>=k).length;
      ok(r.total===expected,'Occupancy mismatch');counts.push([k,r.total]);
      if(r.total)selected.push(indexAt(r.runs,0),indexAt(r.runs,r.total-1));
    }
    const beforeDetails=performance.now();
    const seen=new Set(),details=[];
    for(const id of new Set(selected)){
      const a=await reader.detailWithFacts(id);
      ok(await reader.recipeId(a.recipe.action,a.recipe.mask,a.recipe.complement)===id,'Recipe lookup mismatch');
      const b=await reader.detail(id^1);
      ok(a.record.complement_graph6===b.host_graph6&&encode(complement(decode(a.record.host_graph6)))===b.host_graph6,'Bad complement');
      ok(a.record.witnesses.length===b.witnesses.length,'Complement witness mismatch');
      seen.add(id);details.push({id,recipe:a.recipe,maximum:Math.max(...a.record.witnesses.map(w=>w.selected_vertices.length)),graph6:a.record.host_graph6});
    }
    return {order:m.order,graphs:m.records,actions:m.actions,checked:seen.size,counts,details,openMs:beforeDetails-now,totalMs:performance.now()-now};
  },{n,base});
  assert.equal(result.order,Number(n));assert.equal(result.graphs,814216);
  assert(!requests.some(p=>p.includes('/catalogue/')||p.includes('/compact-catalogue/')||p.includes('/source/')),'Pilot loaded old graph data');
  assert(!requests.some(p=>p.endsWith('source-ordinals.bin.gz')),'Browse should not load provenance ordinals');
  const bytes=[...new Set(requests.filter(p=>p.includes('/result/full'+n+'/')))].reduce((acc,p)=>acc,0);
  assert.deepEqual(errors,[]);
  console.log('ORBITAL_BROWSER_VERIFIED',JSON.stringify({...result,details:undefined,requests:[...new Set(requests.filter(p=>p.includes('/result/full'+n+'/')))]}));
  await page.evaluate(async({n,base})=>{
    const {openOrbital}=await import('./orbital-reader.mjs');
    const reader=await openOrbital(base+'result/full'+n+'/manifest.json');
    const a=await reader.detailWithFacts(reader.manifest.records-1),source=await reader.sourceLocator(reader.manifest.records-1);
    if(!Number.isInteger(source.group)||![0,1].includes(source.orientation))throw Error('Missing source ordinal');
    document.querySelector('#message').textContent='Verified '+reader.manifest.records.toLocaleString()+' graphs in '+reader.manifest.actions+' actions. Source group '+source.group+'.';
  },{n,base});
}finally{await browser.close();}
