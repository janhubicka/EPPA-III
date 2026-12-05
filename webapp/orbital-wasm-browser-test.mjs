import assert from 'node:assert/strict';
import {chromium} from 'playwright';
const browser=await chromium.launch({headless:true}),page=await browser.newPage(),errors=[];
page.on('pageerror',e=>errors.push(e.message));
try{
  await page.goto('http://127.0.0.1:8765/webapp/orbital-pilot.html');
  const result=await page.evaluate(async()=>{
    const {openOrbital}=await import('./orbital-reader.mjs'),{lookupGraph6}=await import('./orbital-lookup.mjs'),{wasmBackend}=await import('./orbital-wasm-backend.mjs');
    const {default:createModule}=await import('./orbital-nauty.mjs'),{relabel}=await import('./compact-pairs.mjs');
    const backend=await wasmBackend(createModule),reader=await openOrbital(new URL('../result/full38/manifest.json',location.href));
    const m=reader.manifest,ids=new Set(),seen=new Set();
    for(const c of m.chunks)if(!seen.has(c.action)){seen.add(c.action);ids.add(2*c.first);ids.add(2*c.first+1);}
    for(let i=0;i<32;i++)ids.add(Math.floor(i*(m.records-1)/31));
    const n=m.order;let state=97294,max=0;
    for(const id of ids){const r=await reader.detail(id),p=Array.from({length:n},(_,i)=>i);
      for(let i=n-1;i>0;i--){state=(Math.imul(state,1664525)+1013904223)>>>0;const j=state%(i+1);[p[i],p[j]]=[p[j],p[i]];}
      const code=relabel(r.host_graph6,p),hit=await lookupGraph6(reader,code,backend);
      if(hit.status!=='found'||hit.id!==id||relabel(code,hit.archiveToQuery)!==r.host_graph6)throw Error('Wasm lookup failed: '+JSON.stringify({id,hit}));
      max=Math.max(max,hit.examined);
    }
    return {order:n,queries:ids.size,actions:seen.size,maxOrbit:max};
  });
  assert.equal(result.actions,13);assert.deepEqual(errors,[]);console.log('ORBITAL_WASM_BROWSER_VERIFIED',JSON.stringify(result));
}finally{await browser.close();}
