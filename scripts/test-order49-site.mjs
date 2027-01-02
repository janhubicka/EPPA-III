import assert from 'node:assert/strict';
import {chromium} from 'playwright';
import fs from 'node:fs/promises';
const [site]=process.argv.slice(2),base='http://127.0.0.1:8765/';
const m=JSON.parse(await fs.readFile(site+'/compact-catalogue/order49/manifest.json'));
const browser=await chromium.launch({headless:true}),page=await browser.newPage(),errors=[];
page.on('pageerror',e=>errors.push(e.message));
try {
  await page.goto(base);
  const cases=await page.evaluate(async()=>{
    const {openOrbital}=await import('./orbital-reader.mjs');
    const r=await openOrbital(new URL('compact-catalogue/order49/manifest.json',location.href));
    const {lookupGraph6}=await import('./orbital-lookup.mjs');
    const {wasmBackend}=await import('./orbital-wasm-backend.mjs');
    const {default:create}=await import('./orbital-nauty49.mjs');
    const backend=await wasmBackend(create);
    const {relabel}=await import('./compact-pairs.mjs');
    const ids=[0,Math.floor(r.manifest.records/3),r.manifest.records-1];
    // Include a self-complementary record and both members of a proper pair.
    let singleton=-1;
    for(let i=0;i<r.manifest.groups;i++)if(r.recordId(i,true)===null){singleton=r.recordId(i,false);break;}
    if(singleton<0)throw Error('Missing singleton');
    ids.push(singleton);
    const pair=Array.from({length:Math.min(r.manifest.groups,100)} ,(_,i)=>i).find(i=>r.recordId(i,true)!==null);
    ids.push(r.recordId(pair,false),r.recordId(pair,true));
    const out=[];
    for(const id of ids){
      const row=await r.detail(id),p=Array.from({length:49},(_,i)=>(i+7)%49).reverse();
      const code=relabel(row.host_graph6,p),hit=await lookupGraph6(r,code,backend);
      if(hit.status!=='found')throw Error('Relabelled lookup failed '+JSON.stringify(hit));
      const found=await r.detail(hit.id);
      if(relabel(code,hit.archiveToQuery)!==found.host_graph6)throw Error('Incorrect label transport');
      out.push({host:code,vertices:row.witnesses[0].selected_vertices,records:r.manifest.records});
    }
    const old=await openOrbital(new URL('compact-catalogue/order47/manifest.json',location.href));
    const oldRow=await old.detail(0),oldCode=relabel(oldRow.host_graph6,Array.from({length:47},(_,i)=>46-i));
    const oldHit=await lookupGraph6(old,oldCode,backend);
    if(oldHit.status!=='found'||relabel(oldCode,oldHit.archiveToQuery)!==(await old.detail(oldHit.id)).host_graph6)throw Error('Legacy order 47 lookup failed');
    return out;
  });
  assert.equal(cases.length,6);
  for(const c of cases){
    const u=new URL(base);u.searchParams.set('host',c.host);
    await page.goto(u.href);
    await page.waitForFunction(()=>['complete','error'].includes(document.querySelector('#searchProgressBox')?.dataset.phase),null,{timeout:120000});
    assert.equal(await page.locator('#searchProgressBox').getAttribute('data-phase'),'complete');
    await page.waitForFunction(host=>document.querySelector('#hostCode')?.textContent===host,c.host,{timeout:120000});
  }
  assert.deepEqual(errors,[]);console.log('ORDER49_SITE_BROWSER_VERIFIED',cases.length,m.records);
} finally {await browser.close();}
