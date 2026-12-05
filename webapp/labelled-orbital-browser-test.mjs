import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import path from 'node:path';
import {pathToFileURL} from 'node:url';
import {chromium} from 'playwright';
import {openCompact} from './compact-catalogue-reader.mjs';
const [site,old]=process.argv.slice(2),registry=JSON.parse(await fs.readFile(path.join(site,'compact-catalogue/index.json'),'utf8'));
const browser=await chromium.launch({headless:true}),page=await browser.newPage(),errors=[];
page.on('pageerror',e=>errors.push(e.message));
async function done(){
 await page.waitForFunction(()=>['complete','error'].includes(document.querySelector('#searchProgressBox').dataset.phase),{},{timeout:120000});
 assert.equal(await page.locator('#searchProgressBox').getAttribute('data-phase'),'complete',await page.locator('#progress').textContent());
}
try{
 for(const n of [1,5,18,30,37,41]){
  const s=registry.orders[n];assert.equal(s.format,'orbital-labelled-v2');
  const r=await openCompact(pathToFileURL(path.resolve(old,'order'+String(n).padStart(2,'0'),'manifest.json')),async u=>new Response(await fs.readFile(u)));
  const all=new URL('http://127.0.0.1:8765/');all.searchParams.set('min',n);all.searchParams.set('max',n);all.searchParams.set('occupancy','0');
  await page.goto(all.href);await done();assert.equal(await page.locator('#resultCount').textContent(),r.manifest.records.toLocaleString('en-US')+' witnesses');
  const ids=[0,Math.floor(r.manifest.records/2),r.manifest.records-1];
  for(const i of new Set(ids)){
    const row=await r.detail(i),S=row.witnesses[0].selected_vertices,url=new URL('http://127.0.0.1:8765/');
    url.searchParams.set('host',row.host_graph6);url.searchParams.set('vertices',S.join(','));
    await page.goto(url.href);await done();assert.equal(await page.locator('#hostCode').textContent(),row.host_graph6);
    assert.equal(await page.locator('#selectedVertices').textContent(),'Vertices: '+S.join(', '));
    assert.equal(await page.locator('#subCode').textContent(),row.witnesses[0].subgraph_graph6);
    if(row.host_graph6===row.complement_graph6)assert(await page.locator('#complement').isDisabled());
  }
 }
 assert.deepEqual(errors,[]);console.log('LABELLED_ORBITAL_BROWSER_VERIFIED');
}finally{await browser.close();}
