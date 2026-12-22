import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import path from 'node:path';
import {fileURLToPath,pathToFileURL} from 'node:url';
import {chromium} from 'playwright';
import {openOrbital} from './orbital-reader.mjs';
import {decode,encode,induced} from './core.mjs';

const [site]=process.argv.slice(2),base='http://127.0.0.1:8765/';
const localFetch=async url=>{
  try{return new Response(await fs.readFile(fileURLToPath(url)),{status:200});}
  catch(e){if(e.code==='ENOENT')return new Response('',{status:404});throw e;}
};
const root=path.resolve(site,'compact-catalogue/order46');
const reader=await openOrbital(pathToFileURL(path.join(root,'manifest.json')),localFetch);
assert.equal(reader.manifest.records,34333800);assert.equal(reader.manifest.groups,17166900);
let expected=0,selectedId=0;
for(let i=0;i<reader.manifest.records;i++){
  if(reader.index[5*i]>=23)expected++;
  if(reader.index[5*i]>reader.index[5*selectedId])selectedId=i;
}
const ids=[selectedId,Math.floor(reader.manifest.records/3),reader.manifest.records-1];
const samples=await Promise.all(ids.map(id=>reader.detail(id)));
const browser=await chromium.launch({headless:true});
const page=await browser.newPage({viewport:{width:1280,height:1000}}),errors=[],requests=[];
page.on('pageerror',e=>errors.push(e.message));page.on('request',r=>requests.push(r.url()));
const waitDone=()=>page.waitForFunction(()=>['complete','error'].includes(document.querySelector('#searchProgressBox').dataset.phase),{},{timeout:180000});
async function checkDone(){await waitDone();assert.equal(await page.locator('#searchProgressBox').getAttribute('data-phase'),'complete',await page.locator('#progress').textContent());}
try{
  const search=new URL(base);search.searchParams.set('min','46');search.searchParams.set('max','46');search.searchParams.set('occupancy','1/2');
  await page.goto(search.href);await checkDone();
  assert.equal(await page.locator('#resultCount').textContent(),expected.toLocaleString('en-US')+' witnesses');
  assert.equal(await page.locator('#searchProgress').evaluate(el=>el.value),reader.manifest.records);
  for(const row of samples){
    const S=row.witnesses[0].selected_vertices,link=new URL(base);link.searchParams.set('host',row.host_graph6);link.searchParams.set('vertices',S.join(','));
    await page.goto(link.href);await checkDone();
    await page.waitForFunction(code=>document.querySelector('#hostCode').textContent===code,row.host_graph6,{timeout:60000});
    assert.equal(await page.locator('#selectedVertices').textContent(),'Vertices: '+S.join(', '));
    assert.equal(await page.locator('#subCode').textContent(),encode(induced(decode(row.host_graph6),S)));
    assert((await page.locator('#searchProgressText').textContent()).includes('Exact labelled lookup complete'));
    if(!await page.locator('#complement').isDisabled()){
      await page.click('#complement');
      await page.waitForFunction(code=>document.querySelector('#hostCode').textContent!==code,row.host_graph6,{timeout:60000});
    }
  }
  assert(requests.some(url=>url.includes('orbital-nauty.wasm')));
  assert(requests.some(url=>url.includes('/compact-catalogue/order46/blocks/')));
  assert(!requests.some(url=>url.includes('raw.githubusercontent.com')&&url.includes('order46')));
  assert.deepEqual(errors,[]);
  console.log('ORDER46_ORBITAL_SITE_VERIFIED',JSON.stringify({graphs:reader.manifest.records,halfMatches:expected,exactLinks:samples.length}));
}finally{await browser.close();}
