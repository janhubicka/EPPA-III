import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import path from 'node:path';
import {pathToFileURL} from 'node:url';
import {chromium} from 'playwright';
import {openCompact} from './compact-catalogue-reader.mjs';
import {decode,encode,induced} from './core.mjs';
const [site,old,...selected]=process.argv.slice(2),orders=selected.length?selected.map(Number):[32,34,36,38,39],base='http://127.0.0.1:8765/';
const registry=JSON.parse(await fs.readFile(path.join(site,'compact-catalogue/index.json'),'utf8'));
const browser=await chromium.launch({headless:true}),page=await browser.newPage({viewport:{width:1280,height:1000}}),errors=[],requests=[];
page.on('pageerror',e=>errors.push(e.message));page.on('request',r=>requests.push(r.url()));
const waitDone=()=>page.waitForFunction(()=>document.querySelector('#searchProgressBox').dataset.phase==='complete'||document.querySelector('#searchProgressBox').dataset.phase==='error',{},{timeout:120000});
async function checkDone(){await waitDone();assert.equal(await page.locator('#searchProgressBox').getAttribute('data-phase'),'complete',await page.locator('#progress').textContent());}
const summaries=[];
try{
  let fallbacks=0;await page.context().route('https://raw.githubusercontent.com/janhubicka/EPPA-III/**',async route=>{
    const u=new URL(route.request().url()),m=u.pathname.match(/\/compact-catalogue\/(order\d+\/[^?]+)$/);assert(m&&!m[1].includes('..'));fallbacks++;
    await route.fulfill({status:200,body:await fs.readFile(path.join(old,m[1])),headers:{'access-control-allow-origin':'*'}});
  });

  for(const n of orders){const spec=registry.orders[n],r=await openCompact(pathToFileURL(path.resolve(old,'order'+n,'manifest.json')),async u=>new Response(await fs.readFile(u)),spec.legacyPackedManifest??null);
    let expected=0,selectedId=0;for(let i=0;i<r.manifest.records;i++)if(r.index[5*i]>=Math.ceil(n/2)){expected++;if(r.index[5*i]>r.index[5*selectedId])selectedId=i;}
    const url=new URL(base);url.searchParams.set('min',n);url.searchParams.set('max',n);url.searchParams.set('occupancy','1/2');
    await page.goto(url.href);await checkDone();assert.equal(await page.locator('#resultCount').textContent(),expected.toLocaleString('en-US')+' witnesses');
    assert.equal(await page.locator('#searchProgress').evaluate(el=>el.value),r.manifest.records);
    // Select a historical labelled graph with a maximal EPPA selection.
    const ids=[selectedId,Math.floor(r.manifest.records/3),r.manifest.records-1];
    for(const id of ids){const row=await r.detail(id),S=row.witnesses[0].selected_vertices,link=new URL(base);link.searchParams.set('host',row.host_graph6);link.searchParams.set('vertices',S.join(','));
      await page.goto(link.href);await checkDone();await page.waitForFunction(c=>document.querySelector('#hostCode').textContent===c,row.host_graph6,{timeout:30000});
      assert.equal(await page.locator('#selectedVertices').textContent(),'Vertices: '+S.join(', '));
      assert.equal(await page.locator('#subCode').textContent(),encode(induced(decode(row.host_graph6),S)));
      assert((await page.locator('#searchProgressText').textContent()).includes('Exact labelled lookup complete'));
      await page.selectOption('#layout','grid');assert.equal(await page.locator('#selectedVertices').textContent(),'Vertices: '+S.join(', '));
      // Complement uses the same numbering rather than the historical arbitrary labels.
      if(!await page.locator('#complement').isDisabled()){await page.click('#complement');await page.waitForFunction(c=>document.querySelector('#hostCode').textContent!==c,row.host_graph6,{timeout:30000});}
    }
    summaries.push({order:n,graphs:r.manifest.records,halfMatches:expected,legacyLinks:ids.length});
  }
  assert(requests.some(s=>s.includes('orbital-nauty.wasm')));assert(requests.some(s=>s.includes('/blocks/')));
  // Test the fallback path even with Wasm support deliberately disabled.
  // Serve the exact immutable predecessor files via intercepted raw URLs;
  // the URL itself is part of the test (no production data are duplicated).
  await page.context().route('**/orbital-nauty.mjs',route=>route.abort());
  const beforeFallback=fallbacks;
  const r=await openCompact(pathToFileURL(path.resolve(old,'order'+orders.at(-1),'manifest.json')),async u=>new Response(await fs.readFile(u))),row=await r.detail(42),link=new URL(base);link.searchParams.set('host',row.host_graph6);link.searchParams.set('vertices',row.witnesses[0].selected_vertices.join(','));
  await page.goto(link.href);await checkDone();assert.equal(await page.locator('#hostCode').textContent(),row.host_graph6);assert(fallbacks>beforeFallback);
  assert.deepEqual(errors,[]);console.log('ORBITAL_STAGED_EXPLORER_VERIFIED',JSON.stringify({summaries,fallbackRequests:fallbacks}));
}finally{await browser.close();}
