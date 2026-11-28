import assert from 'node:assert/strict';
import fs from 'node:fs';
import {chromium} from 'playwright';
import {decode,encode,findInduced,induced,budget,mask,fromMask,orderRanges} from './core.mjs';
const site=process.argv[2]||'site';
const manifest=JSON.parse(fs.readFileSync(site+'/catalogue/index.json','utf8'));
const n=manifest.orders.at(-1).order;
assert(n>=26&&n<=37);
const orders=manifest.orders.map(r=>r.order),gaps=Array.from({length:n},(_,i)=>i+1).filter(x=>!orders.includes(x));
const rows=fs.readFileSync(site+'/catalogue/eppa'+n+'.jsonl','utf8').trim().split('\n').map(JSON.parse);
const filters=JSON.parse(fs.readFileSync(site+'/analysis/filters'+n+'.json','utf8'));
const record=rows.find(r=>r.connected&&filters[r.host_graph6].coconnected&&r.witnesses.some(w=>w.selected_vertices.includes(n-1))&&filters[r.host_graph6].obstacle_count>0);
assert(record,'need a connected witness with a high-labelled selected vertex and an obstacle');
const S=record.witnesses.find(w=>w.selected_vertices.includes(n-1)).selected_vertices;
assert.deepEqual(fromMask(mask(S),n),S);
assert.equal(encode(induced(decode(record.host_graph6),S)),record.witnesses.find(w=>w.selected_vertices.includes(n-1)).subgraph_graph6);
const browser=await chromium.launch({headless:true});
const page=await browser.newPage({viewport:{width:1280,height:1000}}),errors=[];
page.on('pageerror',e=>errors.push(e.message));
try{
  const url=new URL('http://127.0.0.1:8765/');
  url.searchParams.set('host',record.host_graph6);url.searchParams.set('vertices',S.join(','));
  await page.goto(url.href);
  await page.waitForFunction(s=>document.querySelector('#coverage').textContent.includes('orders '+s),orderRanges(orders),{timeout:60000});
  assert.equal(await page.locator('#max').getAttribute('max'),String(n));
  await page.waitForFunction(code=>document.querySelector('#hostCode').textContent===code,record.host_graph6,{timeout:30000});
  await page.waitForFunction(()=>document.querySelector('#ordinary').textContent==='Yes',{},{timeout:30000});
  assert.equal(await page.locator('#drawing circle[data-v]').count(),n);
  assert.equal(await page.locator('#selectedVertices').textContent(),'Vertices: '+S.join(', '));
  await page.waitForFunction(()=>!document.querySelector('#obstacleDetail').hidden,{},{timeout:30000});
  assert(await page.locator('#obstacleDrawing circle[fill="#c64d50"]').count()>0);
  await page.check('#showBlocks');
  await page.click('#resetSearch');
  await page.fill('#min',String(n));await page.fill('#max',String(n));await page.fill('#ratio','0');
  await page.click('button[type=submit]');
  await page.waitForFunction(()=>document.querySelector('#progress').textContent.includes('nonmatches'),{},{timeout:60000});
  assert.notEqual(await page.locator('#resultCount').textContent(),'0 witnesses');
  if(gaps.length){
    await page.fill('#min',String(gaps[0]));await page.fill('#max',String(gaps[0]));
    await page.click('button[type=submit]');
    await page.waitForFunction(()=>document.querySelector('#progress').textContent.includes('not computed:'),{},{timeout:30000});
    assert.equal(await page.locator('#resultCount').textContent(),'0 witnesses');
    assert((await page.locator('#progress').textContent()).includes(String(gaps[0])));
  }
  assert.deepEqual(errors,[]);
  console.log('Incremental catalogue browser smoke test passed at order',n);
}finally{await browser.close();}
