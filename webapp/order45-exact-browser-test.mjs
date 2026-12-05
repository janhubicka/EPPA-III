import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import {chromium} from 'playwright';
const rows=JSON.parse(await fs.readFile(process.argv[2],'utf8'));
assert.equal(rows.length,6);
const browser=await chromium.launch({headless:true}),page=await browser.newPage(),errors=[];
page.on('pageerror',e=>errors.push(e.message));
try{
 for(const row of rows){
  const w=row.witnesses[0],u=new URL('http://127.0.0.1:8765/');
  u.searchParams.set('host',row.host_graph6);u.searchParams.set('vertices',w.selected_vertices.join(','));
  await page.goto(u.href);
  await page.waitForFunction(()=>['complete','error'].includes(document.querySelector('#searchProgressBox').dataset.phase),{},{timeout:120000});
  assert.equal(await page.locator('#searchProgressBox').getAttribute('data-phase'),'complete',await page.locator('#progress').textContent());
  assert.equal(await page.locator('#hostCode').textContent(),row.host_graph6);
  assert.equal(await page.locator('#selectedVertices').textContent(),'Vertices: '+w.selected_vertices.join(', '));
  assert.equal(await page.locator('#subCode').textContent(),w.subgraph_graph6);
  if(row.host_graph6===row.complement_graph6)assert(await page.locator('#complement').isDisabled());
  else {
   await page.locator('#complement').click();
   await page.waitForFunction(code=>document.querySelector('#hostCode').textContent===code,row.complement_graph6);
  }
 }
 assert.deepEqual(errors,[]);
 console.log('ORDER45_EXACT_BROWSER_VERIFIED',rows.length);
}finally{await browser.close();}
