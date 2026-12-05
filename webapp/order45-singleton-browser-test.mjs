import assert from 'node:assert/strict';
import fs from 'node:fs';
import {gunzipSync} from 'node:zlib';
import {chromium} from 'playwright';
const source=process.argv[2];let row;
for(const p of fs.readdirSync(source).filter(p=>p.endsWith('.jsonl.gz'))){
  row=gunzipSync(fs.readFileSync(source+'/'+p)).toString('utf8').trim().split('\n').map(JSON.parse).find(r=>r.host_graph6===r.complement_graph6);if(row)break;
}
assert(row&&row.order===45);const S=row.witnesses[0].selected_vertices,link=new URL('http://127.0.0.1:8765/');link.searchParams.set('host',row.host_graph6);link.searchParams.set('vertices',S.join(','));
const browser=await chromium.launch({headless:true}),page=await browser.newPage(),errors=[];page.on('pageerror',e=>errors.push(e.message));
try{
 await page.goto(link.href);await page.waitForFunction(()=>['complete','error'].includes(document.querySelector('#searchProgressBox').dataset.phase),{},{timeout:90000});
 assert.equal(await page.locator('#searchProgressBox').getAttribute('data-phase'),'complete');
 assert.equal(await page.locator('#resultCount').textContent(),'1 witnesses');
 assert.equal(await page.locator('#hostCode').textContent(),row.host_graph6);
 assert.equal(await page.locator('#selectedVertices').textContent(),'Vertices: '+S.join(', '));
 assert.equal(await page.locator('#subCode').textContent(),row.witnesses[0].subgraph_graph6);
 assert(await page.locator('#complement').isDisabled());assert.deepEqual(errors,[]);console.log('ORDER45_SELF_COMPLEMENTARY_BROWSER_VERIFIED');
}finally{await browser.close();}
