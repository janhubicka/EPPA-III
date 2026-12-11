import assert from 'node:assert/strict';
import {chromium} from 'playwright';
const browser=await chromium.launch({headless:true}),page=await browser.newPage({viewport:{width:1280,height:900}});
const root='http://127.0.0.1:8765/',errors=[],requests=[];
page.on('pageerror',e=>errors.push(e.message));page.on('request',r=>requests.push(r.url()));
async function search(n,coherence,expected){
  await page.goto(root+'?min='+n+'&max='+n+'&occupancy=0&coherence='+coherence);
  await page.waitForFunction(()=>['complete','error'].includes(document.querySelector('#searchProgressBox')?.dataset.phase),{},{timeout:120000});
  assert.equal(await page.locator('#searchProgressBox').getAttribute('data-phase'),'complete',await page.locator('#progress').textContent());
  assert.equal(Number((await page.locator('#resultCount').innerText()).replace(/[^0-9]/g,'')),expected);
}
try{
  await search(47,'yes',364724);await search(47,'no',0);
  await search(43,'yes',99880);await search(43,'no',0);
  assert(!requests.some(u=>u.includes('/profiles.json.gz')),'Universal certificate search must not load obstacle profiles');
  await page.goto(root+'coverage.html');
  await page.locator('#auxiliaryCoverage').waitFor({state:'visible'});
  assert.equal(await page.locator('#auxiliaryCoverage tbody tr[data-order="47"] td').last().innerText(),'Complete (action certificate)');
  assert.match(await page.locator('#auxiliaryCoverageTotals').innerText(),/644,227 hosts/);
  assert.match(await page.locator('#auxiliaryCoverageTotals').innerText(),/1,200 noncoherent/);
  assert.deepEqual(errors,[]);
  console.log('COHERENCE_EXPANSION_BROWSER_VERIFIED');
}finally{await browser.close();}
