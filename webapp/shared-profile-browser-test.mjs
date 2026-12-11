import assert from 'node:assert/strict';
import {chromium} from 'playwright';
const expected=Number(process.argv[2]);assert(expected>0);
const browser=await chromium.launch({headless:true}),page=await browser.newPage({viewport:{width:1280,height:900}}),errors=[],requests=[];
page.on('pageerror',e=>errors.push(e.message));page.on('request',r=>requests.push(r.url()));
const root='http://127.0.0.1:8765/';
async function done(){
  await page.waitForFunction(()=>['complete','error'].includes(document.querySelector('#searchProgressBox')?.dataset.phase),{},{timeout:180000});
  assert.equal(await page.locator('#searchProgressBox').getAttribute('data-phase'),'complete',await page.locator('#progress').textContent());
}
try{
  await page.goto(root+'?min=26&max=26&occupancy=0&coherence=no');
  await done();
  const actual=Number((await page.locator('#resultCount').innerText()).replace(/[^0-9]/g,''));
  assert.equal(actual,expected,'Noncoherent host filter disagrees with verified profile data');
  assert(requests.some(u=>u.includes('/auxiliary/order26/profiles.json.gz')));
  const start=requests.length;
  await page.goto(root+'?min=26&max=26&occupancy=0');await done();
  assert(!requests.slice(start).some(u=>u.includes('/profiles.json.gz')),'Ordinary search loaded expensive profile data');
  await page.goto(root+'coverage.html');
  await page.locator('#auxiliaryCoverage').waitFor({state:'visible'});
  assert.match(await page.locator('#auxiliaryCoverage tbody tr[data-order="24"] td').last().innerText(),/14,756 \/ 15,506 hosts complete.*4,729 unresolved/);
  assert.equal(await page.locator('#auxiliaryCoverage tbody tr[data-order="26"] td').last().innerText(),'Complete');
  assert.equal(await page.locator('#auxiliaryCoverage tbody tr[data-order="42"] td').last().innerText(),'On demand / certificates');
  assert.match(await page.locator('#auxiliaryCoverageTotals').innerText(),/24,345 hosts/);
  for(const width of [390,320]){
    await page.setViewportSize({width,height:844});
    assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth));
  }
  assert.deepEqual(errors,[]);
  console.log('SHARED_PROFILE_BROWSER_VERIFIED',actual);
}finally{await browser.close();}
