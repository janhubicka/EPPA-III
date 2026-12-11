import assert from 'node:assert/strict';
import {chromium} from 'playwright';
const browser=await chromium.launch({headless:true});
const root='http://127.0.0.1:8765/',errors=[];
const page=await browser.newPage({viewport:{width:1280,height:900},acceptDownloads:true});
page.on('pageerror',e=>errors.push(e.message));
try{
  await page.goto(root+'?host=DUW');
  await page.locator('#coverageLink').click();
  await page.waitForURL('**/coverage.html');
  await page.locator('#coverageData').waitFor({state:'visible'});
  const c=await (await page.request.get(root+'catalogue/index.json')).json();
  const a=await (await page.request.get(root+'analysis/index.json')).json();
  const extraResponse=await page.request.get(root+'large-ordinary.json');
  const extra=extraResponse.ok()?(await extraResponse.json()).orders:[];
  if(extra.length)await page.locator('#ordinaryExtension').waitFor({state:'visible'});
  const extraOrders=new Set(extra.map(x=>x.order));
  const total=key=>a.orders.reduce((s,r)=>s+r[key],0);
  const num=async id=>Number((await page.locator('#'+id).innerText()).replaceAll(',',''));
  assert.equal(await num('graphTotal'),c.orders.reduce((s,r)=>s+r.hosts,0)+extra.reduce((s,r)=>s+r.hosts,0));
  assert.equal(await num('bothTotal'),total('both_connected')+extra.reduce((s,r)=>s+r.both_connected,0));
  assert.equal(await num('obstacleTotal'),total('obstacle_orbits'));
  assert.equal(await num('strictTotal'),total('strict_orbits'));
  assert.equal(await num('sensitiveTotal'),total('obstacle_orbits')-total('strict_orbits'));
  const max=c.orders.at(-1).order;
  assert.equal(await page.locator('#coverageRows tr').count(),max);
  assert.equal(await page.locator('.coverage-order.published').count(),c.orders.length+extra.filter(x=>x.order<=max).length);
  assert.equal(await page.locator('.coverage-order.unpublished').count(),(c.missing_orders??[]).filter(n=>!extraOrders.has(n)).length);
  for(const n of c.missing_orders??[]){
    const row=page.locator('#coverageRows tr[data-order="'+n+'"]');
    assert.match(await row.innerText(),extraOrders.has(n)?/Ordinary only/:/Not published/);
    assert.equal(await row.locator('a').count(),extraOrders.has(n)?1:0);
  }
  assert.equal(await page.locator('#digestList code').count(),c.orders.length);
  const pending=page.waitForEvent('download');await page.locator('#downloadCoverage').click();
  const download=await pending;
  assert.equal(download.suggestedFilename(),'eppa-census-coverage.csv');
  assert.equal(await download.failure(),null);
  for(const width of [390,320]){
    await page.setViewportSize({width,height:844});
    assert(await page.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth),'coverage page overflow at '+width);
    for(const table of await page.locator('.coverage-table-scroll').all())assert(await table.evaluate(e=>e.scrollWidth>e.clientWidth),'wide table should scroll internally');
  }
  await page.setViewportSize({width:1280,height:900});
  await page.locator('.coverage-order.published').filter({hasText:/^5$/}).click();
  await page.waitForFunction(()=>document.querySelector('#searchProgressBox')?.dataset.phase==='complete',{},{timeout:30000});
  assert.equal(await page.inputValue('#min'),'5');assert.equal(await page.inputValue('#max'),'5');
  assert(await page.locator('#limitOrder').isChecked());
  assert.equal(await page.locator('#resultCount').innerText(),'3 witnesses');
  // A failed consistency check must not display misleading partial totals.
  await page.route('**/analysis/index.json',async route=>{const response=await route.fetch(),body=await response.json();body.orders[0].hosts++;await route.fulfill({response,json:body});},{times:1});
  await page.goto(root+'coverage.html');
  await page.waitForFunction(()=>document.querySelector('#coverageStatus')?.textContent.startsWith('Coverage summary unavailable'));
  assert(await page.locator('#coverageData').isHidden());
  assert(await page.locator('#reproduce').isVisible());
  assert.equal(errors.length,0,errors.join('\n'));
  console.log('Coverage dashboard: live counts, gap semantics, CSV download, mobile table, exact order search and fail-closed state passed.');
}finally{await browser.close();}
