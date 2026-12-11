import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {coverageModel,fullCoverageModel,coverageCSV} from './coverage-model.mjs';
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
  const regResponse=await page.request.get(root+'compact-catalogue/index.json');
  const registry=regResponse.ok()?await regResponse.json():null;
  const model=fullCoverageModel(coverageModel(c,a),extra,registry);
  const num=async id=>Number((await page.locator('#'+id).innerText()).replaceAll(',',''));
  for(const [id,key] of [['graphTotal','graphs'],['bothTotal','both'],['obstacleTotal','obstacles'],['strictTotal','strict'],['sensitiveTotal','sensitive']])assert.equal(await num(id),model.totals[key]);
  assert.equal(await page.locator('#coverageRows tr').count(),model.largest);
  assert.equal(await page.locator('#orderTiles .coverage-order').count(),model.largest);
  assert.equal(await page.locator('#orderTiles a.published').count(),model.published.length);
  assert.equal(await page.locator('#orderTiles .unpublished').count(),model.gaps.length);
  for(const r of model.rows){
    const row=page.locator('#coverageRows tr[data-order="'+r.order+'"]');
    const tile=page.locator('#orderTiles .coverage-order').filter({hasText:new RegExp('^'+r.order+'$')});
    assert.equal(await tile.count(),1);
    assert.equal(await row.getAttribute('data-status'),r.status??'unpublished');
    const expected=r.graphs===undefined?null:'index.html?min='+r.order+'&max='+r.order+'#catalogueSearch';
    if(expected){
      assert.equal(await row.locator('a').getAttribute('href'),expected);
      assert.equal(await tile.getAttribute('href'),expected);
    }else{
      assert.equal(await row.locator('a').count(),0);
      assert.equal(await tile.getAttribute('href'),null);
    }
    const cells=await row.locator('td').allTextContents();
    assert.deepEqual(cells.slice(1),['graphs','both','obstacles','strict','sensitive'].map(k=>r[k]===undefined?'—':r[k].toLocaleString('en-US')));
  }
  assert.equal(await page.locator('#digestList code').count(),model.published.length);
  assert.deepEqual((await page.locator('#coverageTotals td').allTextContents()).map(x=>Number(x.replaceAll(',',''))),['graphs','both','obstacles','strict','sensitive'].map(k=>model.totals[k]));
  const pending=page.waitForEvent('download');await page.locator('#downloadCoverage').click();
  const download=await pending;
  assert.equal(download.suggestedFilename(),'eppa-census-coverage.csv');
  assert.equal(await download.failure(),null);
  assert.equal(await readFile(await download.path(),'utf8'),coverageCSV(model));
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
