import assert from 'node:assert/strict';
import {chromium} from 'playwright';
import {parseSearchURL} from './search-url.mjs';
import {dragAndCheck,graphGeometry} from './test-graph-drag.mjs';
const browser=await chromium.launch({headless:true});
const context=await browser.newContext({viewport:{width:1280,height:900}});
const page=await context.newPage(),errors=[];
page.on('pageerror',e=>errors.push(e.message));
const root='http://127.0.0.1:8765/';
async function checkTerminology(){
  const strings=await page.evaluate(()=>[document.body.textContent,...Array.from(document.querySelectorAll('[title],[aria-label],[alt],[placeholder]')).flatMap(e=>['title','aria-label','alt','placeholder'].map(k=>e.getAttribute(k)||''))]);
  for(const s of strings)assert(!/\b(?:hosts?|occupancy|occupancies)\b/i.test(s),'Outdated mathematical terminology: '+s.match(/.{0,35}\b(?:hosts?|occupancy|occupancies)\b.{0,35}/i)?.[0]);
}
try{
  // Inspect the landing-page link without starting another full scan.
  await page.goto(root+'?host=DUW');
  await page.waitForFunction(()=>document.querySelector('#copySearchLink')&&!document.querySelector('#copySearchLink').disabled,{},{timeout:30000});
  await checkTerminology();
  assert((await page.locator('body').textContent()).includes('Minimum size ratio'));
  assert((await page.locator('body').textContent()).includes('Minimum |G| / |H|'));
  await page.locator('#classificationGuideLink').click();
  await page.waitForURL('**/classification.html');
  assert.equal(await page.locator('h1').textContent(),'Graphs with small EPPA witnesses');
  assert.equal(await page.locator('.theorem-equation').textContent(),'|G| ≥ |H|/2.');
  await checkTerminology();
  assert.equal(await page.locator('.sporadic-card').count(),11);
  assert.equal(await page.locator('.gallery-figure').count(),19);
  assert.equal(await page.locator('.sporadic-card .gallery-figure').count(),11);
  assert.equal(await page.locator('.gallery-canvas svg').count(),19);
  for(const id of ['1-rook','3a-taylor','4a','4b','4c','4d','4e','4f','4g','4h','4i','4j','4k']){
    const fig=page.locator('.gallery-figure[data-example="'+id+'"]');
    assert.match(await fig.innerText(),/Manuscript layout/);
    assert.equal(await fig.locator('svg [data-graph="B"] circle[data-v]').count(),(await fig.getAttribute('data-b')).charCodeAt(0)-63);
  }
  const shown=await page.locator('.gallery-figure[data-example="4a"]').evaluate(fig=>({
    code:fig.dataset.b,selection:fig.dataset.selection.split(',').map(Number),href:fig.querySelector('.gallery-link').href
  }));
  assert.equal(parseSearchURL(new URL(shown.href).searchParams).query,shown.code);
  assert.deepEqual(parseSearchURL(new URL(shown.href).searchParams).vertices,shown.selection);
  // Geometry-only movement in the two independent panels. The labelled
  // graph and share URL must survive, and reset must restore every point.
  const draggable=page.locator('.gallery-figure[data-example="4a"]');
  const svg=draggable.locator('.gallery-canvas svg');
  await svg.scrollIntoViewIfNeeded();
  await page.waitForSelector('.gallery-figure[data-example="4a"] [data-graph-draggable]');
  const initialGeometry=await graphGeometry(svg),guideURL=page.url();
  await dragAndCheck(page,svg,'[data-graph="B"] circle[data-v="0"]',24,12);
  assert.equal(page.url(),guideURL);
  const smaller=svg.locator('[data-graph="A"] circle[data-v="0"]');
  await smaller.focus();
  await smaller.press('ArrowRight');
  const moved=await graphGeometry(svg);
  assert.notDeepEqual(moved,initialGeometry);
  assert.deepEqual(moved.map(r=>r.edges.map(e=>e.slice(0,3))),initialGeometry.map(r=>r.edges.map(e=>e.slice(0,3))));
  await draggable.locator('.graph-reset').click();
  assert.deepEqual(await graphGeometry(svg),initialGeometry);
  assert.equal(await draggable.locator('.gallery-link').getAttribute('href'),new URL(shown.href).pathname.split('/').at(-1)+new URL(shown.href).search);
  assert.equal(await page.locator('[data-orientation]').count(),22);
  assert.equal(await page.locator('[data-search]').count(),18);
  for(const href of await page.locator('[data-search],[data-orientation]').evaluateAll(a=>a.map(e=>e.href))){
    const s=parseSearchURL(new URL(href).searchParams);
    assert(s.mode==='host'||s.classification.length>0);
  }
  await page.setViewportSize({width:390,height:844});
  assert(await page.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth),'classification guide must not overflow on mobile');
  await page.setViewportSize({width:1280,height:900});
  // A real link opens exactly the expected family and occupancy filters.
  await page.locator('[data-search="half-3b"]').click();
  await page.waitForFunction(()=>document.querySelector('#copySearchLink')&&!document.querySelector('#copySearchLink').disabled,{},{timeout:30000});
  assert.equal(new URL(page.url()).searchParams.get('classes'),'3b');
  assert(await page.locator('#limitOccupancy').isChecked());
  assert.equal(await page.inputValue('#ratio'),'1/2');
  assert(await page.locator('#class-3b').isChecked());
  for(const k of ['1','2','3a','3c','4','other','unknown'])assert(!await page.locator('#class-'+k).isChecked());
  // The directly labelled sporadic entry and its complement load without
  // an isomorphism search, and case labels link back to the correct anchor.
  await page.goto(root+'classification.html#case-4a');
  const original=await page.locator('#case-4a [data-orientation="original"]').getAttribute('href');
  const complement=await page.locator('#case-4a [data-orientation="complement"]').getAttribute('href');
  for(const href of [original,complement]){
    const host=new URL(href,root).searchParams.get('host');
    await page.goto(new URL(href,root).href);
    await page.waitForFunction(code=>document.querySelector('#hostCode')?.textContent===code,host,{timeout:30000});
    await page.waitForSelector('#hostCases a[href="classification.html#case-4a"]');
    assert.match(await page.locator('#resultCount').textContent(),/^1 witnesses?$/);
    await checkTerminology();
  }
  await page.goto(root+'classification.html#case-4a');
  await page.locator('.gallery-figure[data-example="4a"] .gallery-link').click();
  await page.waitForFunction(s=>document.querySelector('#hostCode')?.textContent===s.code&&
    document.querySelector('#selectedVertices')?.textContent==='Vertices: '+s.selection.join(', '),shown,{timeout:30000});
  await page.waitForSelector('#hostCases a[href="classification.html#case-4a"]');
  await page.locator('#hostCases a[href="classification.html#case-4a"]').first().click();
  await page.waitForURL('**/classification.html#case-4a');
  for(const id of ['4d','4i','4k']){
    await page.goto(root+'classification.html#case-'+id);
    const fig=page.locator('.gallery-figure[data-example="'+id+'"]');
    const code=await fig.getAttribute('data-b'),selection=await fig.getAttribute('data-selection');
    await fig.locator('.gallery-link').click();
    await page.waitForFunction(s=>document.querySelector('#hostCode')?.textContent===s.code&&
      document.querySelector('#selectedVertices')?.textContent==='Vertices: '+s.selection.split(',').join(', '),{code,selection},{timeout:30000});
    assert.match(await page.locator('#layoutNote').textContent(),/^Manuscript layout/);
    const points=await page.locator('#drawing circle[data-v]').evaluateAll(els=>els.map(e=>e.getAttribute('cx')+','+e.getAttribute('cy')));
    assert.equal(points.length,code.charCodeAt(0)-63);
    assert.equal(new Set(points).size,points.length);
  }
  assert.equal(errors.length,0,errors.join('\n'));
  console.log('Interactive classification: mobile layout, family search, exact sporadic lookups and return navigation passed.');
}finally{await browser.close();}
