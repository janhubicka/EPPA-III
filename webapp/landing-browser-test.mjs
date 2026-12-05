import assert from 'node:assert/strict';
import {chromium} from 'playwright';
const browser=await chromium.launch({headless:true}),root='http://127.0.0.1:8765/',errors=[];
const page=await browser.newPage({viewport:{width:1280,height:900}});
page.on('pageerror',e=>errors.push(e.message));
await page.addInitScript(()=>{
 const original=Worker.prototype.postMessage;window.searchCount=0;
 Worker.prototype.postMessage=function(message,...rest){if(message?.type==='search')window.searchCount++;return original.call(this,message,...rest);};
});
try{
 await page.goto(root+'?host=DUW');
 await page.waitForFunction(()=>document.querySelector('#searchProgressBox')?.dataset.phase==='complete',{},{timeout:60000});
 const count=await page.evaluate(()=>window.searchCount);assert.equal(count,1);
 assert.equal(await page.locator('#hostCode').textContent(),'DUW');
 assert.equal(await page.locator('#landingExplore .landing-path').count(),4);
 const placement=await page.evaluate(()=>{
  const q=id=>document.getElementById(id),before=(a,b)=>!!(a.compareDocumentPosition(b)&Node.DOCUMENT_POSITION_FOLLOWING);
  return before(q('catalogueSearch'),q('catalogueResults'))&&before(q('catalogueResults'),q('landingExplore'))&&before(q('mode'),document.querySelector('#searchForm button[type=submit]'))&&before(document.querySelector('#searchForm button[type=submit]'),q('exampleSporadic'));
 });assert(placement,'search and results must precede learning cards');
 assert(await page.locator('#catalogueSearch').evaluate(e=>e.getBoundingClientRect().top<300));
 for(const link of ['eppa.html','classification.html','tours.html','compression.html'])assert(await page.locator('.catalogue-nav a[href="'+link+'"]').isVisible(),link);
 await page.locator('#jumpToCatalogue').focus();await page.keyboard.press('Enter');await page.waitForFunction(()=>location.hash==='#catalogueSearch');
 assert.equal(await page.evaluate(()=>document.activeElement.id),'catalogueSearch');
 await page.locator('#jumpToResults').click();assert.equal(new URL(page.url()).hash,'#catalogueResults');
 assert.equal(new URL(page.url()).searchParams.get('host'),'DUW');assert.equal(await page.evaluate(()=>window.searchCount),count);
 assert.equal(await page.locator('#hostCode').textContent(),'DUW');
 assert(await page.locator('#orderLimitInputs').isHidden());assert(await page.locator('#limitOrder').isDisabled(),'host lookup must not enable order filtering');
 await page.locator('#mode').selectOption('occupancy');assert(await page.locator('#limitOrder').isEnabled());assert(await page.locator('#orderLimitInputs').isHidden());await page.locator('#limitOrder').check();assert(await page.locator('#orderLimitInputs').isVisible());await page.locator('#limitOrder').uncheck();
 const examples=page.locator('details.landing-quick-searches');assert(await examples.count());assert(!await examples.evaluate(e=>e.open));await examples.locator('summary').click();
 assert(await page.locator('#examplePentagon').isVisible());await examples.locator('summary').click();
 for(const width of [390,320]){
  await page.setViewportSize({width,height:844});
  await page.locator('#landingExplore').scrollIntoViewIfNeeded();
  assert(await page.locator('#landingExplore').evaluate(e=>e.scrollWidth<=e.clientWidth),'learning area overflow');
  assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1),'page overflow');
  assert(await page.locator('#jumpToCatalogue').isVisible());assert(await page.locator('#searchForm button[type=submit]').isVisible());
 }
 await page.goto(root+'compression.html');
 await page.waitForFunction(()=>document.querySelector('#graphCount').textContent==='3,921,411');
 assert.equal(await page.locator('#compressionFactor').textContent(),'42.1×');
 assert(await page.locator('.compression-art img').evaluate(e=>e.complete&&e.naturalWidth>0));
 assert((await page.locator('#recipeCaption').textContent()).includes('6 edges'));
 await page.locator('#complementRecipe').click();
 assert.equal(await page.locator('#recipeEdges line').count(),9);
 assert((await page.locator('#recipeCaption').textContent()).includes('011 · 9 edges'));
 await page.locator('#cycleRecipe').click();assert.equal(await page.locator('#recipeEdges line').count(),6);
 assert((await page.locator('#recipeCaption').textContent()).includes('100 · 6 edges'));
 for(const width of [320,390,1280]){
   await page.setViewportSize({width,height:900});
   assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1),'compression page overflow at '+width);
 }
 assert.equal(errors.length,0,errors.join('\n'));
 console.log('LANDING_COMPRESSION_BROWSER_VERIFIED: search first, original lookup, collapsed controls, mobile, illustrated compression and exact six-cycle demo');
}finally{await browser.close();}
