import assert from 'node:assert/strict';
import {chromium} from 'playwright';
const browser=await chromium.launch({headless:true});
const root='http://127.0.0.1:8765/',errors=[];
const page=await browser.newPage({viewport:{width:1280,height:900}});
page.on('pageerror',e=>errors.push(e.message));
await page.addInitScript(()=>{
  const original=Worker.prototype.postMessage;
  window.searchCount=0;
  Worker.prototype.postMessage=function(message,...rest){
    if(message?.type==='search')window.searchCount++;
    return original.call(this,message,...rest);
  };
});
try{
  await page.goto(root+'?host=DUW');
  await page.waitForFunction(()=>document.querySelector('#searchProgressBox')?.dataset.phase==='complete',{},{timeout:30000});
  const count=await page.evaluate(()=>window.searchCount);
  assert.equal(count,1);
  assert.equal(await page.locator('#landingExplore .landing-path').count(),3);
  for(const link of ['eppa.html','classification.html','half-size.html','obstacles.html','tours.html','tours.html#third','tours.html#obstacles'])
    assert(await page.locator('#landingExplore a[href="'+link+'"]').isVisible(),link);
  const sporadic=await page.locator('#landingExplore a[href^="classification.html#"]').getAttribute('href');
  const anchor=sporadic.split('#')[1];
  const html=await (await page.request.get(new URL(sporadic,root).href.split('#')[0])).text();
  assert(html.includes('id="'+anchor+'"'),sporadic);
  const hierarchy=await page.evaluate(()=>{
    const q=id=>document.getElementById(id);
    const before=(a,b)=>!!(a.compareDocumentPosition(b)&Node.DOCUMENT_POSITION_FOLLOWING);
    return before(q('landingExplore'),q('catalogueSearch'))&&
      before(q('mode'),document.querySelector('#searchForm button[type=submit]'))&&
      before(document.querySelector('#searchForm button[type=submit]'),q('exampleSporadic'))&&
      before(q('catalogueSearch'),q('catalogueResults'));
  });
  assert(hierarchy,'learning, search controls, examples and results should be in that order');
  // Native anchors preserve the exact current lookup and do not post
  // additional worker searches; the targets are also keyboard focusable.
  await page.locator('#jumpToCatalogue').focus();
  await page.keyboard.press('Enter');
  await page.waitForFunction(()=>location.hash==='#catalogueSearch');
  assert.equal(new URL(page.url()).searchParams.get('host'),'DUW');
  assert.equal(await page.evaluate(()=>document.activeElement.id),'catalogueSearch');
  await page.locator('#jumpToResults').click();
  assert.equal(new URL(page.url()).hash,'#catalogueResults');
  assert.equal(new URL(page.url()).searchParams.get('host'),'DUW');
  assert.equal(await page.evaluate(()=>window.searchCount),count);
  assert.equal(await page.locator('#hostCode').textContent(),'DUW');
  for(const width of [390,320]){
    await page.setViewportSize({width,height:844});
    await page.locator('#landingExplore').scrollIntoViewIfNeeded();
    assert(await page.locator('#landingExplore').evaluate(el=>el.scrollWidth<=el.clientWidth),'learning area overflows at '+width);
    const cards=await page.locator('.landing-path').evaluateAll(els=>els.map(e=>{const r=e.getBoundingClientRect();return {x:r.x,y:r.y,right:r.right};}));
    assert(cards.every(r=>r.x>=0&&r.right<=width+1),'card outside viewport at '+width);
    assert(cards[0].y<cards[1].y&&cards[1].y<cards[2].y,'mobile cards must stack');
    assert(await page.locator('#jumpToCatalogue').isVisible());
    assert(await page.locator('#searchForm button[type=submit]').isVisible());
  }
  assert.equal(errors.length,0,errors.join('\n'));
  console.log('Landing page: learning links, control hierarchy, keyboard navigation, unchanged query and mobile layout passed.');
}finally{await browser.close();}
