import assert from 'node:assert/strict';
import {chromium} from 'playwright';
const base='http://127.0.0.1:8765/';
const browser=await chromium.launch({headless:true});
const page=await browser.newPage({viewport:{width:1280,height:900}});
const errors=[];page.on('pageerror',e=>errors.push(e.message));
const waitDone=async()=>{
  await page.waitForFunction(()=>['complete','error'].includes(document.querySelector('#searchProgressBox')?.dataset.phase),{},{timeout:120000});
  assert.equal(await page.locator('#searchProgressBox').getAttribute('data-phase'),'complete',await page.locator('#progress').textContent());
};
const cardCheck=async()=>{
  const cards=page.locator('#results .result');
  assert.equal(await cards.count(),25);
  assert.equal(await page.locator('#results .result code').count(),0,'graph6 must not be displayed on result cards');
  assert.equal(await page.locator('#results .result .result-size').count(),25);
  assert(await cards.first().evaluate(e=>{
    const a=e.querySelector('.result-size'),b=e.querySelector('.result-class');
    return a&&b&&b.getBoundingClientRect().top>=a.getBoundingClientRect().bottom&&
      !e.innerText.includes(e.dataset.host)&&a.innerText.includes('vertices');
  }),'size and classification should occupy separate rows');
};
async function scrollCheck(width,height){
  await page.setViewportSize({width,height});
  await page.evaluate(()=>{
    const list=document.querySelector('#results');
    list.scrollTop=0;
    const target=document.querySelector('.workspace');
    window.scrollTo(0,window.scrollY+target.getBoundingClientRect().top-12);
  });
  const before=await page.evaluate(()=>{
    const e=document.querySelector('#results'),r=e.getBoundingClientRect(),p=document.querySelector('#detailPanel');
    return {scrollY,detailTop:p.scrollTop,detailY:p.getBoundingClientRect().top,x:r.left+r.width/2,y:(Math.max(r.top,0)+Math.min(r.bottom,innerHeight))/2,
      scrollHeight:e.scrollHeight,clientHeight:e.clientHeight,overflow:getComputedStyle(e).overflowY,overscroll:getComputedStyle(e).overscrollBehaviorY};
  });
  assert(before.scrollHeight>before.clientHeight+100,JSON.stringify(before));
  assert.equal(before.overflow,'auto');
  assert.equal(before.overscroll,'contain');
  assert(before.y>0&&before.y<height);
  await page.mouse.move(before.x,before.y);await page.mouse.wheel(0,430);
  await page.waitForFunction(()=>document.querySelector('#results').scrollTop>0);
  await page.waitForTimeout(120);
  const after=await page.evaluate(()=>({
    scrollY,detailTop:document.querySelector('#detailPanel').scrollTop,
    detailY:document.querySelector('#detailPanel').getBoundingClientRect().top,
    listTop:document.querySelector('#results').scrollTop
  }));
  assert(Math.abs(after.scrollY-before.scrollY)<2,'Scrolling the result list moved the document');
  assert.equal(after.detailTop,before.detailTop,'Scrolling the list moved the detail panel');
  assert(Math.abs(after.detailY-before.detailY)<2,'Scrolling the list moved the detail panel on screen');
  await page.evaluate(()=>{const e=document.querySelector('#results');e.scrollTop=e.scrollHeight;});
  await page.mouse.wheel(0,400);await page.waitForTimeout(180);
  assert(Math.abs(await page.evaluate(()=>scrollY)-before.scrollY)<2,'Result scroll chained to the page at bottom');
  console.log('INDEPENDENT_SCROLL_VERIFIED',JSON.stringify({width,height,clientHeight:before.clientHeight,scrollHeight:before.scrollHeight,scrolled:after.listTop}));
}
try{
  await page.goto(base+'?min=20&max=20');
  await waitDone();await cardCheck();
  await scrollCheck(1280,900);
  await scrollCheck(1280,500);
  // Selecting a visible result from the scrolled pane updates H on the right,
  // while retaining graph6 in the detailed, copyable data section.
  const last=page.locator('#results .result').last(),code=await last.getAttribute('data-host');
  await last.click();
  await page.waitForFunction(c=>document.querySelector('#hostCode')?.textContent===c,code,{timeout:30000});
  assert.equal(await last.getAttribute('aria-pressed'),'true');
  assert.equal(await page.locator('#hostCode').textContent(),code);
  assert(await page.locator('#copyHost').count());
  await scrollCheck(390,844);
  assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1),'Mobile horizontal overflow');
  assert.deepEqual(errors,[]);
  console.log('RESULT_CARD_LAYOUT_AND_SCROLL_VERIFIED');
}finally{await browser.close();}
