import assert from 'node:assert/strict';
import {chromium} from 'playwright';
import {parseSearchURL} from './search-url.mjs';
import {matchingExperiment,checkedCycle} from './half-size-model.mjs';
import {graphGeometry,dragAndCheck,validateEndpoints} from './test-graph-drag.mjs';
const browser=await chromium.launch({headless:true});
const root='http://127.0.0.1:8765/',errors=[];
const page=await browser.newPage({viewport:{width:1280,height:900}});
page.on('pageerror',e=>errors.push(e.message));
try{
  await page.goto(root+'half-size.html');
  const svg=page.locator('#matchingDrawing'),slider=page.locator('#selectionSize');
  await svg.locator('[data-draggable-vertex]').first().waitFor();
  assert.equal(await page.locator('h1').textContent(),'Why one half?');
  assert(!/\b(?:hosts?|occupancy|occupancies)\b/i.test(await page.locator('body').innerText()));
  const original=await graphGeometry(svg);
  await dragAndCheck(page,svg,'g[data-vertex="0"]',30,17);
  const dragged=await graphGeometry(svg);
  for(let k=1;k<=8;k++){
    await slider.fill(String(k));
    const m=matchingExperiment(k);
    assert.equal(await page.locator('#ratioValue').textContent(),k+'/8');
    assert.equal(Number(await page.locator('#internalCount').textContent()),m.internal);
    assert.equal(Number(await page.locator('#crossingCount').textContent()),m.crossing);
    assert.equal(await svg.locator('g[data-selected="true"]').count(),k);
    assert.equal(await svg.locator('line[data-relation="orbital"][data-highlighted="true"]').count(),m.internal);
    const geometry=await graphGeometry(svg);validateEndpoints(geometry);
    assert.deepEqual(geometry[0].points.map(p=>p.slice(0,3)),dragged[0].points.map(p=>p.slice(0,3)));
  }
  await slider.fill('4');await page.locator('#matchingReset').click();
  assert.deepEqual(await graphGeometry(svg),original);
  for(const name of ['third','quarter']){
    const e=checkedCycle(name),card=page.locator('[data-cycle-example="'+name+'"]');
    const href=await card.locator('[data-example-link]').getAttribute('href');
    const parsed=parseSearchURL(new URL(href,root).searchParams);
    assert.equal(parsed.query,e.code);assert.deepEqual(parsed.vertices,e.selection);
    const example=card.locator('svg'),initial=await graphGeometry(example);
    await dragAndCheck(page,example,'g[data-vertex="0"]',18,10);
    await card.locator('.graph-reset').click();assert.deepEqual(await graphGeometry(example),initial);
  }
  // Real mobile touch input, not a synthetic pointer event. Both labelled
  // geometry and line endpoints are checked after the gesture.
  const context=await browser.newContext({viewport:{width:390,height:844},hasTouch:true,isMobile:true,deviceScaleFactor:2});
  const mobile=await context.newPage();mobile.on('pageerror',e=>errors.push(e.message));
  try{
    await mobile.goto(root+'half-size.html');
    const drawing=mobile.locator('#matchingDrawing');
    await drawing.locator('[data-draggable-vertex]').first().waitFor();await drawing.scrollIntoViewIfNeeded();
    assert(await mobile.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth));
    const original=await graphGeometry(drawing);
    const target=drawing.locator('g[data-vertex="0"]');
    const xy=await target.evaluate(el=>{
      const svg=el.ownerSVGElement,p=svg.createSVGPoint();p.x=Number(el.dataset.x);p.y=Number(el.dataset.y);
      const q=p.matrixTransform(svg.getScreenCTM());return {x:q.x,y:q.y};
    });
    const cdp=await context.newCDPSession(mobile);
    await cdp.send('Input.dispatchTouchEvent',{type:'touchStart',touchPoints:[xy]});
    await cdp.send('Input.dispatchTouchEvent',{type:'touchMove',touchPoints:[{x:xy.x+25,y:xy.y+19}]});
    await cdp.send('Input.dispatchTouchEvent',{type:'touchEnd',touchPoints:[]});
    const changed=await graphGeometry(drawing);validateEndpoints(changed);
    assert.notDeepEqual(changed[0].points.find(p=>p[0]===0),original[0].points.find(p=>p[0]===0));
    assert.equal(await mobile.locator('#selectionSize').inputValue(),'4');
  }finally{await context.close();}
  assert.equal(errors.length,0,errors.join('\n'));
  console.log('Half-size lesson: every slider state, geometry invariants, reset, catalogue links and mobile touch dragging passed.');
}finally{await browser.close();}
