import assert from 'node:assert/strict';
import {chromium} from 'playwright';
import {encode} from './core.mjs';
const browser=await chromium.launch({headless:true}),page=await browser.newPage({viewport:{width:1280,height:900}});
const errors=[],root='http://127.0.0.1:8765/';
page.on('pageerror',e=>errors.push(e.message));
const host=encode(Array.from({length:6},(_,i)=>Array.from({length:6},(_,j)=>i!==j)));
const edge=(u,v)=>page.locator('#drawing [data-graph-edge][data-u="'+u+'"][data-v="'+v+'"],#drawing [data-graph-edge][data-u="'+v+'"][data-v="'+u+'"]');
try{
  await page.goto(root+'?host='+encodeURIComponent(host));
  await page.waitForFunction(h=>document.querySelector('#hostCode').textContent===h,host);
  await page.selectOption('#layout','grid');
  await page.waitForFunction(()=>document.querySelector('#layoutNote').textContent==='Grid');
  const original=await page.locator('#drawing [data-graph-edge]').evaluateAll(es=>es.map(e=>[Number(e.dataset.u),Number(e.dataset.v)].sort((a,b)=>a-b).join(',')).sort());
  assert.equal(original.length,15);assert.equal(new Set(original).size,15);
  assert.equal(await edge(0,2).getAttribute('data-curved'),'true');
  assert.equal(await edge(0,1).getAttribute('data-curved'),'false');
  assert.equal(await edge(1,2).getAttribute('data-curved'),'false');
  assert.equal(await edge(0,2).getAttribute('data-route-clear'),'true');
  const clearance=await edge(0,2).evaluate(e=>{
    const v=document.querySelector('#drawing circle[data-v="1"]'),x=Number(v.getAttribute('cx')),y=Number(v.getAttribute('cy')),l=e.getTotalLength();
    let d=Infinity;for(let i=0;i<=100;i++){const p=e.getPointAtLength(l*i/100);d=Math.min(d,Math.hypot(x-p.x,y-p.y));}
    return {d,r:Number(v.getAttribute('r'))};
  });
  assert(clearance.d>clearance.r+2);
  assert.equal(await edge(0,2).getAttribute('stroke-dasharray'),null);
  await page.locator('#drawing circle[data-v="1"]').scrollIntoViewIfNeeded();
  const p=await page.locator('#drawing circle[data-v="1"]').evaluate(e=>{
    const svg=e.ownerSVGElement,pt=svg.createSVGPoint(),matrix=svg.getScreenCTM();pt.x=Number(e.getAttribute('cx'));pt.y=Number(e.getAttribute('cy'));const a=pt.matrixTransform(matrix);pt.y+=30;const b=pt.matrixTransform(matrix);return {a:{x:a.x,y:a.y},b:{x:b.x,y:b.y}};
  });
  await page.mouse.move(p.a.x,p.a.y);await page.mouse.down();await page.mouse.move(p.b.x,p.b.y,{steps:5});await page.mouse.up();
  await page.waitForFunction(()=>document.querySelector('#layoutNote').textContent==='Manually adjusted');
  assert.equal(await edge(0,2).getAttribute('data-curved'),'false');
  const after=await page.locator('#drawing [data-graph-edge]').evaluateAll(es=>es.map(e=>[Number(e.dataset.u),Number(e.dataset.v)].sort((a,b)=>a-b).join(',')).sort());
  assert.deepEqual(after,original);
  await page.selectOption('#layout','grid');assert.equal(await edge(0,2).getAttribute('data-curved'),'true');
  const sequence=await page.locator('#drawing [data-graph-edge]').evaluateAll(es=>es.map(e=>Number(e.dataset.highlighted==='true')));
  assert.deepEqual(sequence,sequence.slice().sort((a,b)=>a-b));
  assert.deepEqual(errors,[]);
  console.log('EDGE_ROUTING_CHROMIUM',JSON.stringify({host,edges:15,hiddenEdgeRescued:true,clearance:clearance.d,dragRestoresStraight:true,edgeSetPreserved:true,highlightOrderPreserved:true}));
}finally{await browser.close();}
