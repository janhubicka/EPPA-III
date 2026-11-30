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
  // Reproduce Colin's reported real graph, not merely a complete grid.
  await page.goto(root+'?host=EUxo');
  await page.waitForFunction(()=>document.querySelector('#hostCode').textContent==='EUxo');
  async function checkClear(svgId,vertexSelector,idField){
    return page.locator(svgId).evaluate((svg,{vertexSelector,idField})=>{
      const V=[...svg.querySelectorAll(vertexSelector)].map(v=>({id:Number(v.dataset[idField]),x:Number(v.getAttribute('cx')),y:Number(v.getAttribute('cy')),r:Number(v.getAttribute('r'))}));
      const E=[...svg.querySelectorAll('[data-graph-edge]')],bad=[];let min=Infinity;
      for(const e of E){
        const u=Number(e.dataset.u),v=Number(e.dataset.v),length=e.getTotalLength(),stroke=Number(e.getAttribute('stroke-width'))/2;
        for(const p of V)if(p.id!==u&&p.id!==v){
          let gap=Infinity;
          for(let k=0;k<=256;k++){const a=e.getPointAtLength(length*k/256);gap=Math.min(gap,Math.hypot(a.x-p.x,a.y-p.y)-p.r-stroke);}
          min=Math.min(min,gap);if(gap<2.8)bad.push([u,v,p.id,gap]);
        }
      }
      return {edges:E.length,curved:E.filter(e=>e.localName==='path').length,bad,min};
    },{vertexSelector,idField});
  }
  for(const kind of ['auto','grid','rows','circle','blocks','force']){
    await page.selectOption('#layout',kind);
    const test=await checkClear('#drawing','circle[data-v]','v');
    assert.equal(test.edges,9);assert.deepEqual(test.bad,[],kind+' prism collisions');
    if(kind==='auto'){
      assert.equal(test.curved,0);assert.equal(await page.locator('#layoutNote').textContent(),'Planar triangular prism');
    }
    console.log('PRISM_BROWSER_LAYOUT',kind,JSON.stringify(test));
  }
  await page.selectOption('#mode','host');
  await page.fill('#query','EUxo');
  if(!await page.locator('#graphEditor').isVisible())await page.click('#toggleEditor');
  await page.selectOption('#editorLayout','grid');
  const q=await checkClear('#queryDrawing','circle[data-editor-v]','editorV');
  assert.equal(q.edges,9);assert.deepEqual(q.bad,[]);assert(q.curved>0);
  // Hit-testing follows the rescued curve, not the invisible old segment.
  const path=page.locator('#queryDrawing path[data-editor-edge]').first();
  assert(await path.count());
  const d=await path.getAttribute('d'),ids=(await path.getAttribute('data-editor-edge')).split(',');
  assert.equal(d,await page.locator('#queryDrawing [data-graph-edge][data-u="'+ids[0]+'"][data-v="'+ids[1]+'"]').getAttribute('d'));
  await path.focus();await page.keyboard.press('Enter');
  assert.notEqual(await page.inputValue('#query'),'EUxo');
  assert.deepEqual(errors,[]);
  console.log('EDGE_ROUTING_CHROMIUM',JSON.stringify({host,edges:15,hiddenEdgeRescued:true,clearance:clearance.d,dragRestoresStraight:true,edgeSetPreserved:true,highlightOrderPreserved:true}));
}finally{await browser.close();}
