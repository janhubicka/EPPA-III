import assert from 'node:assert/strict';
import {chromium} from 'playwright';
import {checked} from './eppa-lesson-model.mjs';
import {edgeList} from './core.mjs';
import {dragAndCheck,graphGeometry} from './test-graph-drag.mjs';
const browser=await chromium.launch({headless:true});
const page=await browser.newPage({viewport:{width:1280,height:900}}),errors=[];
page.on('pageerror',e=>errors.push(e.message));
const root='http://127.0.0.1:8765/';
try{
  await page.goto(root+'eppa.html');
  await page.waitForSelector('[data-lesson="cycle"] [data-vertex]');
  const heroImage=page.locator('.lesson-hero .lesson-mascot img');
  assert.equal(await heroImage.count(),1);
  await heroImage.evaluate(img=>img.decode());
  assert(await heroImage.evaluate(img=>img.complete&&img.naturalWidth>0));
  assert.equal(await page.locator('h1').textContent(),'Small symmetries, big extensions');
  assert(!/\b(?:hosts?|occupancy|occupancies)\b/i.test(await page.locator('body').innerText()));
  assert((await page.locator('#whats-next').innerText()).includes('|G| / |H|'));
  for(const name of ['cycle','petersen']){
    const e=checked(name),demo=page.locator('[data-lesson="'+name+'"]');
    for(const panel of ['source','image']){
      const svg=demo.locator('[data-panel="'+panel+'"]');
      const data=await svg.evaluate(el=>({
        nodes:[...el.querySelectorAll('[data-vertex]')].map(x=>[Number(x.dataset.vertex),x.dataset.selected==='true',x.dataset.mapped==='true']),
        edges:[...el.querySelectorAll('line[data-u]')].map(x=>[Number(x.dataset.u),Number(x.dataset.v),x.dataset.highlighted==='true'])
      }));
      assert.equal(data.nodes.length,e.B.length);
      assert.deepEqual(data.nodes.filter(x=>x[1]).map(x=>x[0]),e.selection);
      assert.deepEqual(data.nodes.filter(x=>x[2]).map(x=>x[0]),(panel==='source'?e.domain:e.image).slice().sort((a,b)=>a-b));
      assert.deepEqual(data.edges.map(x=>x.join(',')).sort(),edgeList(e.B).map(([u,v])=>[u,v,e.selection.includes(u)&&e.selection.includes(v)].join(',')).sort());
    }
    const source=demo.locator('[data-panel="source"]');
    await source.scrollIntoViewIfNeeded();
    const original=await graphGeometry(source);
    await dragAndCheck(page,source,'g[data-vertex="0"]',21,15);
    const dragged=await graphGeometry(source);
    const btn=demo.locator('.lesson-toggle');
    await btn.click();
    assert.equal(await btn.getAttribute('aria-pressed'),'true');
    // A reveal changes the proof highlight, not the dragged coordinates.
    assert.deepEqual((await graphGeometry(source)).map(r=>r.points),dragged.map(r=>r.points));
    assert.equal(await demo.locator('.lesson-result').getAttribute('data-outcome'),name==='cycle'?'yes':'no');
    if(name==='cycle'){
      assert.equal(await demo.locator('.lesson-map-pair').count(),5);
      assert.equal(await demo.locator('[data-panel="source"] [data-mapped="true"]').count(),5);
    }else{
      assert.equal(await demo.locator('[data-panel="source"] [data-common-neighbour="9"]').count(),1);
      assert.equal(await demo.locator('[data-panel="image"] [data-common-neighbour]').count(),0);
    }
    await btn.click();
    assert.equal(await btn.getAttribute('aria-pressed'),'false');
    assert.equal(await demo.locator('.lesson-map-pair').count(),e.domain.length);
    await demo.locator('.graph-reset').click();
    assert.deepEqual(await graphGeometry(source),original);
  }
  await page.setViewportSize({width:390,height:844});
  assert(await page.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth));
  const url=await page.locator('[data-lesson-link="cycle"]').getAttribute('href');
  await page.goto(new URL(url,root).href);
  await page.waitForFunction(()=>document.querySelector('#hostCode')?.textContent==='DUW'&&document.querySelector('#selectedVertices')?.textContent==='Vertices: 0, 2, 4',{},{timeout:30000});
  assert.equal(errors.length,0,errors.join('\n'));
  console.log('EPPA lesson browser test passed: exact diagrams, both reveal controls, mobile layout and catalogue navigation.');
}finally{await browser.close();}
