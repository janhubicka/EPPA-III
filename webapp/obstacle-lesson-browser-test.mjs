import assert from 'node:assert/strict';
import {chromium} from 'playwright';
import {parseSearchURL} from './search-url.mjs';
import {checkedObstacle,analyse} from './obstacle-model.mjs';
import {edgeList} from './core.mjs';
import {graphGeometry,dragAndCheck,validateEndpoints} from './test-graph-drag.mjs';
const browser=await chromium.launch({headless:true});
const page=await browser.newPage({viewport:{width:1280,height:900}}),errors=[];
const rootURL='http://127.0.0.1:8765/';
page.on('pageerror',e=>errors.push(e.message));
try{
  await page.goto(rootURL+'obstacles.html');
  assert.equal(await page.locator('h1').textContent(),'When symmetries get stuck');
  await page.locator('[data-obstacle="strict"] [data-draggable-vertex]').first().waitFor();
  assert(!/\b(?:hosts?|occupancy|occupancies)\b/i.test(await page.locator('body').innerText()));
  for(const name of ['strict','sensitive']){
    const e=checkedObstacle(name),root=page.locator('[data-obstacle="'+name+'"]'),svg=root.locator('svg'),select=root.locator('select');
    await svg.scrollIntoViewIfNeeded();
    const initial=await graphGeometry(svg);
    await dragAndCheck(page,svg,'g[data-vertex="0"]',24,14);
    const dragged=await graphGeometry(svg);
    for(const t of e.allowed){
      await select.selectOption(String(t));
      const a=analyse(e,t),geometry=await graphGeometry(svg);
      validateEndpoints(geometry);
      assert.deepEqual(geometry[0].points.map(p=>p.slice(0,3)),dragged[0].points.map(p=>p.slice(0,3)));
      assert.deepEqual(geometry[0].points.filter(p=>p[3]==='true').map(p=>p[0]),a.S);
      assert.deepEqual(geometry[0].edges.map(p=>p.slice(0,2).join(',')).sort(),edgeList(e.H).map(p=>p.join(',')).sort());
      assert.equal(await root.getAttribute('data-outcome'),a.good?'yes':'no');
      for(const [i,d] of a.distances.entries())assert.equal(await root.locator('[data-distance="'+i+'"]').textContent(),String(d));
      const parsed=parseSearchURL(new URL(await root.locator('.obstacle-link').getAttribute('href'),rootURL).searchParams);
      assert.equal(parsed.query,e.code);assert.deepEqual(parsed.vertices,a.S);
    }
    await root.locator('.show-paths').uncheck();
    assert.equal(await svg.locator('line[data-path="0"],line[data-path="1"],line[data-path="both"]').count(),0);
    await root.locator('.show-paths').check();
    await select.selectOption(String(e.initial));
    await root.locator('.graph-reset').click();
    assert.deepEqual(await graphGeometry(svg),initial);
  }
  const sensitive=page.locator('[data-obstacle="sensitive"]');
  await sensitive.locator('.obstacle-try-good').click();
  assert.equal(await sensitive.getAttribute('data-outcome'),'yes');
  await page.setViewportSize({width:390,height:844});
  assert(await page.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth));
  const link=await sensitive.locator('.obstacle-link').getAttribute('href'),a=analyse(checkedObstacle('sensitive'),4);
  await page.goto(new URL(link,rootURL).href);
  await page.waitForFunction(s=>document.querySelector('#hostCode')?.textContent===s.code&&
    document.querySelector('#selectedVertices')?.textContent==='Vertices: '+s.vertices.join(', '),{code:checkedObstacle('sensitive').code,vertices:a.S},{timeout:30000});
  await page.waitForFunction(()=>document.querySelector('#ordinary')?.textContent.trim().toLowerCase()==='yes',{},{timeout:30000});
  assert.equal(errors.length,0,errors.join('\n'));
  console.log('Obstacle guide browser test: exact diagrams, geometry, path controls, all placements, responsive layout and positive catalogue lookup passed.');
}finally{await browser.close();}
