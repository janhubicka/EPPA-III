import assert from 'node:assert/strict';
import {chromium} from 'playwright';
const browser=await chromium.launch({headless:true});
const page=await browser.newPage({viewport:{width:1280,height:1000}});
const errors=[];
async function clickExample(selector){const d=page.locator('details.landing-quick-searches');if(await d.count()&&!await d.evaluate(el=>el.open))await d.locator('summary').click();await page.click(selector);}
page.on('pageerror',e=>errors.push(e.message));
try{
  // This test exercises the preserved legacy fallback. compact-browser-test.mjs tests indexed browsing independently.
  await page.route('**/compact-catalogue/index.json',route=>route.fulfill({status:404,body:''}));
  // Hold a later order so the progress state is observable before completion.
  let release;const held=new Promise(r=>release=r);
  await page.route(/\/catalogue\/eppa06\.jsonl(?:\.gz)?$/,async route=>{await held;await route.continue();},{times:1});
  // Capture the actual search messages, not just the checkbox appearances.
  await page.addInitScript(()=>{
    const original=Worker.prototype.postMessage;
    Worker.prototype.postMessage=function(message,...rest){
      if(message?.type==='search')window.lastSearch=structuredClone(message);
      return original.call(this,message,...rest);
    };
  });
  await page.goto('http://127.0.0.1:8765/');
  await page.waitForFunction(()=>document.querySelector('#progress').textContent.includes('Loading order 6'),{},{timeout:60000});
  const published=await page.evaluate(async()=>{const m=await (await fetch('catalogue/index.json')).json();return {total:m.orders.reduce((s,r)=>s+r.hosts,0),max:m.orders.at(-1).order};});
  assert.equal(await page.inputValue('#min'),'1');assert.equal(await page.inputValue('#max'),String(published.max));
  for(const id of ['limitOrder','limitOccupancy','connected','coconnected'])assert(!await page.locator('#'+id).isChecked(),id);
  for(const id of ['min','max','ratio'])assert(await page.locator('#'+id).isDisabled(),id);
  assert(await page.locator('#userGuide summary').isVisible());
  await page.locator('#userGuide summary').click();assert(await page.locator('.guide-content').isVisible());
  await page.locator('#userGuide summary').click();
  assert(await page.locator('#showBlocks').isChecked(),'imprimitivity overlay enabled by default');
  const initial=await page.evaluate(()=>window.lastSearch);
  assert.equal(initial.min,1);assert.equal(initial.max,published.max);assert.equal(initial.ratio,'0');
  assert(!initial.connected&&!initial.coconnected&&initial.primitive&&initial.imprimitive);
  assert.deepEqual(initial.classification,['1','2','3a','3b','3c','4','other','unknown']);
  assert(await page.locator('#searchProgress').isVisible());
  assert.equal(await page.locator('#searchProgressBox').getAttribute('data-phase'),'running');
  assert.equal(await page.locator('#searchProgress').evaluate(el=>el.value),12);
  assert.equal(await page.locator('#searchProgress').evaluate(el=>el.max),published.total);
  assert((await page.locator('#searchProgressText').textContent()).includes('more results may appear'));
  release();
  await page.waitForFunction(()=>document.querySelector('#progress').textContent.includes('nonmatches'),{},{timeout:120000});
  assert.equal(await page.locator('#searchProgressBox').getAttribute('data-phase'),'complete');
  assert.equal(await page.locator('#searchProgress').evaluate(el=>el.value),published.total);
  assert.equal(await page.locator('#resultCount').textContent(),published.total.toLocaleString('en-US')+' witnesses');
  await page.check('#limitOrder');await page.fill('#max','5');await page.click('#allOrders');
  assert(!await page.locator('#limitOrder').isChecked());assert.equal(await page.inputValue('#max'),String(published.max));
  await page.waitForFunction(()=>document.querySelector('#resultCount').textContent!=='0 witnesses',{},{timeout:60000});
  await page.waitForSelector('#drawing circle[data-v]');
  // The selected graph takes visual priority over its controls and metadata.
  const hierarchy=await page.evaluate(()=>{
    const q=id=>document.getElementById(id),before=(a,b)=>!!(q(a).compareDocumentPosition(q(b))&Node.DOCUMENT_POSITION_FOLLOWING);
    const controls=['layout','orbit','edit','showBlocks','prevVariant','nextVariant','rerank','weightVertex','setWeight','saveLayout','loadLayout'];
    const metadata=['hostCode','hostHog','hostFacts','hostCases','subCode','pairCases','ordinary','coherence','obstaclesPanel'];
    return before('hostTitle','drawing')&&controls.every(id=>before('drawing',id)&&metadata.every(m=>before(id,m)));
  });
  assert(hierarchy,'drawing must precede controls, which precede all catalogue metadata');
  // Both panels have independent desktop scroll containers. A result
  // selection must not reset the left list's position.
  await page.locator('.workspace').evaluate(e=>e.scrollIntoView({block:'start'}));
  const scrollBefore=await page.evaluate(()=>{
    const list=document.querySelector('#results'),detail=document.querySelector('#detailPanel');
    return {y:window.scrollY,right:detail.scrollTop,client:list.clientHeight,height:list.scrollHeight};
  });
  assert(scrollBefore.height>scrollBefore.client);
  await page.locator('#results').evaluate(e=>{e.scrollTop=Math.min(550,e.scrollHeight-e.clientHeight);});
  const beforeClick=await page.evaluate(()=>{
    const list=document.querySelector('#results'),detail=document.querySelector('#detailPanel'),box=list.getBoundingClientRect();
    const row=[...list.children].find(b=>{const r=b.getBoundingClientRect();return r.top>=box.top&&r.bottom<=box.bottom;});
    return {top:list.scrollTop,y:window.scrollY,right:detail.scrollTop,host:row?.dataset.host,index:[...list.children].indexOf(row)};
  });
  assert(beforeClick.top>0);assert(beforeClick.host);assert.equal(beforeClick.y,scrollBefore.y);assert.equal(beforeClick.right,scrollBefore.right);
  await page.locator('#results .result').nth(beforeClick.index).click();
  await page.waitForFunction(code=>document.querySelector('#hostCode').textContent===code,beforeClick.host);
  assert.equal(await page.locator('#results').evaluate(e=>e.scrollTop),beforeClick.top);
  await page.waitForFunction(()=>document.querySelector('#results .active svg')?.dataset.layoutReady==='true');
  const sameLayout=await page.evaluate(()=>{
    const mini=document.querySelector('#results .active svg'),main=document.querySelector('#drawing');
    const circles=[...mini.querySelectorAll('[data-mini-v]')];
    return circles.length>0&&mini.getAttribute('viewBox')===main.getAttribute('viewBox')&&circles.every(c=>{
      const d=main.querySelector('[data-v="'+c.dataset.miniV+'"]');return d&&d.getAttribute('cx')===c.getAttribute('cx')&&d.getAttribute('cy')===c.getAttribute('cy');
    });
  });
  assert(sameLayout,'thumbnail must use the exact default coordinates');
  await page.selectOption('#mode','host');
  await page.fill('#query','DUW');
  await page.click('button[type=submit]');
  await page.waitForFunction(()=>document.querySelector('#hostCode').textContent==='DUW',{},{timeout:30000});
  await page.waitForFunction(()=>document.querySelector('#coherence').textContent==='Yes',{},{timeout:30000});
  await page.waitForFunction(()=>document.querySelector('#hostCases').textContent.includes('Case 1:'),{},{timeout:30000});
  await page.waitForFunction(()=>document.querySelector('#rankingStatus').textContent.includes('ranked choices'),{},{timeout:30000});
  await page.selectOption('#layout','grid');
  await page.waitForFunction(()=>document.querySelector('#rankingStatus').textContent.includes('ranked choices'),{},{timeout:30000});
  const node=page.locator('#drawing circle[data-v="0"]');
  const before=await node.getAttribute('cx');
  await node.scrollIntoViewIfNeeded();
  const rect=await node.evaluate(el=>{const r=el.getBoundingClientRect();return {x:r.x,y:r.y,width:r.width,height:r.height};});
  assert(rect.width>0&&rect.height>0);
  await page.mouse.move(rect.x+rect.width/2,rect.y+rect.height/2);
  await page.mouse.down();
  await page.mouse.move(rect.x+rect.width/2+25,rect.y+rect.height/2+20,{steps:5});
  await page.mouse.up();
  assert.notEqual(await node.getAttribute('cx'),before);
  await page.check('#edit');
  await node.click();
  await page.click('#checkSelection');
  await page.waitForFunction(()=>document.querySelector('#ordinary').textContent==='Yes',{},{timeout:30000});
  await page.selectOption('#mode','extension');
  await page.check('#limitOrder');await page.check('#limitOccupancy');
  await page.fill('#min','4');await page.fill('#max','5');await page.fill('#query','A_');await page.fill('#ratio','0');
  await page.click('button[type=submit]');
  await page.waitForFunction(()=>document.querySelector('#progress').textContent.includes('nonmatches'),{},{timeout:30000});
  assert.notEqual(await page.locator('#resultCount').textContent(),'0 witnesses');
  await page.locator('#results button').first().click();
  await page.waitForFunction(()=>document.querySelector('#subCode').textContent==='A_',{}, {timeout:30000});
  await clickExample('#exampleNoncoherent');
  await page.waitForFunction(()=>document.querySelector('#hostCode').textContent==='Ms_??@eTPeHWJOF_?'&&document.querySelector('#coherence').textContent==='No',{},{timeout:30000});
  assert.equal(await page.locator('#ordinary').textContent(),'Yes');
  assert.equal(await page.locator('#selectedVertices').textContent(),'Vertices: 0, 1, 2, 8');
  const link=new URL('http://127.0.0.1:8765/');link.searchParams.set('host','Ms_??@eTPeHWJOF_?');link.searchParams.set('vertices','0,1,2,8');
  await page.goto(link.href);
  await page.waitForFunction(()=>document.querySelector('#coherence').textContent==='No',{},{timeout:30000});
  assert.equal(await page.locator('#selectedVertices').textContent(),'Vertices: 0, 1, 2, 8');
  await clickExample('#exampleCrown');
  await page.waitForFunction(()=>document.querySelector('#hostCode').textContent.startsWith('UsaCCA?')&&document.querySelector('#coherence').textContent==='Yes',{},{timeout:30000});
  assert.equal(await page.locator('#ordinary').textContent(),'Yes');
  // Draw a three-vertex path without typing graph6; search for its
  // witnesses and check that the labelled query is actually highlighted.
  await page.selectOption('#mode','extension');
  if(!await page.locator('#graphEditor').isVisible())await page.click('#toggleEditor');
  await page.selectOption('#graphPreset','empty');
  await page.fill('#presetOrder','3');await page.click('#loadPreset');
  assert.equal(await page.inputValue('#query'),'B?');
  await page.locator('#queryDrawing [data-editor-v="0"]').click();
  await page.locator('#queryDrawing [data-editor-v="1"]').click();
  await page.locator('#queryDrawing [data-editor-v="1"]').click();
  await page.locator('#queryDrawing [data-editor-v="2"]').click();
  const pathCode=await page.inputValue('#query');
  assert.equal(pathCode,'Bg');
  assert.equal(await page.locator('#queryStats').textContent(),'3 vertices · 2 edges');
  await page.click('#addQueryVertex');
  assert.equal(await page.locator('#queryStats').textContent(),'4 vertices · 2 edges');
  await page.selectOption('#editorMode','delete');
  await page.locator('#queryDrawing [data-editor-v="3"]').click();
  assert.equal(await page.inputValue('#query'),pathCode);
  await page.click('#undoQuery');
  assert.equal(await page.locator('#queryStats').textContent(),'4 vertices · 2 edges');
  await page.click('#redoQuery');assert.equal(await page.inputValue('#query'),pathCode);
  await page.selectOption('#editorMode','edges');
  await page.locator('#matrixDetails summary').click();
  await page.locator('#queryMatrix [data-edge="0,2"]').click();
  assert.equal(await page.inputValue('#query'),'Bw');
  await page.click('#undoQuery');assert.equal(await page.inputValue('#query'),pathCode);
  await page.fill('#query','A@');
  assert.equal(await page.locator('#queryStats').textContent(),'Invalid or empty graph6');
  assert(await page.locator('#addQueryVertex').isDisabled());
  await page.fill('#query',pathCode);
  assert.equal(await page.locator('#queryStats').textContent(),'3 vertices · 2 edges');
  await page.check('#limitOrder');await page.check('#limitOccupancy');
  await page.fill('#min','3');await page.fill('#max','6');await page.fill('#ratio','0');
  await page.click('button[type=submit]');
  await page.waitForFunction(()=>document.querySelector('#progress').textContent.includes('nonmatches'),{},{timeout:30000});
  assert.notEqual(await page.locator('#resultCount').textContent(),'0 witnesses');
  await page.waitForFunction(()=>document.querySelector('#size').textContent.startsWith('3 / '),{},{timeout:30000});
  await page.click('#useSelectionQuery');
  assert.equal(await page.inputValue('#mode'),'extension');
  assert.equal(await page.locator('#queryStats').textContent(),'3 vertices · 2 edges');
  assert(await page.locator('#graphEditor').isVisible());
  // Host links bypass size limits and reset filters; the default scope
  // includes disconnected witnesses and both complement orientations.
  assert.equal(await page.locator('h1').textContent(),'EPPA witness database');
  assert(await page.locator('.mascot img').evaluate(e=>e.complete&&e.naturalWidth>0));
  const favicon=await page.evaluate(async()=>{
    const icon=document.querySelector('link[rel="icon"]');
    if(!icon)throw Error('Missing website favicon');
    const response=await fetch(icon.href);
    if(!response.ok)throw Error('Favicon HTTP '+response.status);
    const bytes=await response.arrayBuffer();
    const hash=[...new Uint8Array(await crypto.subtle.digest('SHA-256',bytes))].map(b=>b.toString(16).padStart(2,'0')).join('');
    const bitmap=await createImageBitmap(new Blob([bytes],{type:'image/png'}));
    const result={width:bitmap.width,height:bitmap.height,hash};bitmap.close();return result;
  });
  assert.deepEqual(favicon,{width:64,height:64,hash:'9b5012ba6b167bb2597ffd5c3968ad32b5886e674a8817f459fcd55ed536b0c7'});
  await clickExample('#exampleCrown');
  await page.waitForFunction(()=>document.querySelector('#hostCode').textContent.startsWith('UsaCCA?')&&document.querySelector('#hostFacts').textContent.includes('imprimitive'),{},{timeout:30000});
  assert(await page.locator('#obstaclesPanel').evaluate(e=>e.open));
  await page.click('#jumpObstacles');
  await page.waitForFunction(()=>!document.querySelector('#obstacleDetail').hidden,{},{timeout:30000});
  await page.waitForFunction(()=>document.querySelector('#obstacleDescription').textContent.includes('Strict forbidden'),{},{timeout:30000});
  assert(await page.locator('#obstacleDrawing circle[fill="#c64d50"]').count()>0);
  assert.equal(await page.locator('#obstacleDrawing circle').count(),3);
  // Crown: both the matched pairs and the two bipartition blocks are
  // genuine, distinct systems. Neither overlay changes the selection.
  // A legacy host URL restores the default auto layout. Explicitly choose
  // grid here, then let reranking finish before testing the overlay alone.
  await page.selectOption('#layout','grid');
  await page.waitForFunction(()=>document.querySelector('#rankingStatus').textContent.includes('ranked choices'),{},{timeout:30000});
  const selectedBeforeBlocks=await page.locator('#selectedVertices').textContent();
  const searchBeforeBlocks=await page.evaluate(()=>window.lastSearch);
  assert(await page.locator('#showBlocks').isChecked());
  await page.waitForFunction(()=>document.querySelectorAll('#drawing [data-block-pair]').length===11);
  assert.equal(await page.locator('#blockSystem option').count(),2);
  assert.equal(await page.locator('#drawing circle[data-v]').count(),22);
  assert.equal(await page.locator('#obstacleDrawing [data-block-pair]').count(),0);
  await page.check('#obstacleInHost');
  assert.equal(await page.locator('#obstacleDrawing [data-block-pair]').count(),11);
  await page.selectOption('#blockSystem',{label:'#2 · 2 blocks × 11 vertices'});
  assert.equal(await page.locator('#drawing [data-block-ring]').count(),22);
  assert.equal(await page.locator('#obstacleDrawing [data-block-ring]').count(),22);
  assert.equal(await page.locator('#drawing [data-block-pair]').count(),0);
  assert.equal(await page.locator('#drawing [data-block-ring]').evaluateAll(nodes=>new Set(nodes.map(n=>n.getAttribute('fill'))).size),2);
  assert.equal(await page.locator('#selectedVertices').textContent(),selectedBeforeBlocks);
  await page.uncheck('#showBlocks');
  assert.equal(await page.locator('#drawing [data-block-ring], #drawing [data-block-pair]').count(),0);
  assert.equal(await page.locator('#obstacleDrawing [data-block-ring], #obstacleDrawing [data-block-pair]').count(),0);
  await page.uncheck('#obstacleInHost');
  const viewURL=page.url(),viewParams=new URL(viewURL).searchParams;
  assert.equal(viewParams.get('layout'),'grid');assert.equal(viewParams.get('blocks'),'0');
  assert.equal(viewParams.get('blockHost'),viewParams.get('host'));assert(viewParams.has('blockSystem'));
  assert.deepEqual(await page.evaluate(()=>window.lastSearch),searchBeforeBlocks);
  // Opening the shared link restores the layout and the labelled partition
  // before drawing, even with the overlay temporarily disabled.
  const friend=await browser.newPage({viewport:{width:1280,height:1000}});
  friend.on('pageerror',e=>errors.push(e.message));
  try{
    await friend.goto(viewURL);
    await friend.waitForFunction(code=>document.querySelector('#hostCode').textContent===code,viewParams.get('host'),{timeout:30000});
    assert.equal(await friend.inputValue('#layout'),'grid');
    assert(!await friend.locator('#showBlocks').isChecked());
    assert.equal(await friend.inputValue('#blockSystem'),'1');
    assert.equal(await friend.locator('#drawing [data-block-ring], #drawing [data-block-pair]').count(),0);
    await friend.check('#showBlocks');
    assert.equal(await friend.locator('#drawing [data-block-ring]').count(),22);
    assert.equal(new URL(friend.url()).searchParams.get('blocks'),null);
  }finally{await friend.close();}
  // On the blow-up, an independent triple can have a good or bad
  // embedding. Exercise its red embedding-sensitive view.
  await page.selectOption('#mode','host');
  await page.fill('#query','XsaCCA?_C?N_^?^?N_Bw??~{B~oF~_F~_B~o^}?B~o?N~??^}??');
  await page.click('button[type=submit]');
  await page.waitForFunction(()=>document.querySelector('#hostCode').textContent.startsWith('XsaCCA?')&&!document.querySelector('#obstacleDetail').hidden,{},{timeout:30000});
  const sensitive=await page.locator('#obstacleOrbit option').evaluateAll(opts=>opts.find(o=>o.textContent.includes('embedding-sensitive'))?.value);
  assert.notEqual(sensitive,undefined);
  await page.selectOption('#obstacleOrbit',sensitive);
  assert((await page.locator('#obstacleDescription').textContent()).includes('Embedding-sensitive'));
  assert.equal(await page.locator('#obstacleDrawing circle').count(),25);
  const manifest=await page.evaluate(async()=>await (await fetch('analysis/index.json')).json());
  if(manifest.method==='native-bfs')assert((await page.locator('#obstacleDescription').textContent()).includes('Nonextendible partial automorphism:'));
  await page.check('#obstaclePositive');
  assert(await page.locator('#obstacleDrawing circle[fill="#18806e"]').count()>0);
  await clickExample('#examplePentagon');
  await page.waitForFunction(()=>document.querySelector('#hostCode').textContent==='DUW'&&document.querySelector('#obstaclesStatus').textContent.includes('No EPPA obstacles'),{},{timeout:30000});
  await page.check('#showBlocks');
  assert((await page.locator('#blockStatus').textContent()).includes('Primitive'));
  assert.equal(await page.locator('#drawing [data-block-ring], #drawing [data-block-pair]').count(),0);
  // Reset changes every search control and clears the editor/share state.
  await page.selectOption('#mode','extension');await page.fill('#query','A_');
  if(!await page.locator('#graphEditor').isVisible())await page.click('#toggleEditor');
  await page.check('#limitOrder');await page.check('#limitOccupancy');
  await page.fill('#min','23');await page.fill('#max','25');await page.fill('#ratio','1/3');
  await page.locator('#advancedFilters').evaluate(e=>e.open=true);
  await page.check('#connected');await page.check('#coconnected');
  await page.uncheck('#primitive');await page.check('#nonhomogeneous');await page.check('#coherentOnly');
  await page.click('#resetSearch');
  assert.equal(await page.inputValue('#mode'),'occupancy');
  assert.equal(await page.inputValue('#min'),'1');assert.equal(await page.inputValue('#max'),String(published.max));
  assert.equal(await page.inputValue('#ratio'),'1/2');assert.equal(await page.inputValue('#query'),'');
  for(const id of ['primitive','imprimitive'])assert(await page.locator('#'+id).isChecked(),id);
  for(const id of ['limitOrder','limitOccupancy','connected','coconnected','nonhomogeneous','coherentOnly','noncoherentOnly'])assert(!await page.locator('#'+id).isChecked(),id);
  for(const id of ['min','max','ratio'])assert(await page.locator('#'+id).isDisabled(),id);
  assert(!await page.locator('#graphEditor').isVisible());
  assert(!new URL(page.url()).searchParams.has('host'));
  assert(await page.locator('#showBlocks').isChecked()); // view preference is independent of search
  // Stop the second full default search, having already verified it once.
  await page.click('#stop');
  const presets=[
    ['exampleSporadic',['4'],'1/2',true],
    ['examplePrimitive',['1','2','3a','3b','3c','4'],'1/2',false],
    ['exampleClassified',['1','2','3a','3b','3c','4'],'1/2',true],
    ['exampleBeyondHalf',['other'],'1/3',true]
  ];
  for(const [id,classes,ratio,imprimitive] of presets){
    await clickExample('#'+id);
    const s=await page.evaluate(()=>window.lastSearch);
    assert.equal(s.mode,'occupancy');assert.equal(s.min,1);assert.equal(s.max,published.max);assert.equal(s.ratio,ratio);
    assert.deepEqual(s.classification,classes);assert(s.primitive&&s.imprimitive===imprimitive&&!s.connected&&!s.coconnected);
    assert(await page.locator('#limitOccupancy').isChecked());assert(!await page.locator('#limitOrder').isChecked());
    assert(await page.locator('#ratio').isEnabled());assert(await page.locator('#min').isDisabled());
    const params=new URL(page.url()).searchParams;
    assert.equal(params.get('occupancy'),ratio);assert.deepEqual(params.get('classes').split(','),classes);
    assert.equal(params.get('group'),imprimitive?null:'primitive');
    assert(!params.has('min')&&!params.has('max')&&!params.has('host'));
    assert(await page.locator('#copySearchLink').isEnabled());
    await page.click('#stop');
  }
  // Compare the visible unlisted filter with the actual sparse case file.
  // The known case filters are independent of the occupancy restriction.
  const expected=await page.evaluate(async()=>{
    const {loadStorage,readDataText,readDataJSON}=await import(new URL('catalogue-io.mjs',location.href).href);
    const packed=await loadStorage(new URL('catalogue',location.href).href);
    const data=(await readDataText('catalogue/eppa08.jsonl',packed)).trim().split('\n').map(JSON.parse);
    const cases=await readDataJSON('cases/cases08.json',packed);
    const meta=await readDataJSON('analysis/filters08.json',packed);
    const rows=data.filter(r=>meta[r.host_graph6].connected&&meta[r.host_graph6].coconnected&&(!cases[r.host_graph6]||(cases[r.host_graph6].status==='complete'&&cases[r.host_graph6].outer_cases.length===0)));
    return [rows.length,rows.filter(r=>r.witnesses.some(w=>w.selected_vertices.length>=4)).length];
  });
  assert(expected[0]>0);
  await page.locator('#advancedFilters').evaluate(e=>e.open=true);
  await page.check('#connected');await page.check('#coconnected');
  await page.click('#classOtherOnly');
  for(const k of ['1','2','3a','3b','3c','4','unknown'])assert(!await page.locator('#class-'+k).isChecked());
  assert(await page.locator('#class-other').isChecked());
  await page.check('#limitOrder');await page.check('#limitOccupancy');
  await page.fill('#min','8');await page.fill('#max','8');await page.fill('#ratio','1/2');
  await page.click('button[type=submit]');
  await page.waitForFunction(()=>document.querySelector('#progress').textContent.includes('nonmatches'),{},{timeout:30000});
  assert.equal(await page.locator('#resultCount').textContent(),expected[1]+' witnesses');
  await page.fill('#ratio','0');await page.click('button[type=submit]');
  await page.waitForFunction(()=>document.querySelector('#progress').textContent.includes('nonmatches'),{},{timeout:30000});
  assert.equal(await page.locator('#resultCount').textContent(),expected[0]+' witnesses');
  assert((await page.locator('#results .result-class').allTextContents()).every(x=>x==='Outside classification'));
  const shareURL=page.url(),saved=await page.evaluate(()=>window.lastSearch);
  const shareParams=new URL(shareURL).searchParams;
  assert.equal(shareParams.get('min'),'8');assert.equal(shareParams.get('max'),'8');
  assert.equal(shareParams.get('occupancy'),'0');assert.equal(shareParams.get('classes'),'other');
  assert.equal(shareParams.get('connected'),'1');assert.equal(shareParams.get('coconnected'),'1');
  await page.fill('#ratio','1/3');assert.equal(page.url(),shareURL);
  await page.goto(shareURL);
  await page.waitForFunction(()=>document.querySelector('#searchProgressBox').dataset.phase==='complete',{},{timeout:30000});
  assert.deepEqual(await page.evaluate(()=>window.lastSearch),saved);
  assert.equal(await page.locator('#resultCount').textContent(),expected[0]+' witnesses');
  assert.equal(await page.inputValue('#ratio'),'0');
  assert(await page.locator('#limitOccupancy').isChecked());assert(await page.locator('#limitOrder').isChecked());
  await page.locator('#advancedFilters').evaluate(e=>e.open=true);
  await page.click('#classAll');
  for(const k of ['1','2','3a','3b','3c','4','other','unknown'])assert(await page.locator('#class-'+k).isChecked());
  await clickExample('#examplePentagon');
  await page.waitForFunction(()=>document.querySelector('#hostCode').textContent==='DUW',{},{timeout:30000});
  assert((await page.locator('#results .result-class').first().textContent()).includes('Case 1'));
  const registry=await page.evaluate(async()=>{
    const {loadStorage,readDataJSON}=await import(new URL('catalogue-io.mjs',location.href).href);
    return readDataJSON('named-graphs.json',await loadStorage(new URL('catalogue',location.href).href));
  });
  const namedHost=Object.entries(registry.hosts).find(([code,r])=>registry.models[r.model].name==='Petersen graph');
  assert(namedHost);
  await page.selectOption('#mode','host');await page.fill('#query',namedHost[0]);await page.click('button[type=submit]');
  await page.waitForFunction(code=>document.querySelector('#hostCode').textContent===code,namedHost[0],{timeout:30000});
  assert.equal(await page.locator('#hostTitle').textContent(),'Petersen graph');
  assert.equal(await page.locator('#hostHog').getAttribute('href'),'https://houseofgraphs.org/graphs/660');
  assert((await page.locator('#results .result strong').first().textContent()).includes('Petersen graph'));
  await page.selectOption('#layout','auto');
  assert.equal(await page.locator('#layoutNote').textContent(),'Manuscript layout');
  assert.equal(await page.locator('#drawing circle[data-v]').count(),10);
  assert(await page.locator('#subHog').isVisible());
  // A highlighted selection must be above all pale edges and vertices.
  await clickExample('#exampleNoncoherent');
  await page.waitForFunction(()=>document.querySelector('#coherence').textContent==='No');
  const layers=await page.evaluate(()=>{
    const svg=document.querySelector('#drawing'),read=tag=>[...svg.querySelectorAll(tag+'[data-highlighted]')].map(e=>e.dataset.highlighted==='true'?1:0);
    return {edges:read('[data-graph-edge]'),vertices:read('circle')};
  });
  for(const seq of [layers.edges,layers.vertices]){
    assert(seq.includes(0)&&seq.includes(1));assert.deepEqual(seq,seq.slice().sort());
  }
  // Full filter restoration and navigation, limited to small orders.
  await page.selectOption('#mode','extension');await page.fill('#query','A_');
  await page.check('#limitOrder');await page.fill('#min','2');await page.fill('#max','6');
  await page.check('#limitOccupancy');await page.fill('#ratio','1/3');
  await page.locator('#advancedFilters').evaluate(e=>e.open=true);
  await page.check('#connected');await page.check('#coconnected');await page.uncheck('#primitive');
  await page.check('#nonhomogeneous');await page.check('#noncoherentOnly');await page.click('#classOtherOnly');
  await page.click('button[type=submit]');
  await page.waitForFunction(()=>document.querySelector('#searchProgressBox').dataset.phase==='complete',{},{timeout:30000});
  const complexURL=page.url(),complex=await page.evaluate(()=>window.lastSearch);
  const complexParams=new URL(complexURL).searchParams;
  assert.equal(complexParams.get('query'),'A_');assert.equal(complexParams.get('group'),'imprimitive');
  assert.equal(complexParams.get('nonhomogeneous'),'1');assert.equal(complexParams.get('coherence'),'no');
  await page.reload();
  await page.waitForFunction(()=>document.querySelector('#searchProgressBox').dataset.phase==='complete',{},{timeout:30000});
  assert.deepEqual(await page.evaluate(()=>window.lastSearch),complex);
  assert(await page.locator('#noncoherentOnly').isChecked());assert.equal(await page.inputValue('#query'),'A_');
  await clickExample('#examplePentagon');
  const hostURL=page.url();assert.equal(new URL(hostURL).searchParams.get('host'),'DUW');
  await page.waitForFunction(()=>document.querySelector('#searchProgressBox').dataset.phase==='complete',{},{timeout:30000});
  await page.goBack();await page.waitForFunction(()=>document.querySelector('#searchProgressBox').dataset.phase==='complete'&&window.lastSearch?.mode==='extension',{},{timeout:30000});
  assert.equal(page.url(),complexURL);assert.deepEqual(await page.evaluate(()=>window.lastSearch),complex);
  await page.goForward();await page.waitForFunction(()=>document.querySelector('#searchProgressBox').dataset.phase==='complete'&&window.lastSearch?.mode==='host',{},{timeout:30000});
  assert.equal(page.url(),hostURL);assert.equal(await page.locator('#hostCode').textContent(),'DUW');
  await clickExample('#exampleNoncoherent');
  const selection=new URL(page.url()).searchParams;
  assert.equal(selection.get('host'),'Ms_??@eTPeHWJOF_?');assert.equal(selection.get('vertices'),'0,1,2,8');
  await page.goto('http://127.0.0.1:8765/?occupancy=2');
  await page.waitForFunction(()=>document.querySelector('#progress').textContent.includes('Invalid search link'),{},{timeout:30000});
  assert(await page.locator('#copySearchLink').isDisabled());
  assert.equal(await page.evaluate(()=>window.lastSearch),undefined);
  assert.equal(errors.length,0,errors.join('\n'));
  console.log('Browser smoke test passed: lookup, classification, coherence, dragging, custom selection, induced extension search.');
}finally{await browser.close();}
