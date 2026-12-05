import assert from 'node:assert/strict';
import fs from 'node:fs';
import {gunzipSync} from 'node:zlib';
import {chromium} from 'playwright';
const [site,source,order='34']=process.argv.slice(2),n=Number(order);
const expected=new Set();let total=0,both=0;
const meta=JSON.parse(fs.readFileSync(source+'/summary.json','utf8'));
const directories=meta.schema==='eppa-odd-sharded-v1'?['']:fs.readdirSync(source).filter(x=>/^degree\d\d$/.test(x));
for(const d of directories)for(const p of fs.readdirSync(source+'/'+d).filter(x=>x.endsWith('.jsonl.gz'))){
  const rows=gunzipSync(fs.readFileSync(source+'/'+d+'/'+p)).toString('utf8').trim().split('\n').map(JSON.parse);
  total+=rows.length;
  for(let i=0;i<rows.length;){
    const a=rows[i],singleton=a.complement_graph6===a.host_graph6,b=singleton?a:rows[i+1],group=singleton?[a]:[a,b];
    assert.equal(a.complement_graph6,b.host_graph6);assert.equal(b.complement_graph6,a.host_graph6);
    if(a.connected&&b.connected){both+=group.length;for(const r of group)if(r.witnesses.some(w=>w.selected_vertices.length>=n/2))expected.add(r.host_graph6);}
    i+=group.length;
  }
}
assert.equal(total,meta.source_graphs);
const browser=await chromium.launch({headless:true}),page=await browser.newPage({viewport:{width:1280,height:900}});
const errors=[],requests=[];
page.on('pageerror',e=>errors.push(e.message));page.on('request',r=>requests.push(new URL(r.url()).pathname));
const root='http://127.0.0.1:8765/',url=new URL(root);
url.searchParams.set('min',String(n));url.searchParams.set('max',String(n));url.searchParams.set('occupancy','1/2');url.searchParams.set('connected','1');url.searchParams.set('coconnected','1');
const done=async()=>{
  try{
    await page.waitForFunction(()=>document.querySelector('#searchProgressBox').dataset.phase==='error'||(document.querySelector('#searchProgressBox').dataset.phase==='complete'&&document.querySelector('#progress').textContent.includes('nonmatches')),{},{timeout:90000});
    assert.equal(await page.locator('#searchProgressBox').getAttribute('data-phase'),'complete');
  }catch(e){
    console.error('PAIR_BROWSER_FAILURE',JSON.stringify({url:page.url(),coverage:await page.locator('#coverage').textContent(),progress:await page.locator('#progress').textContent(),phase:await page.locator('#searchProgressBox').getAttribute('data-phase'),errors,requests:requests.slice(-12)}));
    throw e;
  }
};
try{
  let t=Date.now();await page.goto(url.href);await done();
  assert.equal(await page.locator('#resultCount').textContent(),expected.size.toLocaleString('en-US')+' witnesses');
  assert.equal(await page.locator('#searchProgress').evaluate(e=>e.value),total);
  const first=await page.locator('#results .result').evaluateAll(es=>es.map(e=>e.dataset.host));
  assert(first.length===Math.min(25,expected.size)&&first.every(x=>expected.has(x)));
  assert((await page.locator('#coverage').textContent()).includes('classification and obstacles not published for'));
  assert(requests.some(x=>x.endsWith('/order'+n+'/search.bin.gz')));
  assert(!requests.some(x=>['/analysis/filters'+n,'/cases/cases'+n,'/catalogue/eppa'+n].some(p=>x.includes(p))));
  const searchMs=Date.now()-t;
  const initialRequests=requests.filter(x=>x.includes('/compact-catalogue/order'+n+'/'));
  const initialBytes=[...new Set(initialRequests)].reduce((sum,p)=>sum+fs.statSync(site+p).size,0);
  if(n===36){
    assert(initialRequests.some(p=>p.endsWith('/manifest.json.gz')));
    assert(!initialRequests.some(p=>p.endsWith('/manifest.json')));
    assert(initialRequests.some(p=>/\/details\/\d{3}\//.test(p))||expected.size===0);
    assert(initialBytes<2_000_000,'Unexpected initial order-36 download');
  }
  // Classification-only filters cannot silently classify an unchecked graph as other.
  url.searchParams.set('classes','other');await page.goto(url.href);await done();
  assert.equal(await page.locator('#resultCount').textContent(),'0 witnesses');
  assert((await page.locator('#progress').textContent()).includes('unresolved'));
  // Unrestricted browsing remains full and paginated.
  const all=new URL(root);all.searchParams.set('min',String(n));all.searchParams.set('max',String(n));
  await page.goto(all.href);await done();
  assert.equal(await page.locator('#resultCount').textContent(),total.toLocaleString('en-US')+' witnesses');
  const a=await page.locator('#results .result').evaluateAll(es=>es.map(e=>e.dataset.host));
  assert.equal(a.length,25);await page.click('#nextPage');
  await page.waitForFunction(old=>document.querySelectorAll('#results .result').length===25&&document.querySelector('#results .result').dataset.host!==old,a[0]);
  const b=await page.locator('#results .result').evaluateAll(es=>es.map(e=>e.dataset.host));
  assert(b.every(x=>!a.includes(x)));
  const host=new URL(root);host.searchParams.set('host',a[0]);
  await page.goto(host.href);await done();
  assert.equal(await page.locator('#hostCode').textContent(),a[0]);
  await page.waitForFunction(()=>document.querySelector('#obstacleCount').textContent.includes('Not published'));
  await page.waitForFunction(()=>document.querySelector('#hostCases').textContent.includes('not yet published'));
  assert.equal(await page.locator('#resultCount').textContent(),'1 witnesses');
  await page.click('#complement');await page.waitForFunction(old=>document.querySelector('#hostCode').textContent!==old,a[0]);
  await page.goto(root+'coverage.html');await page.waitForFunction(()=>!document.querySelector('#ordinaryExtension').hidden);
  assert((await page.locator('#ordinaryOrders').textContent()).includes(total.toLocaleString('en-US')));
  assert.deepEqual(errors,[]);
  console.log('PAIR_BROWSER_STAGE',JSON.stringify({order:n,graphs:total,both,halfConnected:expected.size,firstPageMs:searchMs,initialRequests:initialRequests.length,initialBytes,pagination:'passed',exactLookup:'passed',complement:'passed',unknownClassification:'passed'}));
}finally{await browser.close();}
