import assert from 'node:assert/strict';
import fs from 'node:fs';
import {gunzipSync} from 'node:zlib';
import {chromium} from 'playwright';
import {decode,encode,induced} from './core.mjs';
const site=process.argv[2]||'site',reference=process.argv[3]||'archive/catalogue';
const n=30;
const source=fs.readFileSync(reference+'/eppa30.jsonl','utf8').trim().split('\n').map(JSON.parse);
const filters=JSON.parse(gunzipSync(fs.readFileSync(site+'/analysis/filters30.json.gz')));
const expected=source.filter(r=>filters[r.host_graph6].connected&&filters[r.host_graph6].coconnected&&r.witnesses.some(w=>w.selected_vertices.length>=15));
assert(expected.length>0&&expected.length<=25);
const browser=await chromium.launch({headless:true});
const page=await browser.newPage({viewport:{width:1280,height:1000}}),errors=[],requests=[];
page.on('pageerror',e=>errors.push(e.message));
page.on('request',r=>requests.push(new URL(r.url()).pathname));
const waitDone=()=>page.waitForFunction(()=>document.querySelector('#progress').textContent.includes('nonmatches')&&document.querySelector('#searchProgressBox').dataset.phase==='complete',{},{timeout:90000});
const url=new URL('http://127.0.0.1:8765/');
url.searchParams.set('min','30');url.searchParams.set('max','30');url.searchParams.set('occupancy','1/2');url.searchParams.set('connected','1');url.searchParams.set('coconnected','1');
try{
  let t=Date.now();await page.goto(url.href);await waitDone();
  await page.waitForFunction(()=>document.querySelector('#hostFacts').textContent.includes('Connected'),{},{timeout:30000});
  const firstMs=Date.now()-t;
  assert((await page.locator('#progress').textContent()).includes('indexed search'));
  assert.equal(await page.locator('#resultCount').textContent(),expected.length.toLocaleString('en-US')+' witnesses');
  assert.equal(await page.locator('#searchProgress').evaluate(el=>el.value),source.length);
  const visible=await page.locator('#results .result').evaluateAll(es=>es.map(e=>e.dataset.host));
  assert.deepEqual(visible.sort(),expected.map(r=>r.host_graph6).sort());
  const firstReq=requests.slice();
  assert(firstReq.some(s=>s.endsWith('/compact-catalogue/order30/search.bin.gz')));
  assert(firstReq.some(s=>s.includes('/compact-catalogue/order30/details/')));
  assert(firstReq.some(s=>s.includes('/compact-catalogue/order30/facts/')));
  assert(!firstReq.some(s=>/\/(?:browser-catalogue\/30\/|analysis\/filters30\.json|cases\/cases30\.json|catalogue\/eppa30\.jsonl)/.test(s)));
  // Unrestricted order browsing uses pagination; next/previous load bounded pages.
  requests.length=0;url.searchParams.delete('occupancy');url.searchParams.delete('connected');url.searchParams.delete('coconnected');
  await page.goto(url.href);await waitDone();
  assert.equal(await page.locator('#resultCount').textContent(),source.length.toLocaleString('en-US')+' witnesses');
  const first=await page.locator('#results .result').evaluateAll(es=>es.map(e=>e.dataset.host));
  assert.equal(first.length,25);
  await page.click('#nextPage');
  await page.waitForFunction(old=>document.querySelectorAll('#results .result').length===25&&document.querySelector('#results .result').dataset.host!==old,first[0]);
  const second=await page.locator('#results .result').evaluateAll(es=>es.map(e=>e.dataset.host));
  assert.equal(second.length,25);assert(second.every(x=>!first.includes(x)));
  await page.click('#prevPage');await page.waitForFunction(old=>document.querySelector('#results .result')?.dataset.host===old,first[0]);
  assert(!requests.some(s=>s.includes('/browser-catalogue/30/')));
  // Indexed exact lookup loads only its hash bucket, record and facts.
  requests.length=0;
  const host=new URL('http://127.0.0.1:8765/');host.searchParams.set('host',expected[0].host_graph6);
  await page.goto(host.href);await waitDone();
  assert.equal(await page.locator('#hostCode').textContent(),expected[0].host_graph6);
  assert.equal(await page.locator('#resultCount').textContent(),'1 witnesses');
  assert((await page.locator('#searchProgressText').textContent()).includes('Exact labelled lookup complete'));
  assert(requests.some(s=>s.includes('/compact-catalogue/order30/lookup/')));
  assert(!requests.some(s=>/\/(?:browser-catalogue\/30\/|analysis\/filters30\.json|cases\/cases30\.json|catalogue\/eppa30\.jsonl)/.test(s)));
  // Compare real worker output, both indexed and old code paths, on identical queries.
  const rows18=fs.readFileSync(reference+'/eppa18.jsonl','utf8').trim().split('\n').map(JSON.parse);
  const codes=new Set(rows18.map(r=>r.host_graph6));
  let relabel=null;
  for(const r of rows18){
    const A=decode(r.host_graph6);
    for(let j=1;j<A.length;j++){
      const p=A.map((_,i)=>i);[p[0],p[j]]=[p[j],p[0]];
      const code=encode(induced(A,p));
      if(!codes.has(code)){relabel=code;break;}
    }
    if(relabel)break;
  }
  assert(relabel,'Need differently labelled isomorphic graph');
  const r18=rows18.find(r=>r.connected&&r.witnesses.some(w=>w.selected_vertices.length>=9));
  const w18=r18.witnesses.find(w=>w.selected_vertices.length>=9);
  const query=encode(induced(decode(w18.subgraph_graph6),Array.from({length:9},(_,i)=>i)));
  const rows6=fs.readFileSync(reference+'/eppa06.jsonl','utf8').trim().split('\n').map(JSON.parse);
  const q6=rows6.find(r=>r.witnesses.length).witnesses[0].subgraph_graph6;
  const comparisons=[
    {mode:'host',min:18,max:18,query:relabel,ratio:'0'},
    {mode:'extension',min:18,max:18,query,ratio:'1/2',connected:true,coconnected:true},
    {mode:'extension',min:6,max:6,query:q6,ratio:'0',coherence:'yes'},
    {mode:'occupancy',min:6,max:6,query:'',ratio:'1/3',coherence:'no'}
  ];
  const equivalence=await page.evaluate(async queries=>{
    const root=new URL('.',location.href).href,reg=await (await fetch(root+'compact-catalogue/index.json')).json(),shards=(await (await fetch(root+'browser-catalogue/index.json')).json()).orders;
    const common={type:'search',base:root+'catalogue',analysisBase:root+'analysis',caseBase:root+'cases',availableOrders:Object.keys(reg.orders).map(Number),shards,packed:true,classification:['1','2','3a','3b','3c','4','other','unknown'],connected:false,coconnected:false,primitive:true,imprimitive:true,nonhomogeneous:false,coherence:'all'};
    function run(q,indexed){
      return new Promise((resolve,reject)=>{
        const w=new Worker(root+'worker.mjs',{type:'module'}),rows=[];
        const timeout=setTimeout(()=>{w.terminate();reject(Error('Worker equivalence timeout'));},60000);
        const finish=(error,value)=>{clearTimeout(timeout);w.terminate();if(error)reject(error);else resolve(value);};
        w.onerror=e=>finish(Error(e.message));
        w.onmessage=({data:d})=>{
          if(d.type==='error')finish(Error(d.message));
          else if(d.type==='batch')for(const r of d.rows)rows.push({code:r.record.host_graph6,matches:r.matches,classification:r.classification,partial:r.partial,hostLookup:!!r.hostLookup});
          else if(d.type==='done')finish(null,{done:d,rows:rows.sort((a,b)=>a.code<b.code?-1:a.code>b.code?1:0)});
        };
        w.postMessage({...common,...q,compactRegistry:indexed?{url:root+'compact-catalogue/index.json',orders:reg.orders}:null});
      });
    }
    const out=[];
    for(const q of queries)out.push([await run(q,false),await run(q,true)]);
    return out;
  },comparisons);
  for(let i=0;i<equivalence.length;i++)assert.deepEqual(equivalence[i][1],equivalence[i][0],'Query path '+i+' disagrees');
  assert.deepEqual(errors,[]);
  console.log(JSON.stringify({browser:'Chromium',order:n,firstPageMs:firstMs,halfMatches:expected.length,halfRequests:firstReq.length,pagination:'passed',indexedHost:'passed',workerEquivalence:comparisons.length}));
}finally{await browser.close();}
