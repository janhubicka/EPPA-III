import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import path from 'node:path';
import {pathToFileURL} from 'node:url';
import {chromium} from 'playwright';
import {spawnSync} from 'node:child_process';
import {matchInduced} from './auxiliary-query.mjs';
import {openOrbital} from './orbital-reader.mjs';
import {decode,encode,findInduced,budget,CLASSIFICATION_GROUPS,induced} from './core.mjs';
const site=process.argv[2],base='http://127.0.0.1:8765/';
assert(site);
const local=async url=>new Response(await fs.readFile(url));
const registry=JSON.parse(await fs.readFile(path.join(site,'compact-catalogue/index.json'),'utf8'));
const manifest=registry.orders[42],r=await openOrbital(pathToFileURL(path.resolve(site,'compact-catalogue',manifest.file)),local);
assert.equal(r.manifest.records,9462226);
const Q=Array.from({length:21},(_,i)=>Array.from({length:21},(_,j)=>i!==j)),query=encode(Q);
let expected=0,half=0,selected;const candidates=[];
for(let id=0;id<r.manifest.records;id++){
  if(r.index[5*id]<21)continue;
  half++;
  const item=await r.detail(id);
  candidates.push(item.witnesses.filter(w=>w.selected_vertices.length>=21).map(w=>w.subgraph_graph6));
  if(!selected&&item.witnesses.some(w=>w.selected_vertices.length===21))selected=item;
}
// Independent exact maximum-clique oracle, not the browser matcher.
// Avoid enumerating all maximal cliques of complete multipartite hosts.
const oracle=spawnSync('python',['-c',`
import json, sys, networkx as nx
rows=json.load(sys.stdin)
cache={}
def clique21(code):
    if code not in cache:
        g=nx.from_graph6_bytes(code.encode('ascii'))
        nx.set_node_attributes(g,1,'unit')
        _, size=nx.algorithms.clique.max_weight_clique(g,weight='unit')
        cache[code]=size>=21
    return cache[code]
print(json.dumps([any(clique21(c) for c in row) for row in rows]))
`],{input:JSON.stringify(candidates),encoding:'utf8',timeout:120000});
assert.equal(oracle.status,0,oracle.stderr||String(oracle.error));
const exact=JSON.parse(oracle.stdout);
expected=exact.filter(Boolean).length;
for(let i=0;i<candidates.length;i++)assert.equal(candidates[i].some(c=>!!matchInduced(Q,decode(c),budget(10000,10000000))),exact[i],'Independent clique oracle mismatch');
assert.equal(half,40);assert(expected>0);assert(selected);
const browser=await chromium.launch({headless:true}),page=await browser.newPage({viewport:{width:1280,height:900}}),errors=[],requests=[];
page.on('pageerror',e=>errors.push(e.message));page.on('request',x=>requests.push(x.url()));
async function done(){await page.waitForFunction(()=>['complete','error'].includes(document.querySelector('#searchProgressBox')?.dataset.phase),{},{timeout:180000});assert.equal(await page.locator('#searchProgressBox').getAttribute('data-phase'),'complete',await page.locator('#progress').textContent());}
async function search(code,n){
  const url=new URL(base);url.searchParams.set('query',code);url.searchParams.set('min',String(n));url.searchParams.set('max',String(n));
  await page.goto(url.href);await done();
  return Number((await page.locator('#resultCount').innerText()).replace(/[^0-9]/g,''));
}
try{
  assert.equal(await search(query,42),expected);
  assert(requests.some(x=>x.includes('/auxiliary/order42/signatures.bin.gz')));
  const blockStart=requests.length;
  assert.equal(await search('@',42),9462226);
  const blockRequests=requests.slice(blockStart).filter(x=>x.includes('/compact-catalogue/order42/blocks/'));
  assert(blockRequests.length<100,'Reverse search fetched too many graph blocks: '+blockRequests.length);
  assert.equal(await search('@',45),399420);
  assert.equal(await search('@',5),3);
  const S=selected.witnesses.find(w=>w.selected_vertices.length===21).selected_vertices;
  const link=new URL(base);link.searchParams.set('host',selected.host_graph6);link.searchParams.set('vertices',S.join(','));
  await page.goto(link.href);await done();
  await page.waitForFunction(()=>document.querySelector('#hostCases')?.textContent.includes('Case '),{},{timeout:30000});
  assert.match(await page.locator('#hostCases').innerText(),/Case /);
  assert.equal(await page.locator('#subCode').innerText(),encode(induced(decode(selected.host_graph6),S)));
  // The exact lookup transports selected-set certificate keys through
  // nontrivial relabellings as well as preserving historical URL labels.
  const A=decode(selected.host_graph6),perm=Array.from({length:42},(_,i)=>(i+5)%42).reverse();
  const inverse=[];perm.forEach((v,i)=>inverse[v]=i);
  const relabelled=encode(perm.map(i=>perm.map(j=>A[i][j]))),T=S.map(v=>inverse[v]).sort((a,b)=>a-b);
  link.searchParams.set('host',relabelled);link.searchParams.set('vertices',T.join(','));
  await page.goto(link.href);await done();
  assert.equal(await page.locator('#hostCode').innerText(),relabelled);
  assert.equal(await page.locator('#subCode').innerText(),encode(induced(decode(relabelled),T)));
  await page.waitForFunction(()=>document.querySelector('#hostCases')?.textContent.includes('Case '),{},{timeout:30000});
  await page.goto(base+'coverage.html');
  await page.locator('#auxiliaryCoverage').waitFor({state:'visible'});
  assert.equal(await page.locator('#auxiliaryCoverage tbody tr').count(),47);
  const row=page.locator('#auxiliaryCoverage tbody tr[data-order="42"]');
  assert.deepEqual(await row.locator('td').allTextContents(),['9,462,226','Complete','Complete','Published','Not published','On demand / certificates']);
  assert.match(await page.locator('#auxiliaryCoverageTotals').innerText(),/14,147,781 hosts/);
  for(const width of [390,320]){
    await page.setViewportSize({width,height:844});
    assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth),'Auxiliary coverage overflow');
  }
  assert.deepEqual(errors,[]);
  console.log('FULL_AUXILIARY_BROWSER_VERIFIED',JSON.stringify({half,clique21Matches:expected,singleton42:9462226,detailRequests:blockRequests.length,coverageOrders:47}));
}finally{await browser.close();}
