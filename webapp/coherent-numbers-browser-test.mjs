import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {chromium} from 'playwright';
import {reportFor,groupedReport,canonicalGraph6,classTable} from './eppa-numbers-model.mjs';
import {coherentReport,validateCoherentData} from './coherent-numbers-model.mjs';
import {decode} from './core.mjs';
const ordinary=JSON.parse(await readFile('site/eppa-numbers-data.json')),data=JSON.parse(await readFile('site/coherent-eppa-numbers-data.json'));
const ts=new Map(),canon=A=>{if(!ts.has(A.length))ts.set(A.length,classTable(A.length));return canonicalGraph6(A,ts.get(A.length));};
const map=validateCoherentData(data,ordinary,decode,canon),limit=Math.max(...ordinary.publishedOrders),b=await chromium.launch({headless:true});
try{
  const p=await b.newPage();const errors=[];p.on('pageerror',e=>errors.push(e.message));
  await p.goto('http://127.0.0.1:8765/eppa-numbers.html?n=1&max='+limit);
  await p.locator('#coherentExtremalSection').waitFor({state:'visible'});
  assert.equal(await p.locator('#coherentWorst').innerText(),'1');
  assert.equal(await p.locator('#coherentSeparations').innerText(),'0');
  assert.equal(await p.locator('#numberRows tr').count(),1);
  for(let n=1;n<=6;n++){
    await p.locator('#graphOrder').selectOption(String(n));
    const o=groupedReport(reportFor(ordinary,n,limit),n,true),c=coherentReport(o,map,limit);
    assert.equal(await p.locator('#numberRows tr').count(),o.total);
    const strict=c.rows.filter(r=>r.strict);
    assert.equal(await p.locator('#strictSeparationCards article').count(),strict.length);
    await p.locator('#numberFilter').selectOption('strict');
    assert.equal(await p.locator('#numberRows tr').count(),strict.length);
    for(const r of strict.filter(x=>x.witness)){
      const i=strict.indexOf(r),href=await p.locator('#strictSeparationCards article').nth(i).getByRole('link',{name:r.exact?'Open minimum coherent witness':'Open coherent witness (upper bound)',exact:true}).getAttribute('href');
      const u=new URL(href);assert.equal(u.searchParams.get('host'),r.witness.host);assert.equal(u.searchParams.get('vertices'),r.witness.vertices.join(','));
    }
    await p.locator('#numberFilter').selectOption('all');
  }
  assert.deepEqual(errors,[]);
  console.log('COHERENT_NUMBERS_BROWSER_OK');
}finally{await b.close();}
