import {chromium} from 'playwright';
import assert from 'node:assert/strict';
const browser=await chromium.launch({headless:true}),page=await browser.newPage({viewport:{width:1280,height:900}}),errors=[];
page.on('pageerror',e=>errors.push(e.message));
try{
 await page.goto('http://127.0.0.1:8765/eppa-numbers.html?n=5&max=39');
 await page.waitForSelector('#extremalSection:not([hidden])');
 assert.equal(await page.locator('#extremalBound').textContent(),'eppa(5) = 27');
 assert.equal(await page.locator('#extremalProven .extremal-card').count(),1);
 await page.locator('#groupComplements').uncheck();
 assert.equal(await page.locator('#extremalProven .extremal-card').count(),2);
 assert(await page.locator('#extremalCandidateGroup').isHidden());
 const pairs=await page.locator('#extremalProven a').all();
 assert.equal(pairs.length,4);
 for(const a of await page.locator('#extremalProven').getByRole('link',{name:'All minimum pairs'}).all()){
  const u=new URL(await a.getAttribute('href'));assert.equal(u.searchParams.get('min'),'27');assert.equal(u.searchParams.get('max'),'27');assert(u.searchParams.get('query'));
 }
 for(const a of await page.locator('#extremalProven').getByRole('link',{name:'Open (G,H)',exact:true}).all()){
  const u=new URL(await a.getAttribute('href'));assert(u.searchParams.get('host'));assert.equal(u.searchParams.get('vertices').split(',').length,5);
 }
 await page.locator('#graphOrder').selectOption('6');
 await page.locator('#hostLimit').selectOption('47');
 assert.equal(await page.locator('#extremalBound').textContent(),'eppa(6) ≥ 40');
 assert(await page.locator('#extremalProvenGroup').isHidden());
 assert.equal(await page.locator('#extremalCandidates .extremal-card').count(),14);
 assert.equal(await page.locator('#extremalCandidates').getByRole('link',{name:'Pairs of order 45',exact:true}).count(),4);
 assert.equal(await page.locator('#extremalCertified .extremal-card').count(),8);
 await page.locator('#groupComplements').check();
 assert.equal(await page.locator('#extremalCandidates .extremal-card').count(),7);
 assert.equal(await page.locator('#extremalCandidates').getByRole('link',{name:'Pairs of order 45',exact:true}).count(),2);
 assert.equal(await page.locator('#extremalCertified .extremal-card').count(),4);
 await page.locator('#groupComplements').uncheck();
 assert.equal(await page.locator('#extremalCertifiedTitle').textContent(),'Largest certified individual EPPA number: 36');
 await page.locator('#graphOrder').selectOption('5');await page.locator('#hostLimit').selectOption('26');
 assert.equal(await page.locator('#extremalCandidates .extremal-card').count(),2);assert(await page.locator('#extremalProvenGroup').isHidden());
 await page.setViewportSize({width:375,height:812});
 assert(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+2),'Mobile overflows');
 assert.deepEqual(errors,[]);
 console.log('EXTREMAL_CASES_AND_PAIR_LINKS_BROWSER_VERIFIED');
}finally{await browser.close()}
