import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {chromium} from 'playwright';
const assets=[
  {
    "name": "rehorek-extension-workshop.webp",
    "digest": "fd0736d5072b63f40a6e726bd2bfe3574d802f5a7555d9428e526df68815aa36",
    "w": 1200,
    "h": 675,
    "page": "eppa.html"
  },
  {
    "name": "rehorek-classification-wide.webp",
    "digest": "b2aae0e75565fd7b014f059250c6cb7107473eece0fe732f94e4078461431806",
    "w": 1200,
    "h": 675,
    "page": "classification.html"
  },
  {
    "name": "rehorek-eppa-lesson.webp",
    "digest": "974a0c3b00b08b084e09f8546ba5398c93625403092670f66365c94188aa72b4",
    "w": 1200,
    "h": 675,
    "page": "eppa.html"
  },
  {
    "name": "rehorek-pigeonholes.webp",
    "digest": "635a0247b7eeea7c4c59c3d42a61b925acc0c7d3009901b2dbe2c9dd3ff050ce",
    "w": 1200,
    "h": 676,
    "page": "half-size.html"
  },
  {
    "name": "rehorek-obstacles.webp",
    "digest": "6d72212f7f50db15171e396fe5535258203573657b92e5c297ce12cf7fd486b1",
    "w": 1200,
    "h": 675,
    "page": "obstacles.html"
  },
  {
    "name": "rehorek-coherence.webp",
    "digest": "c0addec37db5e3e1a6e42932da60371715a3c3a9f9fc31abe0c21b640b160f9b",
    "w": 761,
    "h": 488,
    "page": "obstacles.html"
  },
  {
    "name": "rehorek-tours.webp",
    "digest": "ce978d875eeb742b9de88bebb0cd6876f38a7378d5de6454f2c0a5c24a3aba10",
    "w": 841,
    "h": 485,
    "page": "tours.html"
  },
  {
    "name": "rehorek-census.webp",
    "digest": "44239488c36bf24f64331d59687f6218a29f790e44303bbb0caeaf5d728219b6",
    "w": 1200,
    "h": 675,
    "page": "coverage.html"
  }
];
const browser=await chromium.launch({headless:true});
const root='http://127.0.0.1:8765/';
const page=await browser.newPage({viewport:{width:1280,height:900}}),errors=[];
page.on('pageerror',e=>errors.push(e.message));
try{
  for(const a of assets){
    await page.goto(root+a.page);
    const img=page.locator('img[src="'+a.name+'"]');
    assert.equal(await img.count(),1,a.name);
    if(a.name==='rehorek-classification-wide.webp')assert.equal(await page.locator('img[src="rehorek-classification.webp"]').count(),0,'The previous portrait-format artwork must not be shown.');
    if(a.name==='rehorek-eppa-lesson.webp')await page.locator('.lesson-art-detail summary').click();
    await img.scrollIntoViewIfNeeded();
    await img.evaluate(i=>i.decode());
    assert.deepEqual(await img.evaluate(i=>[i.naturalWidth,i.naturalHeight]),[a.w,a.h],a.name);
    assert.equal(await img.locator('..').getAttribute('href'),a.name);
    if(a.name==='rehorek-coherence.webp'){
      assert.equal(await img.locator('xpath=ancestor::section').getAttribute('id'),'coherent-eppa');
      assert.match(await page.locator('#coherent-eppa .lesson-equation').innerText(),/r̂ = q̂ ∘ p̂/);
    }
    assert(await img.isVisible(),a.name);
    const response=await page.request.get(root+a.name);
    assert(response.ok(),a.name);
    assert.equal(createHash('sha256').update(await response.body()).digest('hex'),a.digest,a.name);
    for(const width of [390,320]){
      await page.setViewportSize({width,height:844});
      assert(await page.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth),a.page+' overflows at '+width);
      const b=await img.boundingBox();assert(b&&b.x>=0&&b.x+b.width<=width+1,a.name+' exceeds viewport');
    }
    await page.setViewportSize({width:1280,height:900});
  }
  assert.equal(errors.length,0,errors.join('\n'));
  console.log('Lesson artwork: exact asset hashes, responsive dimensions and full-size links verified.');
}finally{await browser.close();}
