import assert from 'node:assert/strict';
import {readFileSync,existsSync} from 'node:fs';
import {join} from 'node:path';
import {gunzipSync} from 'node:zlib';
import {parseSearchURL} from './search-url.mjs';
import {decode,induced,edgeList,checkSelected,budget} from './core.mjs';
const site=process.argv[2];assert(site);
const read=p=>{const f=join(site,p);return existsSync(f)?readFileSync(f,'utf8'):gunzipSync(readFileSync(f+'.gz')).toString('utf8');};
const html=read('tours.html'),base='https://example.test/';
const links=[...html.matchAll(/data-tour-step="([^"]+)" href="([^"]+)"/g)];
const found=Object.fromEntries(links.map(m=>[m[1],m[2].replaceAll('&amp;','&')]));
const expected={
  "first-lesson": "eppa.html",
  "first-pentagon": "index.html?host=DUW&vertices=0%2C2%2C4",
  "first-query": "index.html?query=Bg&min=1&max=9",
  "half-gallery": "classification.html",
  "half-primitive": "index.html?min=1&max=12&occupancy=1%2F2&classes=1%2C2%2C3a%2C3b%2C3c%2C4&group=primitive",
  "half-covers": "index.html?min=1&max=12&occupancy=1%2F2&classes=3b",
  "half-counting": "half-size.html",
  "third-exact": "index.html?host=H%3FbB%40_W&vertices=0%2C3%2C6",
  "third-search": "index.html?min=1&max=12&occupancy=1%2F3&classes=other",
  "quarter-exact": "index.html?host=G%3Fqa%60_&vertices=0%2C3",
  "quarter-search": "index.html?min=1&max=12&occupancy=1%2F4&classes=other",
  "obstacle-lesson": "obstacles.html",
  "obstacle-bad": "index.html?host=FCp%60_&vertices=0%2C2%2C3",
  "obstacle-good": "index.html?host=FCp%60_&vertices=0%2C3%2C5",
  "coherence-negative": "index.html?host=Ms_%3F%3F%40eTPeHWJOF_%3F&vertices=0%2C1%2C2%2C8",
  "coherence-crown": "index.html?host=UsaCCA%3F_C%3F%3F%3F%5E%7C%5EzNzb%7Cw%5E%5E%40z%7BBnwB%5Ew%40%5E%7B%3FN~%3F%3F",
  "full-third": "index.html?occupancy=1%2F3&classes=other",
  "full-quarter": "index.html?occupancy=1%2F4&classes=other"
};
assert.equal(links.length,Object.keys(expected).length);
assert.deepEqual(found,expected);
for(const href of Object.values(found)){
  const url=new URL(href,base);assert(existsSync(join(site,url.pathname.slice(1))),href);
  if(url.search)parseSearchURL(url.searchParams);
}
for(const file of ['index.html','eppa.html','classification.html','half-size.html','obstacles.html'])assert(read(file).includes('href="tours.html"'),file);
const spec=id=>parseSearchURL(new URL(found[id],base).searchParams);
const third=spec('third-search'),quarter=spec('quarter-search');
assert.deepEqual(third,{...quarter,occupancy:'1/3'});
assert.deepEqual(third.order,[1,12]);assert.deepEqual(third.classification,['other']);
assert.deepEqual(spec('full-third'),{...third,order:null});
assert.deepEqual(spec('full-quarter'),{...quarter,order:null});
const query=spec('first-query');assert.equal(query.mode,'extension');
const P=decode(query.query);assert.equal(P.length,3);assert.equal(edgeList(P).length,2);
const cache=new Map();
function catalogue(code){
  const n=decode(code).length;
  if(!cache.has(n))cache.set(n,read('catalogue/eppa'+String(n).padStart(2,'0')+'.jsonl').trim().split('\n').map(JSON.parse));
  const row=cache.get(n).find(r=>r.host_graph6===code);
  assert(row&&row.status==='complete'&&row.minimum_vertices===1,code);return row;
}
for(const [id,status,order,edges] of [
 ['first-pentagon','yes',5,2],['third-exact','yes',9,0],
 ['quarter-exact','yes',8,0],['obstacle-bad','no',7,1],
 ['obstacle-good','yes',7,1],['coherence-negative','yes',14,4]
]){
  const s=spec(id),H=decode(s.query);
  assert.equal(H.length,order,id);
  assert.equal(edgeList(induced(H,s.vertices)).length,edges,id);
  assert.equal(checkSelected(catalogue(s.query),s.vertices,budget(5000,10000000)).status,status,id);
}
assert.equal(spec('obstacle-bad').query,spec('obstacle-good').query);
assert.equal(decode(spec('coherence-crown').query).length,22);
catalogue(spec('coherence-crown').query);
console.log('Guided tours: all links, comparison filters, and exact catalogue selections verified.');
