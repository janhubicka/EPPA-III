import assert from 'node:assert/strict';
import {parseSearchURL,buildSearchURL,DEFAULT_RENDERING,writeRenderingURL} from './search-url.mjs';
import {CLASSIFICATION_GROUPS,encode,decode} from './core.mjs';
const base='https://example.test/EPPA-III/?old=1#userGuide';
const parse=raw=>parseSearchURL(new URL(raw,base).searchParams);
const defaults=parse('https://example.test/EPPA-III/');
assert.equal(defaults.mode,'occupancy');
assert.equal(defaults.order,null);assert.equal(defaults.occupancy,null);
assert.deepEqual(defaults.rendering,DEFAULT_RENDERING);
assert.deepEqual(defaults.classification,CLASSIFICATION_GROUPS);
assert.equal(buildSearchURL(base,defaults).href,'https://example.test/EPPA-III/#userGuide');
const sporadic=parse('?occupancy=1%2F2&classes=4');
assert.equal(sporadic.occupancy,'1/2');assert.deepEqual(sporadic.classification,['4']);
assert.equal(buildSearchURL(base,sporadic).search,'?occupancy=1%2F2&classes=4');
let comparisons=0;
const special='UsaCCA?_C???^|^zNzb|w^^@z{BnwB^w@^{?N~??';
assert.equal(encode(decode(special)),special);
for(const mode of ['occupancy','extension','host'])
for(const order of [null,[1,37],[38,38],[39,39],[47,47],[8,12]])
for(const occupancy of [null,'0','1/2','1/3','.25'])
for(const group of ['all','primitive','imprimitive'])
for(const coherence of ['all','yes','no'])
for(const classification of [CLASSIFICATION_GROUPS,['4'],['3a','other','unknown']])
for(const flags of [0,1,2,4,7]){
  if(mode==='host'&&(order||occupancy!==null))continue;
  const s={mode,query:mode==='occupancy'?'':special,vertices:mode==='host'?[0,2,21]:null,
    order,occupancy,connected:!!(flags&1),coconnected:!!(flags&2),nonhomogeneous:!!(flags&4),
    primitive:group!=='imprimitive',imprimitive:group!=='primitive',coherence,classification,rendering:{...DEFAULT_RENDERING}};
  const encoded=buildSearchURL(base,s);
  assert.deepEqual(parse(encoded.href),s);
  assert.equal(buildSearchURL(encoded.href,parse(encoded.href)).href,encoded.href);
  comparisons++;
}
assert.deepEqual(parse('?host=DUW&vertices=4,0,2').vertices,[0,2,4]);
assert.equal(parse('?query=A_').mode,'extension');
for(const invalid of [
  '?min=3','?max=3','?min=5&max=2','?min=1&max=48','?min=0&max=5',
  '?occupancy=2','?occupancy=1%2F0','?occupancy=','?classes=','?classes=4,4','?classes=5',
  '?group=none','?coherence=maybe','?connected=true','?connected=1&connected=0',
  '?host=DUW&query=A_','?host=DUW&min=1&max=5','?host=DUW&occupancy=0',
  '?query=invalid','?vertices=0','?host=DUW&vertices=5','?host=DUW&vertices=0,0',
  '?host=DUW&vertices=','?query=A_&query=A_'
])assert.throws(()=>parse(invalid),invalid);
console.log('Search URL roundtrip and invalid-link checks passed:',comparisons,'combinations');

const partition=Array.from({length:11},(_,i)=>[i,i+11].join(',')).join(';');
for(const layout of ['auto','circle','grid','rows','blocks','force'])
for(const blocks of [true,false])for(const highlightQuery of [true,false])
for(const saved of [false,true]){
  const rendering={layout,blocks,highlightQuery,blockHost:saved?special:null,blockSystem:saved?partition:null};
  const s={...sporadic,rendering};
  assert.deepEqual(parse(buildSearchURL(base,s).href),s);
  const previous=new URL('https://example.test/EPPA-III/?occupancy=1%2F2&classes=4');
  assert.deepEqual(parse(writeRenderingURL(previous,rendering).href),s);
}
for(const invalid of ['?layout=weird','?blocks=2','?highlight=false','?blockSystem=0,1;2,3','?blockHost=DUW','?blockHost=DUW&blockSystem=0,1;2,3','?layout=grid&layout=auto'])
  assert.throws(()=>parse(invalid),invalid);
console.log('Rendering preferences roundtrip checks passed');

// Regression: the newly published boundary must be supported by all readers.
import {MAX_CATALOGUE_ORDER,mask,fromMask,imageMask} from './core.mjs';
import {presetGraph,addVertex,MAX_QUERY_VERTICES} from './graph-editor.mjs';
assert.equal(MAX_CATALOGUE_ORDER,47);assert.equal(MAX_QUERY_VERTICES,47);
const C38=presetGraph('cycle',38),g38=encode(C38);
assert.deepEqual(decode(g38),C38);
assert.equal(parse('?host='+encodeURIComponent(g38)).query,g38);
assert.deepEqual(parse('?min=38&max=38').order,[38,38]);
assert.deepEqual(fromMask(imageMask(mask([0,31,32,37]),Array.from({length:38},(_,i)=>(i+1)%38)),38),[0,1,32,33]);
assert.equal(addVertex(presetGraph('empty',37)).length,38);
const C47=presetGraph('cycle',47),g47=encode(C47);
assert.deepEqual(decode(g47),C47);assert.equal(parse('?host='+encodeURIComponent(g47)).query,g47);
assert.deepEqual(parse('?min=47&max=47').order,[47,47]);
assert.deepEqual(fromMask(imageMask(mask([0,31,32,46]),Array.from({length:47},(_,i)=>(i+1)%47)),47),[0,1,32,33]);
assert.throws(()=>addVertex(C47));
