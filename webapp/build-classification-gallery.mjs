// Generate static, mathematically exact diagrams from the checked snapshot.
// No EPPA recomputation, no image-generation approximation, no external API.
import assert from 'node:assert/strict';
import {readFileSync,writeFileSync,existsSync} from 'node:fs';
import {join,dirname} from 'node:path';
import {fileURLToPath} from 'node:url';
import {gunzipSync} from 'node:zlib';
import {decode,encode,edgeList,induced,vertices,budget,findInduced} from './core.mjs';
import {graphLayout,NamedGraphs,PaperLayouts,components} from './layouts.mjs';
import {bucketFor} from './catalogue-io.mjs';

const here=dirname(fileURLToPath(import.meta.url)),site=process.argv[2];
assert(site,'Usage: node webapp/build-classification-gallery.mjs SITE');
const examples=JSON.parse(readFileSync(join(here,'classification-gallery-examples.json'),'utf8'));
assert.equal(examples.length,19);
function read(path){
  const p=join(site,path);
  return existsSync(p)?readFileSync(p,'utf8'):gunzipSync(readFileSync(p+'.gz')).toString('utf8');
}
const json=p=>JSON.parse(read(p));
const pad=n=>String(n).padStart(2,'0');
const manifest=json('catalogue/index.json'),shards=existsSync(join(site,'browser-catalogue/index.json'))?json('browser-catalogue/index.json').orders:{};
const named=existsSync(join(site,'named-graphs.json'))||existsSync(join(site,'named-graphs.json.gz'))?new NamedGraphs(json('named-graphs.json')):new NamedGraphs();
const paper=new PaperLayouts(json('paper-layouts.json'));
const files=new Map(),caseFiles=new Map();
function exactRow(code,n){
  const order=manifest.orders.find(r=>r.order===n);
  assert(order,'Missing published example order '+n);
  let path='catalogue/'+order.file;
  if(!existsSync(join(site,path))&&!existsSync(join(site,path+'.gz'))){
    const s=shards[n];
    assert(s,'Missing exact catalogue records');
    path='browser-catalogue/'+pad(n)+'/'+String(bucketFor(code,s.buckets)).padStart(3,'0')+'.jsonl';
  }
  if(!files.has(path))files.set(path,new Map(read(path).split('\n').filter(Boolean).map(line=>{const r=JSON.parse(line);return [r.host_graph6,r]})));
  const r=files.get(path).get(code);
  assert(r&&r.status==='complete'&&r.minimum_vertices===1,'Incomplete example '+code);
  return r;
}
function labelFor(k){return k.length===1?'Case '+k+':':'Case '+k[0]+'('+k[1]+'):';}
function checkedExample(e){
  const B=decode(e.code),S=e.selection,n=B.length;
  assert(S.length&&S.length*2>=n&&S.every((v,i)=>Number.isInteger(v)&&v>=0&&v<n&&(!i||v>S[i-1])),e.id);
  const row=exactRow(e.code,n);
  assert.equal(row.order,n);
  const W=row.witnesses.find(w=>w.selected_vertices.join(',')===S.join(','));
  assert(W,'Missing exact stored selection '+e.id);
  const A=induced(B,S);
  assert.equal(encode(A),W.subgraph_graph6,'Induced graph6 disagreement '+e.id);
  if(!caseFiles.has(n))caseFiles.set(n,json('cases/cases'+pad(n)+'.json'));
  const ann=caseFiles.get(n)[e.code];
  assert(ann&&ann.status==='complete','Missing classification annotation '+e.id);
  const label=labelFor(e.case);
  assert(ann.pairs?.[S.join(',')]?.cases.some(c=>c.startsWith(label)),'Wrong pair annotation '+e.id);
  if(e.case.startsWith('4'))assert(ann.outer_cases.some(c=>c.startsWith(label)),'Wrong sporadic orientation');
  return {B,A,S,row};
}
const esc=s=>String(s).replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;').replace(/"/g,'&quot;');
const num=x=>{assert(Number.isFinite(x));return Number(x.toFixed(2))};
function fit(P,x,y,w,h,pad=13){
  const X=P.map(q=>q.x),Y=P.map(q=>q.y),x0=Math.min(...X),x1=Math.max(...X),y0=Math.min(...Y),y1=Math.max(...Y);
  const k=Math.min((w-2*pad)/Math.max(x1-x0,.001),(h-2*pad)/Math.max(y1-y0,.001));
  const R=P.map(q=>({x:num(x+w/2+k*(q.x-(x0+x1)/2)),y:num(y+h/2+k*(q.y-(y0+y1)/2))}));
  assert.equal(new Set(R.map(q=>q.x+','+q.y)).size,P.length,'Coincident vertex coordinates');
  return R;
}
function ring(n,r=1){
  return Array.from({length:n},(_,i)=>({x:r*Math.cos(-Math.PI/2+2*Math.PI*i/n),y:r*Math.sin(-Math.PI/2+2*Math.PI*i/n)}));
}
function explicitPetersen(A){
  const Q=Array.from({length:10},()=>Array(10).fill(false));
  const add=(i,j)=>Q[i][j]=Q[j][i]=true;
  for(let i=0;i<5;i++){add(i,(i+1)%5);add(i,i+5);add(i+5,5+(i+2)%5);}
  const P=findInduced(Q,A,budget(1000,1000000));
  assert(P&&A.length===10,'The illustrated selection must be the Petersen graph');
  const coords=[],template=[...ring(5),...ring(5,.48)];
  P.forEach((v,i)=>coords[v]=template[i]);
  return coords;
}
function layoutA(e,A){
  if(e.id==='4j')return explicitPetersen(A);
  if(e.id==='4g'){
    const v=A.findIndex(r=>!r.some(Boolean)),C=vertices(A).filter(u=>u!==v);
    assert(v>=0&&C.length===5&&C.every(u=>A[u].filter(Boolean).length===2));
    const cycle=[C[0]],seen=new Set(cycle);
    while(cycle.length<5){const u=C.find(x=>!seen.has(x)&&A[cycle.at(-1)][x]);assert(u!==undefined);cycle.push(u);seen.add(u);}
    assert(A[cycle[0]][cycle.at(-1)]);
    const P=[];ring(5).forEach((p,i)=>P[cycle[i]]=p);P[v]={x:0,y:1.65};return P;
  }
  const info=paper.lookup(encode(A),A,null,true)||named.recognize(A);
  return graphLayout(A,'auto',{template:info?.coords}).points;
}
function layoutB(e,B,S,Apoints){
  const original=paper.lookup(e.code,B,S);
  if(original)return original.coords;
  const info=named.host(e.code,B);
  // For constructions with a distinguished half, lay out the two copies
  // separately. For dense/primitive examples prefer the standard model.
  const layered=['3a-double','3a-taylor','3b-cover','3c-matching','4b','4c','4d','4e','4f'].includes(e.id);
  if(layered){
    const outside=vertices(B).filter(v=>!S.includes(v)),Q=induced(B,outside),P=[];
    const insidePoints=fit(Apoints,0,0,145,188,9);
    const outsideInfo=named.recognize(Q);
    const outsidePoints=fit(graphLayout(Q,'auto',{template:outsideInfo?.coords}).points,165,0,145,188,9);
    S.forEach((v,i)=>P[v]=insidePoints[i]);outside.forEach((v,i)=>P[v]=outsidePoints[i]);return P;
  }
  return graphLayout(B,'auto',{template:info?.coords}).points;
}
// Original graph6 vertex labels are retained in both panels. In the A
// panel data-v also names the original vertex of B, not a new index.
function graphSVG(matrix,labels,P,selected,kind,bounds){
  const isSelected=v=>selected.has(v);
  const E=edgeList(matrix),dense=E.length>matrix.length*2.8;
  let parts=['<g data-graph="'+kind+'" data-drag-region="'+bounds.join(' ')+'">'];
  for(const hi of [false,true]){
    for(const [i,j] of E){
      const u=labels[i],v=labels[j],bold=isSelected(u)&&isSelected(v);
      if(bold!==hi)continue;
      const a=P[i],b=P[j];
      parts.push('<line data-u="'+u+'" data-v="'+v+'" data-highlighted="'+hi+'" x1="'+a.x+'" y1="'+a.y+'" x2="'+b.x+'" y2="'+b.y+'" stroke="'+(hi?'#176b61':'#aebfba')+'" stroke-width="'+(hi?(dense?'1.8':'2.5'):(dense?'.8':'1.25'))+'" stroke-opacity="'+(hi?'1':dense?'.65':'.9')+'" stroke-linecap="round"/>');
    }
  }
  for(const hi of [false,true]){
    P.forEach((p,i)=>{
      const v=labels[i];if(isSelected(v)!==hi)return;
      parts.push('<circle data-v="'+v+'" data-highlighted="'+hi+'" cx="'+p.x+'" cy="'+p.y+'" r="'+(hi?(matrix.length>20?'4.15':'4.9'):(matrix.length>20?'3.5':'4.2'))+'" fill="'+(hi?'#176b61':'#c1cfcb')+'" stroke="'+(hi?'#fff':'#839990')+'" stroke-width="'+(hi?'1.05':'.65')+'"/>');
    });
  }
  parts.push('</g>');return parts.join('');
}
function drawing(e,data){
  const {B,A,S}=data,full=B.length===A.length,sel=new Set(S);
  const Apoints=layoutA(e,A),Bp=layoutB(e,B,S,Apoints);
  let svg='<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 500 260" role="img" aria-label="'+esc(e.title+'; '+A.length+' selected vertices in a graph of '+B.length+' vertices')+'">';
  svg+='<rect x="1" y="1" width="498" height="258" rx="9" fill="#f4f9f6" stroke="#e0ebe5"/>';
  svg+='<text x="16" y="24" font-family="system-ui,sans-serif" font-size="13" font-weight="650" fill="#365c53">'+(full?'H = G · EPPA witness':'H · EPPA witness')+'</text>';
  if(full){
    svg+=graphSVG(B,vertices(B),fit(Bp,12,33,476,215,12),sel,'B',[24,45,476,236]);
  }else{
    svg+='<rect x="317" y="34" width="172" height="215" rx="8" fill="#ffffff" stroke="#dce7e1"/>';
    svg+='<text x="326" y="24" font-family="system-ui,sans-serif" font-size="13" font-weight="650" fill="#365c53">G · induced subgraph</text>';
    svg+=graphSVG(B,vertices(B),fit(Bp,7,34,306,214,9),sel,'B',[16,43,304,239]);
    svg+=graphSVG(A,S,fit(Apoints,322,39,162,205,9),sel,'A',[331,48,475,235]);
  }
  return svg+'</svg>';
}
function figure(e){
  const d=checkedExample(e),svg=drawing(e,d),S=d.S;
  const original=paper.lookup(e.code,d.B,S);
  const href='index.html?host='+encodeURIComponent(e.code)+'&amp;vertices='+encodeURIComponent(S.join(','));
  const ratio=S.length+'/'+d.B.length,percent=(100*S.length/d.B.length).toLocaleString('en-US',{maximumFractionDigits:1});
  return '<figure class="gallery-figure" data-example="'+e.id+'" data-case="'+e.case+'" data-b="'+esc(e.code)+'" data-selection="'+S.join(',')+'">'+
    '<div class="gallery-canvas">'+svg+'</div>'+
    '<figcaption><strong class="gallery-title">'+esc(e.title)+'</strong><span class="gallery-caption">'+esc(e.caption)+'</span>'+
    '<span class="gallery-stats">'+ratio+' vertices selected · '+percent+'% size ratio</span>'+ (original?'<span class="gallery-caption" title="'+esc(original.source)+'">'+esc(original.method+(original.adaptation?' — '+original.adaptation:''))+'</span>':'')+
    '<div class="gallery-controls"><a class="gallery-link" href="'+href+'" aria-label="'+esc('Inspect the illustrated EPPA pair: '+e.title)+'">Inspect this pair →</a><button class="graph-reset" type="button" hidden>Reset layout</button></div></figcaption></figure>';
}
const grouped=new Map();
for(const e of examples){if(!grouped.has(e.case))grouped.set(e.case,[]);grouped.get(e.case).push(figure(e));}
let html=read('classification.html');
for(const [k,figures] of grouped){
  const marker='<!-- gallery:'+k+' -->';
  assert.equal(html.split(marker).length,2,'Missing or duplicate gallery insertion point '+k);
  html=html.replace(marker,'<div class="theorem-gallery gallery-'+['','one','two','three'][figures.length]+'">'+figures.join('\n')+'</div>');
}
assert(!html.includes('<!-- gallery:'));
writeFileSync(join(site,'classification.html'),html,'utf8');
console.log('Rendered '+examples.length+' exact illustrated EPPA pairs in the classification guide.');
