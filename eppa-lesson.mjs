import {edgeList,vertices} from './core.mjs';
import {checked,coordinates} from './eppa-lesson-model.mjs?v=manuscript-notation-1';
import {mountGraphDrag} from './graph-drag.mjs?v=1';
const ns='http://www.w3.org/2000/svg';
function elem(tag,attrs={},text=null){
  const el=document.createElementNS(ns,tag);
  for(const [k,v] of Object.entries(attrs))el.setAttribute(k,String(v));
  if(text!==null)el.textContent=text;
  return el;
}
function draw(svg,e,side,revealed,P){
  svg.replaceChildren();
  const region=elem('g',{'data-drag-region':'23 23 297 247'});svg.append(region);
  const S=new Set(e.selection),T=new Set(side==='source'?e.domain:e.image),C=new Set(revealed&&!e.extension?(side==='source'?e.source:e.target):[]);
  const full=revealed&&e.extension!==null;
  const accent=side==='source'?'#245b91':'#9a581d';
  for(const [u,v] of edgeList(e.B).sort(([a,b],[c,d])=>Number(S.has(a)&&S.has(b))-Number(S.has(c)&&S.has(d)))){
    const important=S.has(u)&&S.has(v),proofEdge=(C.has(u)&&T.has(v))||(T.has(u)&&C.has(v));
    region.append(elem('line',{x1:P[u].x,y1:P[u].y,x2:P[v].x,y2:P[v].y,'data-u':u,'data-v':v,'data-highlighted':important,stroke:proofEdge?'#78519c':important?'#176b61':'#b5c3bf','stroke-width':proofEdge?3.6:important?2.8:1.6,'stroke-linecap':'round'}));
  }
  for(const v of vertices(e.B)){
    const {x,y}=P[v],marked=T.has(v),chosen=S.has(v),proof=C.has(v);
    const active=marked||full||proof;
    const color=proof?'#78519c':marked?accent:full?'#4b8275':chosen?'#e6f3ed':'#f0f4f2';
    const g=elem('g',{'data-vertex':v,'data-vertex-label':e.labels[v],'data-selected':chosen,'data-mapped':marked||full,'data-x':x,'data-y':y,transform:'translate('+x+' '+y+')'});
    g.append(elem('title',{},e.labels[v]+(chosen?' belongs to G':'')+(proof?', common neighbour':'')));
    if(chosen)g.append(elem('circle',{cx:0,cy:0,r:17.6,fill:'none',stroke:'#176b61','stroke-width':2.3}));
    if(proof)g.append(elem('circle',{cx:0,cy:0,r:20,fill:'none',stroke:'#78519c','stroke-width':2.6,'stroke-dasharray':'4 3','data-common-neighbour':v}));
    g.append(elem('circle',{cx:0,cy:0,r:13.5,fill:color,stroke:active?color:'#839990','stroke-width':1.3}));
    g.append(elem('text',{x:0,y:.5,fill:active?'white':'#29443f','font-size':11.5,'font-family':'system-ui,sans-serif','font-weight':650,'text-anchor':'middle','dominant-baseline':'central'},e.labels[v]));
    region.append(g);
  }
}
function mount(root){
  const name=root.dataset.lesson,e=checked(name),toggle=root.querySelector('.lesson-toggle'),result=root.querySelector('.lesson-result'),mapping=root.querySelector('.lesson-mapping');
  let revealed=false,positions={source:coordinates(e),image:coordinates(e)},controllers=[];
  const reset=root.querySelector('.graph-reset');reset.hidden=false;
  function render(){
    for(const c of controllers)c.dispose();controllers=[];
    for(const svg of root.querySelectorAll('svg[data-panel]')){
      const side=svg.dataset.panel;
      draw(svg,e,side,revealed,positions[side]);
      controllers.push(mountGraphDrag(svg,{onMove:({id,x,y})=>{positions[side][id]={x,y};}}));
    }
    const pairs=revealed&&e.extension?e.extension.map((v,u)=>[u,v]):e.domain.map((u,i)=>[u,e.image[i]]);
    mapping.replaceChildren();
    for(const [u,v] of pairs){
      const row=document.createElement('span');
      row.className='lesson-map-pair'+(e.domain.includes(u)?' initial':' additional');
      row.dataset.from=u;row.dataset.to=v;
      row.textContent=e.labels[u]+' → '+e.labels[v];
      mapping.append(row);
    }
    if(revealed&&!e.extension){
      const row=document.createElement('span');row.className='lesson-impossible';row.textContent=e.source.length+' common neighbour → '+e.target.length+' common neighbours';
      mapping.append(row);
    }
    toggle.textContent=revealed?e.hide:e.reveal;
    toggle.setAttribute('aria-pressed',String(revealed));
    result.textContent=revealed?e.answer:e.prompt;
    result.dataset.outcome=revealed?(e.extension?'yes':'no'):'';
  }
  reset.addEventListener('click',()=>{positions={source:coordinates(e),image:coordinates(e)};render();});
  toggle.addEventListener('click',()=>{revealed=!revealed;render();});render();
}
for(const root of document.querySelectorAll('[data-lesson]'))mount(root);
