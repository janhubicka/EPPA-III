import {vertices,edgeList} from './core.mjs';
import {checkedCycle,cyclePoints,matchingExperiment} from './half-size-model.mjs?v=1';
import {mountGraphDrag} from './graph-drag.mjs?v=1';
const ns='http://www.w3.org/2000/svg',byId=id=>document.getElementById(id);
function elem(tag,attrs={},value=null){
  const e=document.createElementNS(ns,tag);
  for(const [k,v] of Object.entries(attrs))e.setAttribute(k,String(v));
  if(value!==null)e.textContent=value;
  return e;
}
function build(svg,e,pairs=[]){
  const P=cyclePoints(e.cycle),region=elem('g',{'data-drag-region':'22 22 298 248'});svg.replaceChildren(region);
  function line(u,v,relation){
    region.append(elem('line',{'data-u':u,'data-v':v,'data-relation':relation,
      x1:P[u].x,y1:P[u].y,x2:P[v].x,y2:P[v].y,
      stroke:relation==='orbital'?'#a66a32':'#b5c3bf','stroke-width':relation==='orbital'?1.8:2.4,
      'stroke-dasharray':relation==='orbital'?'6 5':'none','stroke-linecap':'round'}));
  }
  for(const [u,v] of pairs)line(u,v,'orbital');
  for(const [u,v] of edgeList(e.H))line(u,v,'edge');
  for(const v of vertices(e.H)){
    const {x,y}=P[v],g=elem('g',{'data-vertex':v,'data-x':x,'data-y':y,transform:'translate('+x+' '+y+')'});
    g.append(elem('circle',{cx:0,cy:0,r:13.5,stroke:'#879d94','stroke-width':1.3}));
    g.append(elem('text',{x:0,y:.5,'text-anchor':'middle','dominant-baseline':'central','font-size':12,'font-weight':650,'font-family':'system-ui,sans-serif','pointer-events':'none'},String(v)));
    region.append(g);
  }
  const drag=mountGraphDrag(svg);
  function highlight(S){
    const selected=new Set(S);
    for(const line of region.querySelectorAll('line[data-relation]')){
      const both=selected.has(Number(line.dataset.u))&&selected.has(Number(line.dataset.v));
      line.dataset.highlighted=String(both);
      if(line.dataset.relation==='edge'){
        line.setAttribute('stroke',both?'#176b61':'#b5c3bf');
        line.setAttribute('stroke-width',both?'3':'2.2');
      }else{
        line.setAttribute('stroke',both?'#9d3739':'#a66a32');
        line.setAttribute('stroke-width',both?'3.1':'1.8');
      }
    }
    for(const node of region.querySelectorAll('g[data-vertex]')){
      const yes=selected.has(Number(node.dataset.vertex));node.dataset.selected=String(yes);
      node.querySelector('circle').setAttribute('fill',yes?'#176b61':'#edf3ef');
      node.querySelector('text').setAttribute('fill',yes?'white':'#29443f');
    }
  }
  highlight(e.selection);return {highlight,reset:()=>drag.reset()};
}
const slider=byId('selectionSize'),initial=matchingExperiment(Number(slider.value));
const matching=build(byId('matchingDrawing'),initial,initial.pairs);
function update(){
  const e=matchingExperiment(Number(slider.value));
  matching.highlight(e.selection);
  byId('ratioValue').textContent=e.k+'/'+e.H.length;
  byId('insideCount').textContent=e.k;
  byId('outsideCount').textContent=e.outside;
  byId('crossingCount').textContent=e.crossing;
  byId('internalCount').textContent=e.internal;
  const status=byId('matchingStatus');status.dataset.forced=String(e.forced);
  status.textContent=e.forced?
    'More than half: at least '+(e.k-e.H.length/2)+' antipodal '+(e.k-e.H.length/2===1?'pair must':'pairs must')+' lie entirely in G. The displayed set has '+e.internal+'.':
    e.k===e.H.length/2?'Exactly half: every antipodal pair crosses. No antipodal pair lies wholly in G.':
    'Below half: all '+e.k+' selected vertices can have their antipodes outside G.';
}
slider.addEventListener('input',update);update();
const reset=byId('matchingReset');reset.hidden=false;reset.addEventListener('click',()=>matching.reset());
for(const root of document.querySelectorAll('[data-cycle-example]')){
  const e=checkedCycle(root.dataset.cycleExample),drawing=build(root.querySelector('svg'),e);
  const button=root.querySelector('.graph-reset');button.hidden=false;
  button.addEventListener('click',()=>drawing.reset());
}
