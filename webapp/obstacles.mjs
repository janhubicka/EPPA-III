import {vertices,edgeList} from './core.mjs';
import {checkedObstacle,analyse} from './obstacle-model.mjs?v=1';
import {mountGraphDrag} from './graph-drag.mjs?v=1';
const ns='http://www.w3.org/2000/svg';
function elem(tag,attrs={},value=null){
  const e=document.createElementNS(ns,tag);
  for(const [k,v] of Object.entries(attrs))e.setAttribute(k,String(v));
  if(value!==null)e.textContent=value;
  return e;
}
const edgeKey=(u,v)=>[Math.min(u,v),Math.max(u,v)].join(',');
function pathEdges(p){return new Set(p.slice(1).map((v,i)=>edgeKey(v,p[i])));}
for(const root of document.querySelectorAll('[data-obstacle]')){
  const name=root.dataset.obstacle,e=checkedObstacle(name),svg=root.querySelector('svg');
  const selector=root.querySelector('.obstacle-position'),show=root.querySelector('.show-paths'),reset=root.querySelector('.graph-reset');
  const region=elem('g',{'data-drag-region':'22 22 298 248'});svg.replaceChildren(region);
  const P=e.points;
  for(const [u,v] of edgeList(e.H))region.append(elem('line',{
    'data-u':u,'data-v':v,'data-relation':'edge',x1:P[u].x,y1:P[u].y,x2:P[v].x,y2:P[v].y,'stroke-linecap':'round'
  }));
  for(const v of vertices(e.H)){
    const {x,y}=P[v],label=String(e.cycle.indexOf(v)),g=elem('g',{'data-vertex':v,'data-vertex-label':label,'data-x':x,'data-y':y,transform:'translate('+x+' '+y+')'});
    g.append(elem('circle',{cx:0,cy:0,r:14,stroke:'#879d94','stroke-width':1.3}));
    g.append(elem('text',{x:0,y:.5,'text-anchor':'middle','dominant-baseline':'central','font-size':12,'font-weight':650,'font-family':'system-ui,sans-serif','pointer-events':'none'},label));
    region.append(g);
  }
  const drag=mountGraphDrag(svg);
  reset.hidden=false;reset.addEventListener('click',()=>drag.reset());
  function update(){
    const a=analyse(e,Number(selector.value)),S=new Set(a.S),paths=a.paths.map(pathEdges),chosenColor=a.good?'#176b61':'#a63336';
    for(const line of region.querySelectorAll('line[data-u]')){
      const u=Number(line.dataset.u),v=Number(line.dataset.v),key=edgeKey(u,v);
      const selected=S.has(u)&&S.has(v),p=show.checked&&paths[0].has(key),q=show.checked&&paths[1].has(key);
      line.dataset.highlighted=String(selected);line.dataset.path=p&&q?'both':p?'0':q?'1':'';
      line.setAttribute('stroke',p&&q?'#78519c':p?'#245b91':q?'#a15c22':selected?chosenColor:'#b5c3bf');
      line.setAttribute('stroke-width',p||q?'3.5':selected?'3':'2.2');
      line.setAttribute('stroke-dasharray',p||q?'6 3':'none');
    }
    for(const g of region.querySelectorAll('g[data-vertex]')){
      const v=Number(g.dataset.vertex),selected=S.has(v);
      g.dataset.selected=String(selected);
      g.querySelector('circle').setAttribute('fill',selected?chosenColor:'#edf3ef');
      g.querySelector('text').setAttribute('fill',selected?'white':'#29443f');
      g.querySelector('text').textContent=v===a.w?'x':String(e.cycle.indexOf(v));
      g.setAttribute('aria-label','Vertex '+(v===a.w?'x at position '+a.t:e.cycle.indexOf(v))+'; use arrow keys to move');
    }
    a.distances.forEach((d,i)=>root.querySelector('[data-distance="'+i+'"]').textContent=d);
    const verdict=root.querySelector('.obstacle-verdict');verdict.dataset.outcome=a.good?'yes':'no';
    verdict.textContent=a.good?
      'EPPA: the distances agree. Reflection swaps 0 and 1 while fixing x. All partial automorphisms extend.':
      'Not EPPA: swapping 0 and 1 while fixing x would change the graph distance from '+a.distances[0]+' to '+a.distances[1]+'.';
    root.querySelector('.obstacle-caption').textContent=a.good?'Green vertices form a good induced subgraph G.':'Red vertices form a failing induced subgraph G.';
    root.querySelector('.obstacle-link').setAttribute('href',a.href);
    root.dataset.outcome=a.good?'yes':'no';
  }
  selector.addEventListener('change',update);show.addEventListener('change',update);
  root.querySelector('.obstacle-try-good')?.addEventListener('click',()=>{selector.value='4';update();});
  update();
}
