// Shared geometry-only interaction for the educational graph illustrations.
// A drawing region owns its original labelled vertices and fixed edge set.
// Moving a vertex updates coordinates only, never adjacency or membership.
const ns='http://www.w3.org/2000/svg';
const clamp=(v,a,b)=>Math.min(b,Math.max(a,v));
function svgPoint(svg,event){
  const matrix=svg.getScreenCTM();
  if(!matrix)return null;
  const p=svg.createSVGPoint();p.x=event.clientX;p.y=event.clientY;
  return p.matrixTransform(matrix.inverse());
}
export function mountGraphDrag(svg,{onMove=()=>{}}={}){
  const regions=[],nodes=new Map(),hits=new Map(),listeners=[];
  let drag=null;
  function listen(target,name,fn,opts){
    target.addEventListener(name,fn,opts);
    listeners.push(()=>target.removeEventListener(name,fn,opts));
  }
  for(const region of svg.querySelectorAll('[data-drag-region]')){
    const bounds=region.dataset.dragRegion.split(/\s+/).map(Number);
    if(bounds.length!==4||!bounds.every(Number.isFinite)||bounds[0]>=bounds[2]||bounds[1]>=bounds[3])
      throw Error('Invalid drawing region');
    const part={region,bounds,vertices:new Map()};
    for(const el of region.querySelectorAll('circle[data-v],g[data-vertex]')){
      const group=el.localName==='g',id=Number(group?el.dataset.vertex:el.dataset.v);
      const x=Number(group?el.dataset.x:el.getAttribute('cx')),y=Number(group?el.dataset.y:el.getAttribute('cy'));
      if(part.vertices.has(id)||!Number.isInteger(id)||!Number.isFinite(x)||!Number.isFinite(y))
        throw Error('Invalid draggable vertex');
      const hit=document.createElementNS(ns,'circle');
      hit.setAttribute('data-drag-hit',String(id));
      hit.setAttribute('aria-hidden','true');hit.setAttribute('fill','transparent');
      hit.setAttribute('pointer-events','all');
      hit.setAttribute('r',group?'19':'12');
      // All hit areas are below the actual vertex markers. This makes a
      // small vertex easier to grab without concealing its neighbours.
      region.insertBefore(hit,region.querySelector('circle[data-v],g[data-vertex]'));
      const node={part,id,el,hit,group,x,y,initial:{x,y},edges:[]};
      part.vertices.set(id,node);nodes.set(el,node);hits.set(hit,node);
      hit.setAttribute('cx',String(x));hit.setAttribute('cy',String(y));
      el.setAttribute('data-draggable-vertex','');
      el.setAttribute('tabindex','0');el.setAttribute('role','group');
      const label=el.dataset.vertexLabel??String(id);
      el.setAttribute('aria-label','Vertex '+label+'; use arrow keys to move');
    }
    for(const edge of region.querySelectorAll('line[data-u][data-v]')){
      const u=part.vertices.get(Number(edge.dataset.u)),v=part.vertices.get(Number(edge.dataset.v));
      if(!u||!v)throw Error('An edge has no draggable endpoint');
      u.edges.push([edge,1]);v.edges.push([edge,2]);
    }
    regions.push(part);
  }
  if(!regions.length)throw Error('No draggable graph regions');
  svg.setAttribute('data-graph-draggable','true');
  svg.setAttribute('role','group');
  function position(node,x,y){
    const [l,t,r,b]=node.part.bounds;
    node.x=clamp(x,l,r);node.y=clamp(y,t,b);
    const {el,hit,group}=node;
    if(group){
      el.dataset.x=String(node.x);el.dataset.y=String(node.y);
      el.setAttribute('transform','translate('+node.x+' '+node.y+')');
    }else{
      el.setAttribute('cx',String(node.x));el.setAttribute('cy',String(node.y));
    }
    hit.setAttribute('cx',String(node.x));hit.setAttribute('cy',String(node.y));
    for(const [edge,end] of node.edges){
      edge.setAttribute('x'+end,String(node.x));edge.setAttribute('y'+end,String(node.y));
    }
    onMove({region:node.part.region,id:node.id,x:node.x,y:node.y});
  }
  function finish(event){
    if(!drag||event.pointerId!==drag.pointer)return;
    drag.node.el.removeAttribute('data-dragging');drag=null;
  }
  listen(svg,'pointerdown',event=>{
    if(drag||event.button!==0||event.isPrimary===false)return;
    const target=event.target.closest('[data-draggable-vertex],[data-drag-hit]');
    if(!target)return;
    const p=svgPoint(svg,event);if(!p)return;
    let node=nodes.get(target);
    if(!node){
      const hit=hits.get(target);if(!hit)return;
      // Overlapping touch targets are resolved by actual distance to the
      // centre in this region, not by the order in which dots were drawn.
      node=[...hit.part.vertices.values()].reduce((a,b)=>
        Math.hypot(a.x-p.x,a.y-p.y)<=Math.hypot(b.x-p.x,b.y-p.y)?a:b);
    }
    event.preventDefault();
    drag={node,pointer:event.pointerId,dx:node.x-p.x,dy:node.y-p.y};
    node.el.setAttribute('data-dragging','true');
    if(event.pointerType==='mouse')node.el.focus({preventScroll:true});
    svg.setPointerCapture(event.pointerId);
  });
  listen(svg,'pointermove',event=>{
    if(!drag||drag.pointer!==event.pointerId)return;
    const p=svgPoint(svg,event);if(!p)return;
    position(drag.node,p.x+drag.dx,p.y+drag.dy);
  });
  for(const name of ['pointerup','pointercancel','lostpointercapture'])listen(svg,name,finish);
  listen(svg,'keydown',event=>{
    const node=nodes.get(event.target.closest('[data-draggable-vertex]'));
    const delta={ArrowLeft:[-1,0],ArrowRight:[1,0],ArrowUp:[0,-1],ArrowDown:[0,1]}[event.key];
    if(!node||!delta)return;
    event.preventDefault();event.stopPropagation();
    const step=event.shiftKey?12:4;
    position(node,node.x+delta[0]*step,node.y+delta[1]*step);
  });
  return {
    reset(){
      if(drag){drag.node.el.removeAttribute('data-dragging');drag=null;}
      for(const part of regions)for(const node of part.vertices.values())position(node,node.initial.x,node.initial.y);
    },
    dispose(){
      if(drag){drag.node.el.removeAttribute('data-dragging');drag=null;}
      for(const remove of listeners)remove();
      for(const node of nodes.values()){
        node.hit.remove();node.el.removeAttribute('data-draggable-vertex');
        node.el.removeAttribute('tabindex');node.el.removeAttribute('role');node.el.removeAttribute('aria-label');
      }
      svg.removeAttribute('data-graph-draggable');
    }
  };
}
