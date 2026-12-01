// Independent, simple undirected query graph editor. The catalogue is never
// modified: the only search input produced here is a labelled graph6 code.
import {decode,encode,edgeList,vertices,complement,MAX_CATALOGUE_ORDER} from './core.mjs';
import {routeGraphEdges} from './layouts.mjs?v=edge-routing-2';

export const MAX_QUERY_VERTICES=MAX_CATALOGUE_ORDER;
const copyGraph=A=>A.map(row=>row.slice());
function validate(A){
  if(!Array.isArray(A)||A.length<1||A.length>MAX_QUERY_VERTICES||
      !A.every(r=>Array.isArray(r)&&r.length===A.length&&r.every(v=>typeof v==='boolean')))
    throw Error(`Query graphs must have 1–${MAX_QUERY_VERTICES} vertices.`);
  if(!A.every((r,i)=>!r[i]&&r.every((v,j)=>v===A[j][i])))throw Error('Expected a simple undirected graph.');
}
function index(A,v){
  if(!Number.isInteger(v)||v<0||v>=A.length)throw Error('Invalid vertex.');
}
export function presetGraph(kind,n){
  if(!Number.isInteger(n)||n<1||n>MAX_QUERY_VERTICES)throw Error(`Choose an order between 1 and ${MAX_QUERY_VERTICES}.`);
  if(!['empty','complete','path','cycle'].includes(kind))throw Error('Invalid graph preset.');
  if(kind==='cycle'&&n<3)throw Error('A simple cycle needs at least three vertices.');
  return Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i!==j&&(
    kind==='complete'||((kind==='path'||kind==='cycle')&&Math.abs(i-j)===1)||
    (kind==='cycle'&&Math.abs(i-j)===n-1)
  )));
}
export function addVertex(A){
  validate(A);
  if(A.length===MAX_QUERY_VERTICES)throw Error(`The catalogue supports query graphs of at most ${MAX_QUERY_VERTICES} vertices.`);
  return [...A.map(r=>[...r,false]),Array(A.length+1).fill(false)];
}
export function removeVertex(A,v){
  validate(A);index(A,v);
  if(A.length===1)throw Error('The query must contain at least one vertex.');
  return A.filter((_,i)=>i!==v).map(r=>r.filter((_,i)=>i!==v));
}
export function toggleEdge(A,u,v){
  validate(A);index(A,u);index(A,v);
  if(u===v)throw Error('Loops are not allowed.');
  const B=copyGraph(A);B[u][v]=B[v][u]=!A[u][v];return B;
}
export class GraphEditorModel{
  constructor(A=presetGraph('empty',1)){validate(A);this.A=copyGraph(A);this.past=[];this.future=[];}
  replace(A,{reset=false}={}){
    validate(A);
    if(reset){this.past=[];this.future=[];}
    else if(encode(A)!==encode(this.A)){this.past.push(copyGraph(this.A));if(this.past.length>100)this.past.shift();this.future=[];}
    this.A=copyGraph(A);
  }
  add(){this.replace(addVertex(this.A));}
  remove(v){this.replace(removeVertex(this.A,v));}
  toggle(u,v){this.replace(toggleEdge(this.A,u,v));}
  undo(){if(this.past.length){this.future.push(copyGraph(this.A));this.A=this.past.pop();return true;}return false;}
  redo(){if(this.future.length){this.past.push(copyGraph(this.A));this.A=this.future.pop();return true;}return false;}
  get graph6(){return encode(this.A);}
}

const NS='http://www.w3.org/2000/svg';
const el=(tag,attrs={})=>{
  const e=document.createElementNS(NS,tag);
  for(const [k,v] of Object.entries(attrs))e.setAttribute(k,v);
  return e;
};
const clamp=(x,a,b)=>Math.max(a,Math.min(b,x));
function positions(n,kind='circle'){
  if(kind==='grid'){
    const cols=Math.ceil(Math.sqrt(n)),rows=Math.ceil(n/cols);
    return Array.from({length:n},(_,i)=>({
      x:cols===1?200:42+(i%cols)*316/(cols-1),
      y:rows===1?130:32+Math.floor(i/cols)*196/(rows-1)
    }));
  }
  if(n===1)return [{x:200,y:130}];
  if(n===2)return [{x:125,y:130},{x:275,y:130}];
  return Array.from({length:n},(_,i)=>({
    x:200+151*Math.cos(-Math.PI/2+2*Math.PI*i/n),
    y:130+100*Math.sin(-Math.PI/2+2*Math.PI*i/n)
  }));
}

export function mountGraphEditor({query,onChange=()=>{}}){
  const $=id=>document.getElementById(id);
  const panel=$('graphEditor'),toggle=$('toggleEditor'),svg=$('queryDrawing'),
        matrix=$('queryMatrix'),matrixDetails=$('matrixDetails'),tools=$('graphEditControls');
  const model=new GraphEditorModel();
  let P=positions(1),first=null,invalid=false,opened=false,mode='occupancy',drag=null;
  function note(message){$('queryEditorStatus').textContent=message;}
  function selectMode(){
    first=null;render();
    note($('editorMode').value==='delete'?'Click a vertex to delete it.':
         $('editorMode').value==='move'?'Drag vertices to rearrange the drawing; the graph does not change.':
         'Click two vertices to add or remove their edge. Click an existing edge to remove it.');
  }
  function syncFromText(){
    const value=query.value.trim();
    if(!value){
      invalid=true;first=null;
      render();note('Enter graph6 or choose a new graph below.');return false;
    }
    try{
      const A=decode(value);
      if(encode(A)!==model.graph6){
        model.replace(A,{reset:true});P=positions(A.length,$('editorLayout').value);first=null;
      }
      invalid=false;
      render();
      note('Edit the graph visually or enter another graph6 string.');
      return true;
    }catch(e){
      invalid=true;first=null;render();note(e.message+' — correct the text or choose a new graph.');return false;
    }
  }
  function renderMatrix(){
    matrix.replaceChildren();
    if(invalid||!matrixDetails.open)return;
    const A=model.A,table=document.createElement('table');
    table.className='adjacency-table';
    table.setAttribute('aria-label','Upper triangular adjacency matrix');
    const head=document.createElement('thead'),tr=document.createElement('tr');
    tr.append(document.createElement('th'));
    for(const v of vertices(A)){const th=document.createElement('th');th.scope='col';th.textContent=v;tr.append(th);}
    head.append(tr);table.append(head);
    const body=document.createElement('tbody');
    for(const u of vertices(A)){
      const row=document.createElement('tr'),th=document.createElement('th');th.scope='row';th.textContent=u;row.append(th);
      for(const v of vertices(A)){
        const td=document.createElement('td');
        if(v>u){
          const b=document.createElement('button');b.type='button';b.className='matrix-cell';
          b.dataset.edge=u+','+v;b.setAttribute('aria-label','Edge '+u+'–'+v);
          b.setAttribute('aria-pressed',String(A[u][v]));
          b.textContent=A[u][v]?'1':'0';
          b.onclick=()=>{model.toggle(u,v);first=null;commit(A[u][v]?'Edge removed.':'Edge added.');matrix.querySelector('[data-edge="'+u+','+v+'"]')?.focus({preventScroll:true});};
          td.append(b);
        }else{td.textContent=v===u?'—':'';td.className='matrix-inactive';}
        row.append(td);
      }
      body.append(row);
    }
    table.append(body);matrix.append(table);
  }
  function render(){
    const A=model.A,n=A.length;
    tools.disabled=invalid;
    $('addQueryVertex').disabled=invalid||n>=MAX_QUERY_VERTICES;
    $('undoQuery').disabled=invalid||!model.past.length;
    $('redoQuery').disabled=invalid||!model.future.length;
    $('clearQueryEdges').disabled=invalid||!edgeList(A).length;
    $('complementQuery').disabled=invalid||n===1;
    $('queryStats').textContent=invalid?'Invalid or empty graph6':n+' '+(n===1?'vertex':'vertices')+' · '+edgeList(A).length+' edges';
    $('presetOrder').value=n;
    svg.replaceChildren();
    if(invalid){
      const t=el('text',{x:200,y:130,'text-anchor':'middle',fill:'#64757b','font-size':13});
      t.textContent='No valid query graph';svg.append(t);renderMatrix();return;
    }
    const r=n>18?6:9,routes=routeGraphEdges(P,edgeList(A),{radius:r,bounds:[0,0,400,260],fast:!!drag});
    for(const route of routes){
      const {u,v}=route,p=P[u],q=P[v];
      const shape=route.curved?'path':'line',geometry=route.curved?{d:route.path,fill:'none'}:{x1:p.x,y1:p.y,x2:q.x,y2:q.y};
      svg.append(el(shape,{...geometry,stroke:'#416c66','stroke-width':1.7,'pointer-events':'none','data-graph-edge':'','data-u':u,'data-v':v,'data-curved':String(route.curved),'data-route-clear':String(route.clear)}));
      if($('editorMode').value==='edges'){
        const hit=el(shape,{...geometry,stroke:'transparent','stroke-width':10,'data-editor-edge':u+','+v,tabindex:0,role:'button','aria-label':'Remove edge '+u+'–'+v});
        svg.append(hit);
      }
    }
    for(const v of vertices(A)){
      const p=P[v],active=v===first;
      const node=el('circle',{cx:p.x,cy:p.y,r,fill:active?'#176b61':'#fff',stroke:active?'#176b61':'#346d65','stroke-width':active?3:1.8,'data-editor-v':v,tabindex:0,role:'button','aria-label':'Vertex '+v,'aria-pressed':String(active)});
      svg.append(node);
      const label=el('text',{x:p.x,y:p.y+r+11,'text-anchor':'middle','pointer-events':'none',fill:'#425b60','font-size':10});
      label.textContent=v;svg.append(label);
    }
    renderMatrix();
  }
  function commit(message='Graph updated.'){
    invalid=false;query.value=model.graph6;render();note(message);onChange();
  }
  function load(A,{show=true,reset=true}={}){
    model.replace(A,{reset});P=positions(A.length,$('editorLayout').value);
    first=null;invalid=false;commit('Query graph loaded.');
    if(show)setOpen(true);
  }
  function setOpen(value){
    opened=value;panel.hidden=!opened||mode==='occupancy';
    toggle.setAttribute('aria-expanded',String(opened&&mode!=='occupancy'));
    toggle.textContent=opened?'Hide editor':'Draw / edit graph';
    if(opened&&mode!=='occupancy'){
      if(!query.value.trim())load(presetGraph('empty',1),{show:false});
      else syncFromText();
    }
  }
  function setMode(next){
    const previous=mode;mode=next;
    if(mode==='occupancy'){panel.hidden=true;toggle.setAttribute('aria-expanded','false');return;}
    // Extension search is the primary use of the editor. Show it when
    // beginning a new blank query; pasted codes can keep it collapsed.
    if(mode==='extension'&&previous!=='extension'&&!query.value.trim())opened=true;
    setOpen(opened);
  }
  function act(v){
    if(invalid)return;
    const kind=$('editorMode').value;
    if(kind==='move'){note('Drag this vertex to move it.');return;}
    if(kind==='delete'){
      if(model.A.length===1){note('Keep at least one vertex in the query.');return;}
      model.remove(v);P.splice(v,1);first=null;
      commit('Vertex '+v+' deleted; remaining vertices renumbered from zero.');
      return;
    }
    if(first===null){first=v;render();note('Vertex '+v+' selected. Choose another vertex to toggle an edge.');}
    else if(first===v){first=null;render();note('Selection cleared; loops are not allowed.');}
    else{
      const u=first,existed=model.A[u][v];model.toggle(u,v);first=null;
      commit('Edge '+u+'–'+v+(existed?' removed.':' added.'));
    }
    svg.querySelector('[data-editor-v="'+v+'"]')?.focus({preventScroll:true});
  }
  function edgeAct(target){
    const [u,v]=target.dataset.editorEdge.split(',').map(Number);
    if(!invalid&&$('editorMode').value==='edges'&&model.A[u][v]){
      model.toggle(u,v);first=null;commit('Edge '+u+'–'+v+' removed.');
    }
  }
  svg.addEventListener('click',e=>{
    if(invalid)return;
    const node=e.target.closest('[data-editor-v]'),edge=e.target.closest('[data-editor-edge]');
    if(node)act(Number(node.dataset.editorV));else if(edge)edgeAct(edge);
    else if(first!==null){first=null;render();note('Selection cleared.');}
  });
  svg.addEventListener('keydown',e=>{
    if(e.key==='Escape'){first=null;render();note('Selection cleared.');return;}
    if(!['Enter',' '].includes(e.key))return;
    const node=e.target.closest('[data-editor-v]'),edge=e.target.closest('[data-editor-edge]');
    if(node||edge){e.preventDefault();if(node)act(Number(node.dataset.editorV));else edgeAct(edge);}
  });
  svg.addEventListener('pointerdown',e=>{
    const node=e.target.closest('[data-editor-v]');
    if(invalid||!node||$('editorMode').value!=='move')return;
    e.preventDefault();drag={v:Number(node.dataset.editorV),pointer:e.pointerId};
    svg.setPointerCapture(e.pointerId);
  });
  svg.addEventListener('pointermove',e=>{
    if(!drag||drag.pointer!==e.pointerId)return;
    const pt=svg.createSVGPoint();pt.x=e.clientX;pt.y=e.clientY;
    const transform=svg.getScreenCTM();if(!transform)return;
    const q=pt.matrixTransform(transform.inverse());
    P[drag.v]={x:clamp(q.x,12,388),y:clamp(q.y,12,237)};render();
  });
  function endDrag(e){if(drag&&drag.pointer===e.pointerId){drag=null;render();}}
  svg.addEventListener('pointerup',endDrag);svg.addEventListener('pointercancel',endDrag);
  toggle.onclick=()=>setOpen(!opened);
  $('editorMode').onchange=selectMode;
  $('editorLayout').onchange=()=>{P=positions(model.A.length,$('editorLayout').value);render();};
  $('addQueryVertex').onclick=()=>{
    model.add();P=positions(model.A.length,$('editorLayout').value);first=null;commit('Added isolated vertex '+(model.A.length-1)+'.');
  };
  $('undoQuery').onclick=()=>{if(model.undo()){first=null;P=positions(model.A.length,$('editorLayout').value);commit('Graph edit undone.');}};
  $('redoQuery').onclick=()=>{if(model.redo()){first=null;P=positions(model.A.length,$('editorLayout').value);commit('Graph edit redone.');}};
  $('clearQueryEdges').onclick=()=>{model.replace(presetGraph('empty',model.A.length));first=null;commit('All edges removed.');};
  $('complementQuery').onclick=()=>{model.replace(complement(model.A));first=null;commit('Graph complemented.');};
  $('loadPreset').onclick=()=>{
    try{load(presetGraph($('graphPreset').value,Number($('presetOrder').value)),{reset:invalid,show:false});}
    catch(e){note(e.message);}
  };
  matrixDetails.addEventListener('toggle',renderMatrix);
  query.addEventListener('input',()=>{if(opened&&mode!=='occupancy')syncFromText();onChange();});
  render();
  function reset(){
    model.replace(presetGraph('empty',1),{reset:true});
    P=positions(1);first=null;drag=null;invalid=true;mode='occupancy';
    query.value='';matrixDetails.open=false;setOpen(false);render();
    note('Enter graph6 or choose a new graph.');onChange();
  }
  return {load,setMode,syncFromText,reset,isOpen:()=>opened};
}
