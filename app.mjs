import {decode,encode,induced,edgeList,vertices,score,findInduced,occupancyMinimum,blockSystems,MAX_CATALOGUE_ORDER,CLASSIFICATION_GROUPS,orderRanges} from './core.mjs?v=manuscript-notation-1';
import {mountGraphEditor} from './graph-editor.mjs?v=edge-routing-2';
import {NamedGraphs,graphLayout,PaperLayouts,routeGraphEdges,triangularPrismPoints} from './layouts.mjs?v=edge-routing-2';
import {loadShardIndex,exactRecord,loadStorage,readDataJSON} from './catalogue-io.mjs';
import {loadCompactRegistry,canBrowseCompact,compactBrowse,lookupCompactRecord,loadOrdinaryExtension} from './compact-browse.mjs?v=shared-profiles-1';
import {parseSearchURL,buildSearchURL,DEFAULT_RENDERING,writeRenderingURL} from './search-url.mjs?v=manuscript-notation-1';
const $=id=>document.getElementById(id),pad=n=>String(n).padStart(2,'0');
const ns='http://www.w3.org/2000/svg';
const base=new URL('catalogue/',location.href).href.replace(/\/$/,'');
const caseBase=new URL('cases/',location.href).href.replace(/\/$/,'');
const analysisBase=new URL('analysis/',location.href).href.replace(/\/$/,'');
const wiki='https://github.com/janhubicka/EPPA-III/wiki/';
const state={results:[],page:0,active:null,A:null,P:[],goodness:[],variants:[],ranked:[],variant:0,selected:[],known:false,cert:null,manual:false,annotations:null,annotationState:'loading',orbitTruncated:false,rankTruncated:false};
let searchWorker=null,variantWorker=null,rankWorker=null,checkWorker=null,rankTimer=null,checkTimer=null,loadGeneration=0;
const caseCache=new Map(),coherenceCache=new Map(),pageSize=25;
let browserShards={},catalogueHosts={},catalogueReady=false,packed=false;
let compactRegistry=null,compactSession=null,compactController=null,compactEpoch=0,compactPageEpoch=0,compactPending=0,compactPageReady=false;
const resultCount=()=>compactSession?compactSession.total:compactPending||state.results.length;
function clearCompact(){compactController?.abort();compactController=null;compactEpoch++;compactPageEpoch++;compactSession=null;compactPending=0;compactPageReady=false;}
let searchMeter={checked:0,total:0,mode:'occupancy',n:null,exact:false};
let pendingLink=null,catalogueLimit=25,availableOrders=Array.from({length:25},(_,i)=>i+1),submittedSearchURL=null;
let rendering={...DEFAULT_RENDERING};
const filterCache=new Map(),obstacleCache=new Map();
let hostObstacles=[],obstacleToken=0;
const blockCache=new Map(),defaultLayoutCache=new Map(),hostNameCache=new Map();
const miniRecords=new WeakMap();let renderedPage=-1;
let namedGraphs=new NamedGraphs(),paperLayouts=new PaperLayouts();
state.blockSystems=[];state.blockError='';
const worker=()=>new Worker(new URL('./worker.mjs?v=shared-profiles-1',import.meta.url),{type:'module'});
function stop(w){if(w)w.terminate();}
function elem(name,attrs={}){const e=document.createElementNS(ns,name);for(const [k,v] of Object.entries(attrs))e.setAttribute(k,v);return e;}
function setText(id,t){$(id).textContent=t;}
function status(id,s){const e=$(id);e.className='status '+s;e.textContent={yes:'Yes',no:'No',unknown:'Unknown',checking:'Checking…'}[s]||'—';}
function msg(t){setText('progress',t);}
function showSearchMeter(phase,d={}){
  const m=searchMeter,bar=$('searchProgress');
  if(Number.isSafeInteger(d.checked))m.checked=d.checked;
  if(d.n!==undefined)m.n=d.n;
  if(d.exact)m.exact=true;
  const complete=phase==='complete',active=phase==='running';
  $('searchProgressBox').hidden=false;bar.max=Math.max(1,m.total);bar.value=complete?bar.max:Math.min(m.checked,bar.max);
  $('searchProgressBox').dataset.phase=phase;
  const fmt=n=>n.toLocaleString();
  const pct=m.total?Math.min(100,Math.floor(100*m.checked/m.total)):0;
  let label=m.exact?(complete?'Exact labelled lookup complete':'Exact labelled witness H found'):
    m.total?fmt(m.checked)+' / '+fmt(m.total)+' catalogue graphs checked'+(complete?' · 100%':' · '+pct+'%'):
    complete?'No published graphs in this range':'Preparing catalogue search';
  if(active)label+=(m.n?' · order '+m.n:'')+' · more results may appear';
  else if(phase==='stopped')label+=' · stopped; results are partial';
  else if(phase==='error')label+=' · interrupted; results are partial';
  else if(complete&&d.missingOrders?.length)label+=' · available orders only';
  setText('searchProgressText',label);
  setText('searchProgressMatches',fmt(resultCount())+' matches found');
  bar.setAttribute('aria-valuetext',label);
  $('searchProgressBox').setAttribute('aria-busy',String(active));
}
async function readJSON(url,options){const r=await fetch(url,options);if(!r.ok)throw Error(r.status+' '+url);return r.json();}
function option(text,value){const e=document.createElement('option');e.textContent=text;e.value=value;return e;}
function download(name,data,type){const url=URL.createObjectURL(new Blob([data],{type})),a=document.createElement('a');a.href=url;a.download=name;a.click();setTimeout(()=>URL.revokeObjectURL(url),1000);}
async function copy(text,label='Copy graph6:'){try{await navigator.clipboard.writeText(text);}catch{window.prompt(label,text);}}
function hostName(code,A=null){
  if(hostNameCache.has(code))return hostNameCache.get(code);
  const G=A||decode(code),paper=paperLayouts.lookup(code,G);
  const info=namedGraphs.host(code,G)||(paper?{name:paper.name,aliases:[],hog:null,coords:paper.coords}:null);
  if(hostNameCache.size>=512)hostNameCache.delete(hostNameCache.keys().next().value);
  hostNameCache.set(code,info);return info;
}
const hogSearch='https://houseofgraphs.org/search';
function graphReference(nameId,linkId,info,code){
  if(nameId){
    const e=$(nameId);e.hidden=!info;e.textContent=info?info.name:'';
    e.title=info?.aliases?.join(' · ')||'';
  }
  const a=$(linkId);a.hidden=!code||code==='—';
  if(a.hidden){a.removeAttribute('href');a.onclick=null;return;}
  const direct=Number.isInteger(info?.hog)&&info.hog>0;
  a.href=direct?'https://houseofgraphs.org/graphs/'+info.hog:hogSearch;
  a.textContent=direct?'House of Graphs #'+info.hog:'Copy graph6 & search House of Graphs';
  a.title=direct?'Open the verified House of Graphs entry in a new tab':'Copy this graph6 string, then paste it into the House of Graphs graph6 search.';
  a.onclick=direct?null:()=>{copy(code);};
}
function cachedBlocks(record,A){
  const code=record.host_graph6;
  if(!blockCache.has(code)){
    if(blockCache.size>=64)blockCache.delete(blockCache.keys().next().value);
    blockCache.set(code,blockSystems(A,record.generators));
  }
  return blockCache.get(code);
}
function defaultHostLayout(record,A=null,info=null){
  const code=record.host_graph6;
  if(defaultLayoutCache.has(code))return defaultLayoutCache.get(code);
  A=A||decode(code);info=info||hostName(code,A);
  let blocks=null;
  try{blocks=cachedBlocks(record,A)[0]||null;}catch{} // setupBlocks reports errors when opened
  const paper=paperLayouts.lookup(code,A);
  const layout=graphLayout(A,'auto',{template:paper?.coords||info?.coords,blocks});
  if(paper&&layout.method!=='Planar triangular prism'){layout.method=paper.method;layout.source=paper.source;layout.adaptation=paper.adaptation;}
  const value={...layout,E:edgeList(A),n:A.length};
  if(defaultLayoutCache.size>=256)defaultLayoutCache.delete(defaultLayoutCache.keys().next().value);
  defaultLayoutCache.set(code,value);return value;
}
function applyGraphLayout(selection=null){
  if(!state.active)return;
  const kind=$('layout').value,blocks=state.blockSystems[Number($('blockSystem').value)]||state.blockSystems[0]||null;
  const paper=kind==='auto'&&selection?.length&&!triangularPrismPoints(state.A)?paperLayouts.lookup(state.active.record.host_graph6,state.A,selection):null;
  const r=paper?{...graphLayout(state.A,'auto',{template:paper.coords}),method:paper.method,source:paper.source,adaptation:paper.adaptation}:
    kind==='auto'?defaultHostLayout(state.active.record,state.A,state.nameInfo):
    graphLayout(state.A,kind,{template:state.nameInfo?.coords,blocks});
  // Keep the cached default unmodified when a user drags vertices.
  state.P=r.points.map(p=>({...p}));setText('layoutNote',r.method);
  $('layoutNote').title=r.source?[r.source,r.adaptation].filter(Boolean).join(' — '):'';
}
// Route once per geometry, not once per highlighted selection or obstacle
// panel. Cache only the latest main drawing (coordinates are mutable).
let lastRouting=null;
function routedEdges(P,E,radius,fast=false){
  const graph=E.map(e=>e.join(',')).join(';')+'|'+radius;
  const key=P.map(p=>p.x+','+p.y).join(';')+'|'+graph+'|'+fast;
  if(lastRouting?.key===key)return lastRouting.routes;
  const previousRoutes=fast&&lastRouting?.graph===graph?lastRouting.routes:[];
  const routes=routeGraphEdges(P,E,{radius,fast,previousRoutes});
  lastRouting={key,graph,routes};return routes;
}
function drawEdge(svg,P,r,attrs){
  const {u,v}=r,meta={'data-graph-edge':'','data-u':u,'data-v':v,'data-curved':String(r.curved),'data-route-clear':String(r.clear)};
  const e=r.curved?elem('path',{d:r.path,fill:'none',...attrs,...meta}):
    elem('line',{x1:P[u].x,y1:P[u].y,x2:P[v].x,y2:P[v].y,...attrs,...meta});
  const title=elem('title');title.textContent='Edge '+u+' – '+v+(r.clear?'':' · Crowded route; drag vertices to separate');e.append(title);svg.append(e);
}
function drawMini(s,record){
  if(s.dataset.layoutReady==='true')return;
  const {points:P,E,n,method}=defaultHostLayout(record);
  s.replaceChildren();
  for(const r of routeGraphEdges(P,E,{radius:n>16?7.5:10}))drawEdge(s,P,r,{stroke:'#a8bcba','stroke-width':2.7,'stroke-linecap':'round'});
  for(const [i,p] of P.entries())s.append(elem('circle',{cx:p.x,cy:p.y,r:n>16?7.5:10,fill:'#346d65','data-mini-v':i}));
  s.dataset.layoutMethod=method;s.dataset.layoutReady='true';
}
// Only visible (or nearly visible) thumbnails need full default coordinates.
const previewObserver=new IntersectionObserver(entries=>{
  for(const e of entries){
    if(!e.isIntersecting)continue;
    previewObserver.unobserve(e.target);
    if(!e.target.isConnected)continue;
    const r=miniRecords.get(e.target);
    if(r)drawMini(e.target,r);
  }
},{root:$('results'),rootMargin:'80px 0px'});
function mini(record){
  const s=elem('svg',{viewBox:'0 0 320 260',class:'mini','aria-hidden':'true'});
  miniRecords.set(s,record);
  if(defaultLayoutCache.has(record.host_graph6))drawMini(s,record);
  else{
    const t=elem('text',{x:160,y:130,'text-anchor':'middle',fill:'#a8bcba','font-size':30});t.textContent='…';s.append(t);
    previewObserver.observe(s);
  }
  return s;
}
function renderResults(){
  const parent=$('results'),start=state.page*pageSize,total=resultCount(),end=Math.min(start+pageSize,total),renderEnd=compactSession&&!compactPageReady?start:end;
  // Append new results instead of replacing visible rows, preserving scroll/focus.
  if(renderedPage!==state.page||parent.children.length>renderEnd-start){
    for(const s of parent.querySelectorAll('svg.mini'))previewObserver.unobserve(s);
    parent.replaceChildren();parent.scrollTop=0;renderedPage=state.page;
  }
  for(let i=start+parent.children.length;i<renderEnd;i++){
    const item=state.results[compactSession?i-start:i],r=item.record,b=document.createElement('button');b.type='button';b.className='result';
    b.dataset.host=r.host_graph6;
    const text=document.createElement('div'),name=document.createElement('strong'),detail=document.createElement('span');
    text.className='result-copy';detail.className='result-size';
    const info=hostName(r.host_graph6),counts=r.order+' vertices · '+(r.edges??'?')+' edges';
    name.textContent=info?.name||counts;name.title=info?.aliases?.join(' · ')||'';
    const sizes=item.matches.map(w=>w.selected_vertices.length);
    detail.textContent=sizes.length?item.matches.length+' orbit'+(item.matches.length===1?'':'s')+' · max '+Math.max(...sizes)+' vertices'+(item.partial?' · partial matches':''):r.status==='complete'?'No selections at this coverage':r.status;
    text.append(name);if(info){const stats=document.createElement('span');stats.className='result-counts';stats.textContent=counts;text.append(stats);}text.append(detail);
    if(item.classification?.length){const tag=document.createElement('span');tag.className='result-class';tag.textContent=item.classification.map(k=>k==='other'?'Outside classification':k==='unknown'?'Classification unresolved':'Case '+k.replace(/^3([abc])$/,'3($1)')).join(' · ');text.append(tag);}
    b.append(mini(r),text);b.onclick=()=>open(item);parent.append(b);
  }
  for(const b of parent.children){
    const active=state.active?.record.host_graph6===b.dataset.host;
    b.classList.toggle('active',active);b.setAttribute('aria-pressed',String(active));
    if(active){const s=b.querySelector('svg.mini');if(s){previewObserver.unobserve(s);drawMini(s,state.active.record);}}
  }
  setText('resultCount',total.toLocaleString()+' witnesses');
  setText('pageNo',total?(start+1)+'–'+end+' / '+total+(compactSession&&!compactPageReady?' · loading':''):'—');
  $('prevPage').disabled=state.page===0||!!compactSession&&!compactPageReady;$('nextPage').disabled=end>=total||!!compactSession&&!compactPageReady;
}
// Unchecked limits are semantically absent, regardless of the saved values.
function searchLimits(mode=$('mode').value){
  const host=mode==='host',order=!host&&$('limitOrder').checked,occupancy=!host&&$('limitOccupancy').checked;
  return {min:order?Number($('min').value):1,max:order?Number($('max').value):catalogueLimit,ratio:occupancy?$('ratio').value:'0'};
}
function advancedFilterLabels(){
  const labels=[];
  if($('connected').checked)labels.push('connected H');
  if($('coconnected').checked)labels.push('connected complement');
  if(!$('primitive').checked||!$('imprimitive').checked)labels.push($('primitive').checked?'primitive only':$('imprimitive').checked?'imprimitive only':'no group types selected');
  if($('nonhomogeneous').checked)labels.push('nonhomogeneous only');
  if($('coherentOnly').checked)labels.push('coherent only');
  if($('noncoherentOnly').checked)labels.push('non-coherent only');
  const selected=CLASSIFICATION_GROUPS.filter(k=>$('class-'+k).checked);
  if(selected.length!==CLASSIFICATION_GROUPS.length){
    const known=CLASSIFICATION_GROUPS.filter(k=>!['other','unknown'].includes(k));
    if(selected.length===known.length&&known.every(k=>selected.includes(k)))labels.push('listed forms only');
    else if(selected.length===1&&selected[0]==='4')labels.push('sporadic forms');
    else if(selected.length===1&&selected[0]==='other')labels.push('unlisted forms');
    else labels.push(selected.length?selected.length+' classification groups':'no classification groups');
  }
  return labels;
}
function updateFilterSummary(){
  const mode=$('mode').value,host=mode==='host',limits=searchLimits(mode),advanced=advancedFilterLabels();
  setText('advancedSummary',advanced.length?advanced.join(' · '):'None active');
  const scope=host?['Order from the graph6 query','size ratio not applied']:[
    $('limitOrder').checked?'H order '+limits.min+'–'+limits.max:'All published orders',
    $('limitOccupancy').checked?'size ratio ≥ '+limits.ratio:'no size ratio restriction'];
  scope.push(...(advanced.length?advanced:['all graph types']));
  setText('filterSummary',scope.join(' · '));
}
function syncLimitControls(){
  const host=$('mode').value==='host',order= !host&&$('limitOrder').checked,occupancy=!host&&$('limitOccupancy').checked;
  $('limitOrder').disabled=host;$('limitOccupancy').disabled=host;
  $('min').disabled=!order;$('max').disabled=!order;$('ratio').disabled=!occupancy;
  $('allOrders').disabled=!catalogueReady||!order;
  setText('orderFilterNote',host?'Order is determined by the query graph.':order?'Only witnesses in this range.':'All published orders');
  setText('occupancyFilterNote',host?'Not used when looking up graph H.':occupancy?'Theorem 1.2 uses |G| ≥ |H|/2.':'No minimum size ratio restriction');
  updateFilterSummary();
}
function updateQueryRangeHint(){
  const hint=$('queryRangeHint');
  try{
    const Q=decode($('query').value),n=Q.length;
    if($('mode').value==='host'){hint.textContent=availableOrders.includes(n)?'The search looks for isomorphic EPPA witnesses H of order '+n+'.':'Order '+n+' has not yet been published.';return;}
    const {min:lo,max:hi,ratio}=searchLimits();
    if(!Number.isInteger(lo)||!Number.isInteger(hi)||lo<1||hi>catalogueLimit||lo>hi){hint.textContent='Choose a valid witness-order range.';return;}
    const allowed=[];
    for(const k of availableOrders)if(lo<=k&&k<=hi&&k>=n&&occupancyMinimum(ratio,k)<=n)allowed.push(k);
    hint.textContent=allowed.length?
      'Query has '+n+' vertices. Eligible witness orders: '+orderRanges(allowed)+'. Changes update graph6 above.':
      'No published witness order meets the query size and enabled limits. Adjust the limits.';
  }catch(e){hint.textContent='Enter or draw a valid graph, and check any enabled size ratio limit.';}
}
const queryEditor=mountGraphEditor({query:$('query'),onChange:updateQueryRangeHint});
for(const id of ['min','max','ratio'])$(id).addEventListener('input',()=>{updateFilterSummary();updateQueryRangeHint();});
for(const id of ['limitOrder','limitOccupancy'])$(id).addEventListener('change',()=>{syncLimitControls();updateQueryRangeHint();});
$('advancedFilters').addEventListener('change',updateFilterSummary);
function modeChanged(){
  const mode=$('mode').value;$('queryLabel').hidden=mode==='occupancy';
  queryEditor.setMode(mode);syncLimitControls();updateQueryRangeHint();
  setText('searchHint',mode==='extension'?'Find EPPA witnesses H for induced copies of G. The size ratio refers to the query G.':mode==='host'?'Find the particular graph H, including isomorphic relabellings. Its order is read from graph6.':'Browse all available witnesses H, with their inclusion-maximal induced subgraphs G.');
}
async function loadCompactPage(epoch=compactEpoch){
  const session=compactSession,page=state.page,token=++compactPageEpoch;
  compactPageReady=false;state.results=[];renderedPage=-1;renderResults();
  try{
    const rows=await session.page(page*pageSize,pageSize);
    if(epoch!==compactEpoch||token!==compactPageEpoch||session!==compactSession||page!==state.page)return;
    state.results=rows;compactPageReady=true;renderResults();
    if(rows.length&&!state.active)openResult(rows[0]);
  }catch(e){if(epoch===compactEpoch&&token===compactPageEpoch){msg('Could not load compact results: '+e.message);showSearchMeter('error');}}
}
async function runCompactSearch(d){
  const epoch=compactEpoch,controller=compactController=new AbortController();
  try{
    const session=await compactBrowse(compactRegistry,d,p=>{
      if(epoch!==compactEpoch)return;
      compactPending=p.matches;showSearchMeter('running',p);
      msg('Indexed search · order '+p.n+' · '+p.matches.toLocaleString()+' matches');
    },controller.signal);
    if(epoch!==compactEpoch)return;
    if(session.checked!==searchMeter.total)throw Error('Compact search coverage mismatch');
    compactSession=session;compactPending=0;
    const {counts,missingOrders,checked,total}=session;
    await loadCompactPage(epoch);
    if(epoch!==compactEpoch)return;
    if(!compactPageReady)throw Error('Initial compact page failed');
    showSearchMeter('complete',{checked,missingOrders});
    msg(total.toLocaleString()+' matches · '+counts.negative.toLocaleString()+' nonmatches · '+counts.unknown.toLocaleString()+' unresolved'+(counts.excluded?' · '+counts.excluded+' excluded':'')+(missingOrders.length?' · not computed: '+orderRanges(missingOrders):'')+' · indexed search');
    $('stop').disabled=true;
  }catch(e){
    if(epoch!==compactEpoch)return;
    compactPending=0;showSearchMeter('error');msg('Indexed search interrupted: '+e.message);$('stop').disabled=true;
  }
}
function runSearch(e,historyMode='push'){
  e?.preventDefault();
  if(!catalogueReady){msg('Catalogue is loading.');return;}
  if(searchWorker)showSearchMeter('stopped');stop(searchWorker);searchWorker=null;clearCompact();$('stop').disabled=true;
  const mode=$('mode').value;
  let {min,max,ratio}=searchLimits(mode),query=$('query').value.trim(),queryOrder=0;
  try{
    if(mode!=='occupancy'){const Q=decode(query);query=encode(Q);queryOrder=Q.length;if(mode==='host')min=max=Q.length;}
    else query='';
    if(!Number.isInteger(min)||!Number.isInteger(max)||min<1||max>MAX_CATALOGUE_ORDER||min>max||(mode!=='host'&&max>catalogueLimit))throw Error('Enter a valid order range between 1 and '+catalogueLimit+'.');
    occupancyMinimum(ratio,1);
    if(!$('primitive').checked&&!$('imprimitive').checked)throw Error('Select primitive or imprimitive witnesses (or both).');
    if(!CLASSIFICATION_GROUPS.some(k=>$('class-'+k).checked))throw Error('Select at least one classification group.');
  }catch(e){msg(e.message);return;}
  const filters={classification:CLASSIFICATION_GROUPS.filter(k=>$('class-'+k).checked),connected:$('connected').checked,coconnected:$('coconnected').checked,primitive:$('primitive').checked,imprimitive:$('imprimitive').checked,nonhomogeneous:$('nonhomogeneous').checked,coherence:$('coherentOnly').checked?'yes':$('noncoherentOnly').checked?'no':'all'};
  const url=buildSearchURL(location.href,{mode,query,
    vertices:mode==='host'&&pendingLink?.host===query?pendingLink.selected:null,
    order:mode!=='host'&&$('limitOrder').checked?[min,max]:null,
    occupancy:mode!=='host'&&$('limitOccupancy').checked?ratio.trim():null,...filters,rendering});
  if(url.href!==location.href){
    if(historyMode==='replace')history.replaceState(null,'',url);
    else history.pushState(null,'',url);
  }
  submittedSearchURL=new URL(url);submittedSearchURL.hash='';
  $('copySearchLink').disabled=false;
  setText('searchLinkNote','The address bar contains the last submitted search and drawing preferences. Share it with a colleague.');
  stop(variantWorker);stop(rankWorker);stop(checkWorker);clearTimeout(rankTimer);clearTimeout(checkTimer);++loadGeneration;
  variantWorker=rankWorker=checkWorker=null;state.active=null;drag=null;++obstacleToken;
  $('detail').hidden=true;$('emptyState').hidden=false;
  state.results=[];state.page=0;renderedPage=-1;renderResults();$('stop').disabled=false;msg('Searching catalogue…');
  const total=availableOrders.filter(n=>n>=min&&n<=max&&(!queryOrder||(mode==='host'?n===queryOrder:n>=queryOrder))).reduce((sum,n)=>sum+(catalogueHosts[n]||0),0);
  searchMeter={checked:0,total,mode,n:null,exact:false};showSearchMeter('running');
  const request={type:'search',base,analysisBase,caseBase,mode,min,max,availableOrders,shards:browserShards,packed,ratio,query,compactRegistry:compactRegistry?{url:String(compactRegistry.url),orders:compactRegistry.orders}:null,...filters};
  if(canBrowseCompact(compactRegistry,request)){runCompactSearch(request);return;}
  const w=searchWorker=worker();
  w.onmessage=({data:d})=>{
    if(w!==searchWorker)return;
    if(d.type==='loading'){showSearchMeter('running',d);msg('Loading order '+d.n+'…');}
    else if(d.type==='batch'){
      for(const row of d.rows)state.results.push(row);if(d.rows.length)renderResults();showSearchMeter('running',d);
      msg('Order '+d.n+(d.part<d.total?' · batch '+d.part+'/'+d.total:' · checking')+' · '+d.matches.toLocaleString()+' matches · '+d.unknown.toLocaleString()+' unresolved');
      if(state.results.length&&!state.active)openResult(state.results[0]);
    }else if(d.type==='done'){
      if(!d.exact&&d.checked!==searchMeter.total){showSearchMeter('error',d);msg('Catalogue coverage mismatch: expected '+searchMeter.total+' entries, checked '+d.checked+'. Results are partial.');$('stop').disabled=true;stop(w);searchWorker=null;return;}
      showSearchMeter('complete',d);
      msg(d.matches.toLocaleString()+' matches · '+d.negative.toLocaleString()+' nonmatches · '+d.unknown.toLocaleString()+' unresolved'+(d.excluded?' · '+d.excluded+' excluded':'')+(d.missingOrders?.length?' · not computed: '+orderRanges(d.missingOrders):''));
      $('stop').disabled=true;if(state.results.length&&!state.results.some(r=>r.record.host_graph6===state.active?.record.host_graph6))openResult(state.results[0]);
      if(!state.results.length){$('detail').hidden=true;$('emptyState').hidden=false;state.active=null;}
      stop(w);searchWorker=null;
    }else if(d.type==='error'){showSearchMeter('error',d);msg(d.message);$('stop').disabled=true;stop(w);searchWorker=null;}
  };
  w.onerror=()=>{if(w!==searchWorker)return;showSearchMeter('error');msg('Search worker failed. Check the catalogue files.');$('stop').disabled=true;stop(w);searchWorker=null;};
  w.postMessage(request);
}
function listCases(id,title,cases,note){
  const p=$(id);p.replaceChildren();const h=document.createElement('strong');h.textContent=title;p.append(h);
  if(cases?.length){const u=document.createElement('ul');for(const c of cases){const l=document.createElement('li'),a=document.createElement('a'),m=c.match(/Case\s+([1-4])(?:\(([a-k])\))?/);a.href='classification.html'+(m?'#case-'+m[1]+(m[2]||''):'');a.textContent=c;l.append(a);u.append(l);}p.append(u);}
  if(note){const t=document.createElement('div');t.textContent=note;p.append(t);}
}
function pairAnnotation(){
  if(!state.annotations)return null;
  const rep=state.repIndex>=0?state.active.matches[state.repIndex]?.selected_vertices:state.checkedMaximal;
  if(!rep)return null;
  return state.annotations.pairs?.[rep.slice().sort((a,b)=>a-b).join(',')]||null;
}
function showCases(){
  const {record:r}=state.active;
  if(state.annotationState==='loading')listCases('hostCases','Paper classification',[],'Loading case annotations…');
  else if(state.annotationState==='missing')listCases('hostCases','Paper classification',[],'Case sidecar unavailable; not checked.');
  else if(state.annotations?.status!=='complete')listCases('hostCases','Paper classification',state.annotations?.outer_cases||[],'Classification incomplete: '+(state.annotations?.error||'unknown'));
  else listCases('hostCases','Form of H in Theorem 1.2',state.annotations.outer_cases,state.annotations.outer_cases.length?'The form of H matches; the pair (G, H) is checked separately.':'H does not have a listed form.');
  if(state.selected.length*2<r.order){listCases('pairCases','Selected pair',[],'Outside the half-size hypothesis of Theorem 1.2.');return;}
  if(!state.known){listCases('pairCases','Selected pair',[],'Verify ordinary EPPA for this embedding first.');return;}
  const a=pairAnnotation();
  if(!a){listCases('pairCases','Selected pair',[],'Pair annotation unavailable or not checked.');return;}
  const rep=state.repIndex>=0?state.active.matches[state.repIndex]?.selected_vertices:state.checkedMaximal;
  const inherited=state.selected.length<rep.length;
  const labels=inherited?a.cases.filter(s=>/Case (1|2):|Case 4\([hik]\):/.test(s)):a.cases;
  listCases('pairCases','Theorem 1.2 — selected pair',labels,labels.length?(inherited?'Inherited from the classified maximal induced subgraph G.':'Exact Python classifier annotation for this orbit.'):'No matching case recorded; check the classification.');
}
async function loadCases(r,token){
  state.annotations=null;state.annotationState='loading';showCases();
  try{
    let annotation;
    if(Object.hasOwn(state.active,'compactAnnotation'))annotation=state.active.compactAnnotation;
    else{if(!caseCache.has(r.order))caseCache.set(r.order,await readDataJSON(caseBase+'/cases'+pad(r.order)+'.json',packed));annotation=caseCache.get(r.order)[r.host_graph6];}
    if(token!==loadGeneration)return;
    state.annotations=annotation||{status:'complete',outer_cases:[],pairs:{}};
    state.annotationState='ready';showCases();scheduleCheck();
  }catch{if(token!==loadGeneration)return;state.annotationState='missing';showCases();}
}
function openResult(item){
  const link=pendingLink;pendingLink=null;
  open(item,link&&link.host===item.record.host_graph6?link.selected:null);
  if(link&&link.host!==item.record.host_graph6&&link.selected)
    setText('rankingStatus','Shared vertex labels require an exact catalogue graph6; the isomorphic witness uses different labels.');
}
async function sidecar(cache,kind,n,shard=''){
  const key=kind+pad(n)+(shard?'-'+shard:'');
  if(cache.has(key))return cache.get(key);
  const data=await readDataJSON(analysisBase+'/'+key+'.json',packed);
  if(cache.size>=4)cache.delete(cache.keys().next().value);
  cache.set(key,data);return data;
}
async function loadHostFacts(record,token){
  setText('hostFacts','Loading properties of H…');
  try{
    const meta=state.active?.compactFacts??(await sidecar(filterCache,'filters',record.order))[record.host_graph6];
    if(token!==loadGeneration)return;
    if(!meta)throw Error('Missing witness properties');
    setText('hostFacts',[meta.connected?'Connected':'Disconnected',meta.coconnected?'connected complement':'disconnected complement',meta.primitive?'primitive':'imprimitive',meta.homogeneous?'homogeneous':'nonhomogeneous'].join(' · '));
    if(!state.blockError&&meta.primitive!==(state.blockSystems.length===0)){state.blockError='Catalogue primitivity disagrees with computed block systems.';updateBlockControls();renderGraph();renderObstacle();}
    if(meta.obstacle_count===null){setText('obstacleCount','Not published for this order');$('jumpObstacles').textContent='EPPA obstacles (not published)';}
    else{setText('obstacleCount',meta.obstacle_count+' minimal orbit'+(meta.obstacle_count===1?'':'s'));$('jumpObstacles').textContent='Obstacles ('+meta.obstacle_count+')';}
  }catch(e){if(token===loadGeneration)setText('hostFacts','Witness properties unavailable.');}
}
async function loadObstacles(){
  if(!state.active||!$('obstaclesPanel').open)return;
  const token=++obstacleToken,r=state.active.record;
  $('obstacleDetail').hidden=true;setText('obstaclesStatus','Loading exact minimal obstacle orbits…');
  try{
    const meta=state.active?.compactFacts??(await sidecar(filterCache,'filters',r.order))[r.host_graph6];
    if(meta?.obstacle_count===null)throw Error('Minimal-obstacle analysis is not yet published for this order. The ordinary EPPA census is complete.');
    if(!meta||!meta.obstacle_shard)throw Error('Missing obstacle shard');
    const data=(await sidecar(obstacleCache,'obstacles',r.order,meta.obstacle_shard))[r.host_graph6];
    if(token!==obstacleToken||state.active?.record.host_graph6!==r.host_graph6)return;
    if(!Array.isArray(data))throw Error('Obstacle data unavailable for this witness');
    hostObstacles=data;
    if(!data.length){setText('obstaclesStatus','No EPPA obstacles: H is homogeneous.');return;}
    const strict=data.filter(o=>o.strict).length;setText('obstaclesStatus',data.length+' minimal obstacle orbit'+(data.length===1?'':'s')+' · '+strict+' strict · '+(data.length-strict)+' embedding-sensitive.');
    const select=$('obstacleOrbit');select.replaceChildren();
    data.forEach((o,i)=>select.append(option('#'+(i+1)+' · '+o.selected_vertices.length+' vertices · '+(o.strict?'strict forbidden':'embedding-sensitive'),String(i))));
    select.value='0';$('obstacleInHost').checked=false;$('obstaclePositive').checked=false;
    $('obstacleDetail').hidden=false;renderObstacle();
  }catch(e){if(token===obstacleToken)setText('obstaclesStatus',e.message);}
}
function renderObstacle(){
  if(!state.active||!$('obstaclesPanel').open||$('obstacleDetail').hidden)return;
  const o=hostObstacles[Number($('obstacleOrbit').value)];if(!o)return;
  const inside=!o.strict||$('obstacleInHost').checked;
  $('obstacleInHost').disabled=!o.strict;
  if(!o.strict)$('obstacleInHost').checked=true;
  const positive=$('obstaclePositive').checked&&Array.isArray(o.positive_vertices);
  const inHost=inside||positive;
  const A=inHost?state.A:decode(o.canonical_graph6||o.subgraph_graph6),P=inHost?state.P:graphLayout(A,'auto',{template:paperLayouts.lookup(encode(A),A,null,true)?.coords||namedGraphs.recognize(A)?.coords}).points;
  $('obstaclePositiveLabel').hidden=!Array.isArray(o.positive_vertices);
  const S=new Set(positive?o.positive_vertices:inHost?o.selected_vertices:vertices(A)),svg=$('obstacleDrawing');
  const edgeColor=positive?'#176b61':'#a63336',fillColor=positive?'#18806e':'#c64d50',strokeColor=positive?'#0d4c45':'#8b2229';
  svg.replaceChildren();
  const E=edgeList(A),routes=routedEdges(P,E,A.length>20?4.3:5.6,!!(inHost&&drag?.moved));
  for(const red of [false,true])for(const curved of [false,true])for(const r of routes){
    if((S.has(r.u)&&S.has(r.v))!==red||r.curved!==curved)continue;
    drawEdge(svg,P,r,{stroke:red?edgeColor:'#c2cecc','stroke-width':red?2:0.85,'stroke-linecap':'round','data-highlighted':String(red)});
  }
  if(inHost)drawBlockOverlay(svg,P,currentBlocks(),A.length>20?4.3:5.6);
  for(const red of [false,true])for(const i of vertices(A)){
    if(S.has(i)!==red)continue;
    const p=P[i];
    svg.append(elem('circle',{cx:p.x,cy:p.y,r:A.length>20?4.3:5.6,fill:red?fillColor:'#e1e9e7',stroke:red?strokeColor:'#879e9a','stroke-width':1.2,'data-highlighted':String(red)}));
    const t=elem('text',{x:p.x+7,y:p.y-6,fill:red?strokeColor:'#71837f','font-size':8});t.textContent=i;svg.append(t);
  }
  setText('obstacleCode',o.subgraph_graph6);graphReference('obstacleName','obstacleHog',namedGraphs.recognize(decode(o.subgraph_graph6)),o.subgraph_graph6);
  setText('obstacleDescription',(o.strict?'Strict forbidden type: H is not an EPPA witness for any induced copy.':'Embedding-sensitive: H fails to witness this copy, but witnesses an isomorphic copy.')+' Minimal failing vertices: '+o.selected_vertices.join(', ')+'.'+(o.partial_automorphism?' Nonextendible partial automorphism: '+o.partial_automorphism.map(([u,v])=>u+' → '+v).join(', ')+'.':'')+(o.positive_vertices?' Positive copy in H: '+o.positive_vertices.join(', ')+'.':''));
}
$('obstaclesPanel').addEventListener('toggle',()=>{if($('obstaclesPanel').open)loadObstacles();});
$('jumpObstacles').onclick=()=>{if(!$('obstaclesPanel').open)$('obstaclesPanel').open=true;$('obstaclesPanel').scrollIntoView({behavior:'smooth',block:'start'});};
$('obstacleOrbit').onchange=()=>{$('obstacleInHost').checked=false;$('obstaclePositive').checked=false;renderObstacle();};
$('obstacleInHost').onchange=renderObstacle;
$('obstaclePositive').onchange=renderObstacle;
$('obstacleQuery').onclick=()=>{
  const o=hostObstacles[Number($('obstacleOrbit').value)];if(!o)return;
  const A=decode(o.subgraph_graph6);$('query').value=encode(A);$('mode').value='extension';modeChanged();queryEditor.load(A);$('toggleEditor').scrollIntoView({block:'nearest'});
};
const blockColors=['#336bc5','#ce922a','#9745b4','#258b8c','#b7476c','#697d2a','#db692b','#5d64af','#995a34','#738b9e','#be518e','#008c50'];
function partitionKey(blocks){return blocks.map(b=>b.join(',')).join(';');}
function currentBlocks(){
  if(!$('showBlocks').checked||state.blockError)return null;
  return state.blockSystems[Number($('blockSystem').value)]||null;
}
function updateBlockLegend(){
  const legend=$('blockLegend');legend.replaceChildren();const B=currentBlocks();
  legend.hidden=!B;if(!B)return;
  if(B[0].length===2){
    const span=document.createElement('span');span.className='block-pair-key';span.textContent='Dashed red: paired vertices (not edges)';legend.append(span);
  }else{
    B.forEach((b,i)=>{
      const span=document.createElement('span'),dot=document.createElement('i');
      dot.className='block-swatch';dot.style.backgroundColor=blockColors[i];
      span.append(dot,document.createTextNode('Block '+(i+1)+': '+b.join(', ')));legend.append(span);
    });
    const hint=document.createElement('span');hint.className='muted';hint.textContent='Vertex centres retain selection colours.';legend.append(hint);
  }
}
function updateBlockControls(){
  const enabled=$('showBlocks').checked,systems=state.blockSystems;
  $('blockSystemLabel').hidden=!enabled||!systems.length||!!state.blockError;
  $('blockSystem').disabled=!enabled||!systems.length||!!state.blockError;
  setText('blockStatus',state.blockError?'Block systems unavailable: '+state.blockError:
    systems.length?(systems.length+' nontrivial block system'+(systems.length===1?'':'s')):
    'Primitive: no nontrivial blocks.');
  if(state.blockPreferenceMissing)$('blockStatus').textContent+=' Saved partition unavailable; showing the default.';
  updateBlockLegend();
}
function setupBlocks(record){
  // A stored partition belongs to its exact graph6 labelling, not an ordinal.
  const preferred=rendering.blockHost===record.host_graph6?rendering.blockSystem:null;
  state.blockSystems=[];state.blockError='';
  try{
    state.blockSystems=cachedBlocks(record,state.A);
  }catch(e){state.blockError=e.message;}
  const select=$('blockSystem');select.replaceChildren();
  state.blockSystems.forEach((b,i)=>{
    select.append(option('#'+(i+1)+' · '+b.length+' blocks × '+b[0].length+' vertices',String(i)));
  });
  const same=preferred===null?-1:state.blockSystems.findIndex(b=>partitionKey(b)===preferred);
  if(state.blockSystems.length)select.value=String(same>=0?same:0);
  state.blockPreferenceMissing=preferred!==null&&same<0;
  updateBlockControls();
}
function drawBlockOverlay(svg,P,system,radius){
  if(!system)return;
  if(system[0].length===2){
    for(const [u,v] of system){
      const p=P[u],q=P[v],dx=q.x-p.x,dy=q.y-p.y,len=Math.hypot(dx,dy)||1;
      // A small bow separates the dashed relation from a real edge.
      const bend=7;
      const d='M '+p.x+' '+p.y+' Q '+((p.x+q.x)/2-bend*dy/len)+' '+((p.y+q.y)/2+bend*dx/len)+' '+q.x+' '+q.y;
      const path=elem('path',{d,fill:'none',stroke:'#bd3138','stroke-width':1.5,'stroke-dasharray':'4 3','stroke-linecap':'round','pointer-events':'none','data-block-pair':u+','+v});
      const t=elem('title');t.textContent='Block: '+u+', '+v+' (not an edge)';path.append(t);svg.append(path);
    }
  }else{
    system.forEach((b,i)=>b.forEach(v=>{
      const p=P[v],c=elem('circle',{cx:p.x,cy:p.y,r:radius+3.3,fill:blockColors[i],stroke:'#fff','stroke-width':.65,'pointer-events':'none','data-block-ring':i+1});
      svg.append(c);
    }));
  }
}
$('showBlocks').onchange=()=>{rendering.blocks=$('showBlocks').checked;syncRenderingURL();updateBlockControls();if(state.active){renderGraph();renderObstacle();}};
$('blockSystem').onchange=()=>{if(!state.active)return;const system=state.blockSystems[Number($('blockSystem').value)];if(system){rendering.blockHost=state.active.record.host_graph6;rendering.blockSystem=partitionKey(system);state.blockPreferenceMissing=false;syncRenderingURL();}updateBlockControls();if($('layout').value==='blocks'){applyGraphLayout();renderSelection();rankVariants(true);}else{renderGraph();renderObstacle();}};

function open(item,selected=null){
  const token=++loadGeneration;++obstacleToken;hostObstacles=[];$('jumpObstacles').textContent='EPPA obstacles';$('obstacleDetail').hidden=true;setText('obstacleCount','');setText('obstaclesStatus','');stop(variantWorker);stop(rankWorker);stop(checkWorker);clearTimeout(rankTimer);clearTimeout(checkTimer);
  state.active=item;const r=item.record;state.A=decode(r.host_graph6);state.nameInfo=hostName(r.host_graph6,state.A);state.P=[];state.goodness=vertices(state.A).map(()=>1);state.selected=[];state.known=false;state.checkedMaximal=null;state.repIndex=-1;state.manual=false;state.variants=[];state.ranked=[];
  $('detail').hidden=false;$('emptyState').hidden=true;$('edit').checked=false;drag=null;setupBlocks(r);applyGraphLayout(selected);
  $('detailPanel').scrollTop=0;
  const counts=r.order+' vertices · '+(r.edges??edgeList(state.A).length)+' edges';
  setText('hostTitle',state.nameInfo?.name||counts);$('hostNameMeta').hidden=!state.nameInfo;setText('hostNameMeta',counts+(state.nameInfo?.aliases?.length?' · Also: '+state.nameInfo.aliases.join('; '):''));
  graphReference(null,'hostHog',state.nameInfo,r.host_graph6);
  setText('hostCode',r.host_graph6);loadHostFacts(r,token);if($('obstaclesPanel').open)loadObstacles();setText('hostKind',r.status==='complete'?'EPPA WITNESS H · COMPLETE':'EPPA WITNESS H · '+r.status.toUpperCase());
  $('complement').disabled=!r.complement_graph6||r.complement_graph6===r.host_graph6;
  $('orbit').replaceChildren();
  const query=item.matches.some(w=>w.query_embedding);$('showQueryLabel').hidden=!query;$('showQuery').checked=query&&rendering.highlightQuery;
  if(item.matches.length>1)$('orbit').append(option('All matching orbits','all'));
  item.matches.forEach((w,i)=>$('orbit').append(option('#'+(i+1)+' · '+w.selected_vertices.length+' vertices',String(i))));
  $('orbit').disabled=!item.matches.length;if(item.matches.length)$('orbit').value='0';
  $('weightVertex').replaceChildren(...vertices(state.A).map(i=>option('Vertex '+i,String(i))));$('weight').value=1;
  renderResults();
  if(selected!==null){
    state.manual=true;$('edit').checked=true;state.selected=selected.slice();
    const match=item.matches.findIndex(w=>selected.every(v=>w.selected_vertices.includes(v)));
    if(match>=0){state.known=true;state.repIndex=match;$('orbit').value=String(match);}
    state.annotations=null;state.annotationState='loading';renderSelection();
    setText('rankingStatus','Shared labelled selection. Choose an orbit of G to resume ranked navigation.');
    scheduleCheck();loadCases(r,token);
  }else{loadCases(r,token);startVariants();}
}
function startVariants(){
  if(!state.active)return;
  stop(variantWorker);stop(rankWorker);stop(checkWorker);clearTimeout(rankTimer);
  state.manual=false;$('edit').checked=false;state.variants=[];state.ranked=[];state.orbitTruncated=false;state.rankTruncated=false;
  const r=state.active.record,ws=state.active.matches,indices=$('orbit').value==='all'?ws.map((_,i)=>i):[Number($('orbit').value)].filter(i=>ws[i]);
  if(!indices.length){state.selected=[];state.repIndex=-1;state.known=false;renderSelection();setText('rankingStatus','No saved maximal induced subgraphs G for this witness.');return;}
  const first=ws[indices[0]];
  state.ranked=[{vertices:first.selected_vertices,query:first.query_embedding||[],orbit:indices[0]}];state.variant=0;applyVariant(0);
  setText('rankingStatus','Expanding ambient automorphism orbits…');
  const w=variantWorker=worker();
  w.onmessage=({data:d})=>{
    if(w!==variantWorker)return;
    if(d.type==='variants'){
      state.variants=d.variants.map(v=>({...v,orbit:indices[v.orbit]}));state.orbitTruncated=d.truncated;stop(w);variantWorker=null;rankVariants(true);
    }else if(d.type==='error'){setText('rankingStatus',d.message);stop(w);variantWorker=null;}
  };
  w.postMessage({type:'variants',witnesses:indices.map(i=>ws[i]),generators:r.generators||[],n:r.order,cap:2500});
}
function same(a,b){return a.length===b.length&&a.every((x,i)=>x===b[i]);}
function rankVariants(reset=false){
  if(!state.active||state.manual||!state.variants.length)return;
  stop(rankWorker);const current=state.ranked[state.variant],w=rankWorker=worker();setText('rankingStatus','Ranking drawings with the original EPPA score…');
  w.onmessage=({data:d})=>{
    if(w!==rankWorker||state.manual)return;
    if(d.type==='rank'){
      state.ranked=d.variants;state.rankTruncated=d.truncated;
      let i=reset||!current?-1:state.ranked.findIndex(v=>v.orbit===current.orbit&&same(v.vertices,current.vertices)&&same(v.query,current.query));
      if(state.ranked.length)applyVariant(Math.max(0,i),true);
      const limited=state.orbitTruncated||state.rankTruncated;
      setText('rankingStatus',state.ranked.length+' ranked choices'+(limited?' (bounded sample; orbit/ranking limit reached).':'. All generated choices ranked.')+($('showQuery').checked?' One query copy per maximal representative is transported.':''));
      stop(w);rankWorker=null;
    }else if(d.type==='error'){setText('rankingStatus',d.message);stop(w);rankWorker=null;}
  };
  w.postMessage({type:'rank',host:state.active.record.host_graph6,variants:state.variants,showQuery:$('showQuery').checked,coords:state.P,goodness:state.goodness});
}
function applyVariant(i,preserve=false){
  if(!state.ranked.length)return;const v=state.ranked[(i+state.ranked.length)%state.ranked.length];
  state.variant=(i+state.ranked.length)%state.ranked.length;
  const S=($('showQuery').checked&&v.query.length?v.query:v.vertices).slice().sort((a,b)=>a-b);
  const unchanged=state.known&&!state.manual&&state.repIndex===v.orbit&&same(S,state.selected);
  state.selected=S;state.known=true;state.repIndex=v.orbit;state.checkedMaximal=null;state.manual=false;$('edit').checked=false;
  renderSelection();if(!unchanged||!preserve)scheduleCheck();
}
function renderGraph(){
  const svg=$('drawing');svg.replaceChildren();const S=new Set(state.selected);
  const E=edgeList(state.A),routes=routedEdges(state.P,E,state.A.length>20?4.3:5.6,!!drag?.moved);
  for(const sel of [false,true])for(const curved of [false,true])for(const r of routes){
    if((S.has(r.u)&&S.has(r.v))!==sel||r.curved!==curved)continue;
    drawEdge(svg,state.P,r,{stroke:sel?'#176b61':'#c2cecc','stroke-width':sel?1.9:.9,'stroke-linecap':'round','data-highlighted':String(sel)});
  }
  drawBlockOverlay(svg,state.P,currentBlocks(),state.A.length>20?4.3:5.6);
  for(const sel of [false,true])for(const i of vertices(state.A)){
    if(S.has(i)!==sel)continue;
    const p=state.P[i],c=elem('circle',{cx:p.x,cy:p.y,r:state.A.length>20?4.3:5.6,fill:sel?'#18806e':'#e1e9e7',stroke:sel?'#0d4c45':'#879e9a','stroke-width':1.3,'data-v':i,'data-highlighted':String(sel),tabindex:0,role:'button','aria-label':'Vertex '+i+(sel?', selected':'')});
    const title=elem('title');title.textContent='Vertex '+i+' · weight '+state.goodness[i];const B=currentBlocks();if(B)title.textContent+=' · block '+(B.findIndex(b=>b.includes(i))+1);c.append(title);svg.append(c);
    const t=elem('text',{x:p.x+7,y:p.y-6,fill:sel?'#14584e':'#71837f','font-size':8,'pointer-events':'none'});t.textContent=i;svg.append(t);
  }
}
function renderSelection(){
  if(!state.active)return;
  renderGraph();renderObstacle();const S=state.selected,r=state.active.record;
  setText('size',S.length+' / '+r.order+' ('+(100*S.length/r.order).toFixed(1)+'%)');
  $('useSelectionQuery').disabled=!S.length;
  const sub=S.length?induced(state.A,S):null,code=sub?encode(sub):'—';setText('subCode',code);graphReference('subName','subHog',sub?namedGraphs.recognize(sub):null,code);setText('selectedVertices','Vertices: '+(S.length?S.join(', '):'none'));
  const v=state.ranked[state.variant],sc=S.length?score(state.A,S,state.P,state.goodness).toFixed(2):'—';
  setText('variantCount',state.manual?'Custom selection · score '+sc:state.ranked.length?(state.variant+1)+' / '+state.ranked.length+' · score '+sc:'—');
  $('prevVariant').disabled=state.ranked.length<2;$('nextVariant').disabled=state.ranked.length<2;
  status('ordinary',state.known?'yes':'unknown');showCases();
}
function keyForCheck(){const r=state.active.record;return r.host_graph6+'|'+state.selected.join(',');}
function scheduleCheck(){
  stop(checkWorker);checkWorker=null;clearTimeout(checkTimer);status('coherence','checking');setText('coherenceReason','Checking coherent extension…');
  checkTimer=setTimeout(()=>check(false),120);
}
function check(long=false){
  if(!state.active)return;clearTimeout(checkTimer);stop(checkWorker);checkWorker=null;
  if(!state.selected.length){status('ordinary','unknown');status('coherence','unknown');setText('coherenceReason','Select a nonempty induced graph.');return;}
  const key=keyForCheck(),cached=coherenceCache.get(key);
  if(!long&&cached){state.known=cached.ordinary.status==='yes';if(cached.ordinary.maximal)state.checkedMaximal=cached.ordinary.maximal;showCases();status('ordinary',cached.ordinary.status);status('coherence',cached.coherence.status);setText('coherenceReason',cached.coherence.reason+(cached.coherence.obstruction_vertices?' Obstruction vertices: '+cached.coherence.obstruction_vertices.join(', '):''));return;}
  const cert=state.known?pairAnnotation()?.coherent_certificate:null;
  const w=checkWorker=worker();status('ordinary',state.known?'yes':'checking');status('coherence','checking');setText('coherenceReason','Checking restrictions to induced subgraphs…');let ordinary={status:'unknown'};
  w.onmessage=({data:d})=>{
    if(w!==checkWorker)return;
    if(d.type==='ordinary'){
      ordinary=d.result;state.known=ordinary.status==='yes';if(ordinary.maximal)state.checkedMaximal=ordinary.maximal;
      status('ordinary',ordinary.status);showCases();
    }else if(d.type==='coherence'){
      const result=d.result,derived=state.known?pairAnnotation()?.coherent_certificate:null;
      // If the custom selection was just certified inside a canonical cover
      // orbit, the same constructive section restricts to it.
      const final=derived?{status:'yes',reason:derived}:result;
      status('coherence',final.status);setText('coherenceReason',final.reason+(final.obstruction_vertices?' Obstruction vertices: '+final.obstruction_vertices.join(', '):'')+(final.tested?' Checked '+final.tested+' subset orbits.':''));
      if(final.status!=='unknown')coherenceCache.set(key,{ordinary,coherence:final});
      stop(w);checkWorker=null;
    }else if(d.type==='error'){status('coherence','unknown');setText('coherenceReason',d.message);stop(w);checkWorker=null;}
  };
  w.postMessage({type:'check',record:state.active.record,selected:state.selected,known:state.known,certificate:cert,long});
}
let drag=null,dragFrame=0;
function paintDrag(){dragFrame=0;if(!drag||!state.active)return;renderGraph();renderObstacle();}
$('drawing').addEventListener('pointerdown',e=>{
  const node=e.target.closest('circle[data-v]');if(!node||!state.active)return;
  e.preventDefault();const i=Number(node.dataset.v);drag={i,startX:e.clientX,startY:e.clientY,moved:false,pointer:e.pointerId};$('drawing').setPointerCapture(e.pointerId);$('weightVertex').value=i;$('weight').value=state.goodness[i];
});
$('drawing').addEventListener('pointermove',e=>{
  if(!drag||drag.pointer!==e.pointerId)return;
  if(Math.hypot(e.clientX-drag.startX,e.clientY-drag.startY)>2)drag.moved=true;if(!drag.moved)return;
  const pt=$('drawing').createSVGPoint();pt.x=e.clientX;pt.y=e.clientY;const p=pt.matrixTransform($('drawing').getScreenCTM().inverse());
  state.P[drag.i]={x:Math.max(8,Math.min(312,p.x)),y:Math.max(8,Math.min(252,p.y))};if(!dragFrame)dragFrame=requestAnimationFrame(paintDrag);
});
function finishDrag(e){
  if(!drag||drag.pointer!==e.pointerId)return;const d=drag;drag=null;if(dragFrame){cancelAnimationFrame(dragFrame);dragFrame=0;}
  if(!d.moved&&$('edit').checked){toggle(d.i);return;}
  if(d.moved){setText('layoutNote','Manually adjusted');$('layoutNote').title='';renderSelection();clearTimeout(rankTimer);rankTimer=setTimeout(()=>rankVariants(true),150);}
}
$('drawing').addEventListener('pointerup',finishDrag);$('drawing').addEventListener('pointercancel',()=>{drag=null;if(dragFrame){cancelAnimationFrame(dragFrame);dragFrame=0;renderGraph();renderObstacle();}});
$('drawing').addEventListener('keydown',e=>{const i=e.target.dataset?.v;if(i!==undefined&&$('edit').checked&&(e.key==='Enter'||e.key===' ')){e.preventDefault();toggle(Number(i));}});
function toggle(i){
  stop(checkWorker);stop(rankWorker);clearTimeout(checkTimer);clearTimeout(rankTimer);
  const S=new Set(state.selected);if(S.has(i))S.delete(i);else S.add(i);
  state.selected=[...S].sort((a,b)=>a-b);state.manual=true;state.known=false;state.repIndex=-1;state.checkedMaximal=null;
  renderSelection();status('coherence','unknown');setText('coherenceReason','Custom selection: click Check selection.');
}
function syncRenderingURL(){
  if(!submittedSearchURL)return;
  const url=writeRenderingURL(new URL(location.href),rendering);
  if(url.href!==location.href)history.replaceState(null,'',url);
  submittedSearchURL=new URL(url);submittedSearchURL.hash='';
}
function restoreRendering(preferences){
  rendering={...preferences};
  $('layout').value=rendering.layout;
  $('showBlocks').checked=rendering.blocks;
  $('showQuery').checked=rendering.highlightQuery;
}
function resetForm(){
  $('searchForm').reset();
  $('min').value=String(availableOrders[0]);$('max').value=String(catalogueLimit);
  queryEditor.reset();
  $('advancedFilters').open=false;
}
function restoreSearchURL(){
  let s;
  try{
    s=parseSearchURL(new URLSearchParams(location.search));
    if(s.order&&s.order[1]>catalogueLimit)throw Error('The saved order range exceeds the current catalogue limit ('+catalogueLimit+').');
  }catch(e){
    if(searchWorker)showSearchMeter('stopped');
    stop(searchWorker);searchWorker=null;clearCompact();$('stop').disabled=true;
    pendingLink=null;submittedSearchURL=null;$('copySearchLink').disabled=true;
    resetForm();modeChanged();
    setText('searchLinkNote','Invalid search link. Choose search settings and submit again.');
    msg('Invalid search link: '+e.message);return;
  }
  resetForm();pendingLink=null;restoreRendering(s.rendering);
  $('mode').value=s.mode;$('query').value=s.query;
  if(s.order){$('limitOrder').checked=true;$('min').value=String(s.order[0]);$('max').value=String(s.order[1]);}
  if(s.occupancy!==null){$('limitOccupancy').checked=true;$('ratio').value=s.occupancy;}
  for(const k of ['connected','coconnected','primitive','imprimitive','nonhomogeneous'])$(k).checked=s[k];
  $('coherentOnly').checked=s.coherence==='yes';$('noncoherentOnly').checked=s.coherence==='no';
  for(const k of CLASSIFICATION_GROUPS)$('class-'+k).checked=s.classification.includes(k);
  if(s.mode==='host')pendingLink={host:s.query,selected:s.vertices};
  modeChanged();
  if(s.mode==='extension')queryEditor.load(decode(s.query));
  runSearch(null,'replace');
}
window.addEventListener('popstate',()=>{
  if(catalogueReady&&(!submittedSearchURL||submittedSearchURL.search!==location.search))restoreSearchURL();
});
function hostLink(host,selected=null){
  const A=decode(host),canonical=encode(A);
  if(selected!==null&&(!selected.length||new Set(selected).size!==selected.length||selected.some(v=>!Number.isInteger(v)||v<0||v>=A.length)))throw Error('Invalid shared vertex selection.');
  resetForm();
  pendingLink={host:canonical,selected:selected?.slice().sort((a,b)=>a-b)??null};
  $('mode').value='host';$('query').value=canonical;modeChanged();runSearch();
}
function classificationExample(classes,{primitive=false,ratio='1/2'}={}){
  pendingLink=null;resetForm();
  $('limitOccupancy').checked=true;$('ratio').value=ratio;
  $('imprimitive').checked=!primitive;
  for(const k of CLASSIFICATION_GROUPS)$('class-'+k).checked=classes.includes(k);
  modeChanged();runSearch();
}
const classified=CLASSIFICATION_GROUPS.filter(k=>!['other','unknown'].includes(k));
$('exampleSporadic').onclick=()=>classificationExample(['4']);
$('examplePrimitive').onclick=()=>classificationExample(classified,{primitive:true});
$('exampleClassified').onclick=()=>classificationExample(classified);
$('exampleBeyondHalf').onclick=()=>classificationExample(['other'],{ratio:'1/3'});
$('examplePentagon').onclick=()=>hostLink('DUW');
$('exampleNoncoherent').onclick=()=>hostLink('Ms_??@eTPeHWJOF_?',[0,1,2,8]);
$('exampleCrown').onclick=()=>hostLink('UsaCCA?_C???^|^zNzb|w^^@z{BnwB^w@^{?N~??');
function openGuideFromHash(){
  if(location.hash==='#userGuide')$('userGuide').open=true;
}
window.addEventListener('hashchange',openGuideFromHash);openGuideFromHash();
$('shareSelection').onclick=()=>{
  if(!state.active||!state.selected.length)return;
  const url=new URL(location.href);url.search='';url.hash='';
  url.searchParams.set('host',state.active.record.host_graph6);
  url.searchParams.set('vertices',state.selected.join(','));
  const view={...rendering};
  if(view.blockHost!==state.active.record.host_graph6){view.blockHost=null;view.blockSystem=null;}
  copy(writeRenderingURL(url,view).href,'Copy selection link:');
};
$('coherentOnly').onchange=()=>{if($('coherentOnly').checked)$('noncoherentOnly').checked=false;updateFilterSummary();};
$('noncoherentOnly').onchange=()=>{if($('noncoherentOnly').checked)$('coherentOnly').checked=false;updateFilterSummary();};
$('classAll').onclick=()=>{for(const k of CLASSIFICATION_GROUPS)$('class-'+k).checked=true;updateFilterSummary();};
$('classOtherOnly').onclick=()=>{for(const k of CLASSIFICATION_GROUPS)$('class-'+k).checked=k==='other';updateFilterSummary();};
$('mode').onchange=modeChanged;$('searchForm').onsubmit=e=>{pendingLink=null;runSearch(e);};
$('allOrders').onclick=()=>{$('limitOrder').checked=false;$('min').value=String(availableOrders[0]);$('max').value=String(catalogueLimit);syncLimitControls();updateQueryRangeHint();};
$('resetSearch').onclick=()=>{pendingLink=null;resetForm();modeChanged();runSearch();};
$('copySearchLink').onclick=()=>{if(submittedSearchURL)copy(submittedSearchURL.href,'Copy search link:');};
$('stop').onclick=()=>{stop(searchWorker);searchWorker=null;if(compactController){clearCompact();state.results=[];state.page=0;renderedPage=-1;renderResults();} $('stop').disabled=true;showSearchMeter('stopped');msg('Search stopped; displayed results are partial.');};
$('prevPage').onclick=()=>{if(state.page>0){state.page--;if(compactSession)loadCompactPage();else renderResults();}};
$('nextPage').onclick=()=>{if((state.page+1)*pageSize<resultCount()){state.page++;if(compactSession)loadCompactPage();else renderResults();}};
$('layout').onchange=()=>{rendering.layout=$('layout').value;syncRenderingURL();if(!state.active)return;applyGraphLayout(state.manual?state.selected:null);renderSelection();rankVariants(true);};
$('orbit').onchange=startVariants;$('showQuery').onchange=()=>{rendering.highlightQuery=$('showQuery').checked;syncRenderingURL();if(state.ranked.length&&!state.manual){applyVariant(state.variant);rankVariants(true);}};
$('edit').onchange=()=>{if($('edit').checked){setText('rankingStatus','Click vertices to toggle selection; dragging changes layout.');}};
$('prevVariant').onclick=()=>applyVariant(state.variant-1);$('nextVariant').onclick=()=>applyVariant(state.variant+1);
$('rerank').onclick=()=>{if(state.manual){state.manual=false;$('edit').checked=false;}if(!state.variants.length){startVariants();return;}rankVariants(true);};
$('checkSelection').onclick=()=>check(false);$('longCheck').onclick=()=>check(true);
$('copyHost').onclick=()=>copy($('hostCode').textContent);$('copySub').onclick=()=>copy($('subCode').textContent);
$('useSelectionQuery').onclick=()=>{
  if(!state.active||!state.selected.length)return;
  const A=induced(state.A,state.selected);
  $('query').value=encode(A);$('mode').value='extension';modeChanged();
  queryEditor.load(A);
  $('toggleEditor').scrollIntoView({block:'nearest',behavior:'smooth'});
};
$('weightVertex').onchange=()=>{$('weight').value=state.goodness[Number($('weightVertex').value)]??1;};
$('setWeight').onclick=()=>{const v=Number($('weight').value);if(Number.isFinite(v)&&v>0){state.goodness[Number($('weightVertex').value)]=v;renderSelection();rankVariants(true);}};
$('saveSVG').onclick=()=>{
  if(!state.active)return;const s=$('drawing').cloneNode(true);s.setAttribute('xmlns',ns);s.setAttribute('width','640');s.setAttribute('height','520');download('eppa-'+state.A.length+'.svg',new XMLSerializer().serializeToString(s),'image/svg+xml');
};
$('saveLayout').onclick=()=>{if(state.active)download('eppa-layout.json',JSON.stringify({schema:'eppa-layout-v1',host_graph6:state.active.record.host_graph6,coords:state.P,goodness:state.goodness},null,2),'application/json');};
$('loadLayout').onchange=async e=>{
  try{const file=e.target.files[0];if(!file)return;const d=JSON.parse(await file.text());
    if(d.schema!=='eppa-layout-v1'||d.host_graph6!==state.active.record.host_graph6||d.coords.length!==state.A.length||d.goodness.length!==state.A.length||!d.coords.every(p=>Number.isFinite(p.x)&&Number.isFinite(p.y))||!d.goodness.every(x=>Number.isFinite(x)&&x>0))throw Error('Layout must use the same labelled graph H and valid coordinates/weights.');
    state.P=d.coords;state.goodness=d.goodness;setText('layoutNote','Imported layout');$('layoutNote').title='';renderSelection();rankVariants(true);
  }catch(e){setText('rankingStatus',e.message);}finally{e.target.value='';}
};
$('complement').onclick=async()=>{
  if(!state.active)return;const r=state.active.record,token=loadGeneration;
  try{const compact=compactRegistry?.orders[r.order]?await lookupCompactRecord(compactRegistry,r.order,r.complement_graph6):null;
    const c=compact?.record??await exactRecord(base,r.order,browserShards[r.order],r.complement_graph6,packed);if(token!==loadGeneration||!state.active)return;if(!c)throw Error('Complement entry unavailable.');
    open({record:c,matches:c.witnesses||[],hostLookup:true,...(compact?{compactFacts:compact.facts,compactAnnotation:compact.annotation}:{})});
  }catch(e){setText('rankingStatus',e.message);}
};
modeChanged();renderResults();
try{
  packed=await loadStorage(base);
  try{const names=await readDataJSON(new URL('named-graphs.json',location.href),packed);if(names.schema==='eppa-named-graphs-v1')namedGraphs=new NamedGraphs(names);}catch{}
  try{paperLayouts=new PaperLayouts(await readJSON(new URL('paper-layouts.json',location.href),{cache:'no-cache'}));}catch{}
  const legacy=await readJSON(base+'/index.json',{cache:'no-cache'});
  const meta=await readJSON(analysisBase+'/index.json',{cache:'no-cache'});
  let manifest=legacy,ordinary=[],ns=manifest.orders.map(r=>r.order);
  if(!ns.length||ns.some((n,i)=>!Number.isInteger(n)||n<1||n>MAX_CATALOGUE_ORDER||(i&&n<=ns[i-1]))||
      JSON.stringify(ns)!==JSON.stringify(meta.orders.map(r=>r.order)))throw Error('Inconsistent catalogue order coverage.');
  browserShards=await loadShardIndex(base,legacy);
  try{
    const extra=await loadOrdinaryExtension(location.href,legacy);
    const combined={...legacy,orders:[...legacy.orders,...extra].sort((a,b)=>a.order-b.order)};
    const registry=await loadCompactRegistry(location.href,combined);
    if(extra.some(o=>!registry?.orders[o.order]))throw Error('Missing ordinary compact order');
    // Extra orders have no legacy full-record file. Never advertise them
    // unless the compact registry is consistent with their exact coverage.
    ordinary=extra;manifest=combined;compactRegistry=registry;
  }catch(e){
    console.warn('Compact catalogue not available; using verified legacy search',e.message);
    compactRegistry=null;ordinary=[];manifest=legacy;
  }
  ns=manifest.orders.map(r=>r.order);
  const total=manifest.orders.reduce((a,r)=>a+r.hosts,0),done=manifest.orders.reduce((a,r)=>a+(r.statuses.complete||0),0);
  const both=meta.orders.reduce((a,r)=>a+r.both_connected,0)+ordinary.reduce((a,r)=>a+r.both_connected,0);
  availableOrders=ns;catalogueLimit=ns.at(-1);catalogueHosts=Object.fromEntries(manifest.orders.map(o=>[o.order,o.hosts]));catalogueReady=true;
  const gaps=Array.from({length:catalogueLimit},(_,i)=>i+1).filter(n=>!ns.includes(n));
  $('min').max=String(catalogueLimit);$('max').max=String(catalogueLimit);
  if(!$('limitOrder').checked){$('min').value=String(ns[0]);$('max').value=String(catalogueLimit);}
  syncLimitControls();updateQueryRangeHint();
  setText('coverage',both.toLocaleString()+' connected & co-connected · '+done.toLocaleString()+' / '+total.toLocaleString()+' witnesses total · orders '+orderRanges(ns)+(gaps.length?' · missing '+orderRanges(gaps):'')+(ordinary.length?' · classification and obstacles not published for '+orderRanges(ordinary.map(o=>o.order)):''));
  try{
    const meta=await readJSON(new URL('site-meta.json',location.href));
    setText('snapshot','Catalogue snapshot: '+meta.catalogue_commit.slice(0,12)+'.');
  }catch{}
  restoreSearchURL();
}catch(e){setText('coverage','Catalogue unavailable');msg('Open the published site or serve a release archive via HTTP. '+e.message);}
