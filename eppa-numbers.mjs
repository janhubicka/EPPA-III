import {decode} from './core.mjs';
import {coherentReport,validateCoherentData} from './coherent-numbers-model.mjs?v=2';
import {MAX_SMALL,classTable,canonicalGraph6,reportFor,validateData,extremalReport,complementRepresentatives,groupedReport} from './eppa-numbers-model.mjs?v=3';
const $=id=>document.getElementById(id),num=n=>n.toLocaleString('en-US');
const status=$('numbersStatus'),get=id=>$(id).value;
const svgNS='http://www.w3.org/2000/svg';
function element(tag,text,cls){const x=document.createElement(tag);if(text!==undefined)x.textContent=text;if(cls)x.className=cls;return x;}
function svg(tag,attrs){const x=document.createElementNS(svgNS,tag);for(const [k,v] of Object.entries(attrs))x.setAttribute(k,v);return x;}
function picture(code){
  const A=decode(code),n=A.length,s=svg('svg',{viewBox:'0 0 84 70',class:'number-graph',role:'img','aria-label':'Graph '+code});
  const pts=Array.from({length:n},(_,i)=>[42+25*Math.cos(2*Math.PI*i/n-Math.PI/2),35+25*Math.sin(2*Math.PI*i/n-Math.PI/2)]);
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(A[i][j])s.append(svg('line',{x1:pts[i][0],y1:pts[i][1],x2:pts[j][0],y2:pts[j][1]}));
  for(const [x,y] of pts)s.append(svg('circle',{cx:x,cy:y,r:4}));
  return s;
}
function link(text,params){const a=element('a',text);const u=new URL('index.html',location.href);for(const [k,v] of Object.entries(params))u.searchParams.set(k,String(v));a.href=u.href;return a;}
function csvEscape(s){return '"'+String(s??'').replaceAll('"','""')+'"';}
let data,current,rows,completePrefix,coherentData=null,coherentMap=null,coherentRows=new Map();
const boundText=r=>r.upper===null?'≥ '+r.lower:r.lower===r.upper?String(r.upper):r.lower+'–'+r.upper;
function coherentLinks(c){
  const box=element('div',undefined,'number-links');if(!c?.witness)return box;
  box.append(link(c.exact?'Open minimum coherent witness':'Open coherent witness (upper bound)',{host:c.witness.host,vertices:c.witness.vertices.join(',')}));
  const x=coherentMap.get(c.graph6)?.checks[c.witness.order],examples=c.examples??[];
  if(examples.length>1){const details=element('details'),summary=element('summary',examples.length+' certified host examples');details.append(summary);for(const [i,w] of examples.entries()){const p=element('p');p.append(link('Host '+(i+1),{host:w.host,vertices:w.vertices.join(',')}));details.append(p);}box.append(details);}
  if(c.exact&&x&&x.certifiedHosts>1)box.append(element('span',x.certifiedHosts.toLocaleString('en-US')+' certified minimum host types'+(x.hostListComplete?' (complete list)':' (list may be incomplete)'), 'small muted'));
  return box;
}
function coherentCard(c){const card=element('article',undefined,'extremal-card'),art=element('div',undefined,'extremal-art'),label=element('div',undefined,'extremal-card-label');art.append(picture(c.graph6));label.append(element('code',c.graph6),element('span','ceppa: '+boundText(c),'number-bound'),element('span','eppa: '+boundText(c.ordinary),'small muted'));art.append(label);card.append(art,coherentLinks(c));if(c.strict&&c.ordinary.witness)card.append(link('Open ordinary witness',{host:c.ordinary.witness.host,vertices:c.ordinary.witness.vertices.join(',')}));return card;}
function renderCoherent(report,limit){
  coherentRows=new Map();
  if(!coherentMap){$('coherentWorst').textContent=$('coherentSeparations').textContent='—';$('coherentCoverage').textContent='Coherent reverse index not available.';$('coherentExtremalSection').hidden=true;return;}
  const c=coherentReport(report,coherentMap,limit);coherentRows=new Map(c.rows.map(r=>[r.graph6,r]));
  const e=extremalReport(c),strict=c.rows.filter(r=>r.strict);
  $('coherentWorst').textContent=boundText(e);$('coherentSeparations').textContent=num(strict.length);
  $('coherentCoverage').textContent=c.exact+' of '+c.total+' coherent minima proved; '+c.covered+' certified coherent witnesses in the selected range. Unknown tests remain unknown.';
  $('coherentExtremalSection').hidden=false;$('coherentExtremalBound').textContent='ceppa('+get('graphOrder')+') '+(e.maximumExact?'= ':'')+boundText(e);
  $('coherentExtremalSummary').textContent=e.maximumExact?'The worst-case coherent EPPA number is exactly '+e.lower+'. '+e.proven.length+' types are proved to attain it.'+(e.candidates.length?' '+e.candidates.length+' further types may tie.':''):'The worst-case coherent EPPA number is not yet determined; '+e.candidates.length+' types can still attain it.';
  for(const [group,list,rs] of [['coherentProvenGroup','coherentProven',e.proven],['coherentCandidateGroup','coherentCandidates',e.candidates],['coherentCertifiedGroup','coherentCertified',e.maximumExact?[]:e.certified]]){$(group).hidden=!rs.length;$(list).replaceChildren(...rs.map(coherentCard));}
  $('strictSeparationCards').replaceChildren(...strict.map(coherentCard));$('strictSeparationEmpty').textContent=strict.length?'':'No strict separation certified in this range.';
}
function rowNode(r,limit){
  const tr=element('tr'),g=element('td'),code=element('td'),number=element('td'),links=element('td');
  g.append(picture(r.graph6),element('span',r.edges+' edges','small muted'));
  code.append(element('code',r.graph6));
  const bound=r.kind==='exact'?String(r.lower):r.upper===null?'≥ '+r.lower:r.lower===r.upper?'≤ '+r.upper:r.lower+'–'+r.upper;
  number.append(element('span',bound,'number-bound'),element('span',r.kind==='exact'?'Proven minimum':r.kind==='upper'?'Upper bound':'Unresolved','number-badge number-'+r.kind));
  const actions=element('div',undefined,'number-links');
  if(r.witness)actions.append(link('Open witness',{host:r.witness.host,vertices:r.witness.vertices.join(',')}));
  if(limit>=r.n)actions.append(link('All witnesses',{query:r.graph6,min:r.n,max:limit}));
  const c=coherentRows.get(r.graph6),coh=element('td');
  if(c){coh.append(element('span',boundText(c),'number-bound'),element('span',c.exact?'Proven coherent minimum':c.witness?'Upper bound':'Unresolved','number-badge number-'+c.kind));if(c.strict)coh.append(element('div','Strict separation','number-strict'));if(c.witness)links.append(coherentLinks(c));}else coh.textContent='—';
  links.prepend(actions);tr.append(g,code,number,coh,links);return tr;
}
function extremalCard(r,limit){
  const card=element('article',undefined,'extremal-card');
  const artwork=element('div',undefined,'extremal-art');artwork.append(picture(r.graph6));
  const label=element('div',undefined,'extremal-card-label');
  label.append(element('code',r.graph6),element('span',r.kind==='exact'?String(r.lower):r.upper===null?'≥ '+r.lower:r.lower+'–'+r.upper,'number-bound'));
  artwork.append(label);card.append(artwork);
  const actions=element('div',undefined,'number-links');
  if(r.witness){
    actions.append(link('Open (G,H)',{host:r.witness.host,vertices:r.witness.vertices.join(',')}));
    actions.append(link(r.kind==='exact'?'All minimum pairs':'Pairs of order '+r.witness.order,{query:r.graph6,min:r.witness.order,max:r.witness.order}));
  }else if(limit>=r.n)actions.append(link('Search pairs',{query:r.graph6,min:r.n,max:limit}));
  card.append(actions);return card;
}
function renderExtremal(report,n,limit,grouped){
  const e=extremalReport(report),type=grouped?'complement classes':'graph types';
  const value=e.maximumExact?String(e.lower):e.upper===null?'≥ '+e.lower:e.lower+'–'+e.upper;
  $('extremalBound').textContent='eppa('+n+') '+(e.maximumExact?'= ':'')+value;
  $('extremalSummary').textContent=e.maximumExact?
    'The worst-case EPPA number is exactly '+e.lower+'. '+e.proven.length+' '+type+' are certified to attain it.'+(e.candidates.length?' '+e.candidates.length+' further types may tie.':''):
    'The global maximum is not yet determined. '+e.candidates.length+' '+type+' can still attain it according to the current bounds.';
  for(const [group,list,rs] of [['extremalProvenGroup','extremalProven',e.proven],['extremalCandidateGroup','extremalCandidates',e.candidates],['extremalCertifiedGroup','extremalCertified',e.maximumExact?[]:e.certified]]){
    $(group).hidden=!rs.length;$(list).replaceChildren(...rs.map(r=>extremalCard(r,limit)));
  }
  $('extremalCertifiedTitle').textContent='Largest certified individual EPPA number: '+e.largestCertified;
}
function options(select,items,defaultValue){for(const [v,label] of items){const o=element('option',label);o.value=v;select.append(o);}select.value=String(defaultValue);}
function render(){
 const n=Number(get('graphOrder')),limit=Number(get('hostLimit')),filter=get('numberFilter');
 const grouped=$('groupComplements').checked,fullReport=reportFor(data,n,limit),reps=grouped?complementRepresentatives(n):null;
 current=groupedReport(fullReport,n,grouped);renderExtremal(current,n,limit,grouped);renderCoherent(current,limit);const {exact,covered,total,lower,upper,allExact,allCovered,prefix,gaps,notScanned}=current;
 const type=grouped?'complement classes':'graph types';
 $('numberTotalLabel').textContent=grouped?'Graph types up to complementation':'All nonisomorphic graphs';
 $('numberTotal').textContent=num(total);$('numberExact').textContent=num(exact)+' / '+num(total);$('numberCovered').textContent=num(covered)+' / '+num(total);
 $('numberWorst').textContent=allExact?String(upper):upper===null?'≥ '+lower:lower===upper?'= '+upper:lower+'–'+upper;
 $('numberCoverage').classList.toggle('all-exact',allExact);
 $('numberCoverage').textContent=allExact?'All '+total+' '+type+' have proven minimum witnesses in the selected range.':exact+' of '+total+' '+type+' have proven minima. '+(allCovered?'All types have a witness in the selected range, but some minima are not certified.':(total-covered)+' types have no known witness in this range.');
 if(grouped)$('numberCoverage').textContent+=' (Representing all '+fullReport.total+' nonisomorphic graphs.)';
 $('numberGaps').textContent='Consecutive exhaustively checked host orders, starting at |G|: '+(prefix>=n?n+'–'+prefix:'none')+'. '+(gaps.length?'Unpublished orders in this range: '+gaps.join(', ')+'. ':'')+(notScanned.length?'Published orders not needed or not yet scanned by this reverse index: '+notScanned.join(', ')+'.':'');
 let q=get('graphQuery').trim(),match=null;$('numberQueryError').textContent='';
 if(q){try{const A=decode(q);if(A.length!==n||A.length>MAX_SMALL)throw Error('Enter a graph6 code on '+n+' vertices.');match=canonicalGraph6(A);if(grouped&&reps.get(match)!==match){match=reps.get(match);$('numberQueryError').textContent='Showing the complementary representative '+match+'. Uncheck the box to see the original graph.';}}catch(e){$('numberQueryError').textContent=e.message;}}
 rows=current.rows.filter(r=>(!q||match===r.graph6)&&(filter==='all'||filter==='exact'&&r.kind==='exact'||filter==='unresolved'&&r.kind!=='exact'||filter==='upper'&&r.kind==='upper'||filter==='missing'&&r.kind==='unresolved'||filter==='strict'&&coherentRows.get(r.graph6)?.strict||filter==='coherent-exact'&&coherentRows.get(r.graph6)?.exact||filter==='coherent-unresolved'&&coherentRows.has(r.graph6)&&!coherentRows.get(r.graph6).exact));
 rows.sort((a,b)=>(b.kind!=='exact')-(a.kind!=='exact')||b.lower-a.lower||a.edges-b.edges||a.graph6.localeCompare(b.graph6));
 $('numberRows').replaceChildren(...rows.map(r=>rowNode(r,limit)));
 $('numberShown').textContent=num(rows.length)+' of '+num(total)+' '+type;
 const u=new URL(location.href);u.searchParams.set('n',n);u.searchParams.set('max',limit);if(grouped)u.searchParams.delete('complements');else u.searchParams.set('complements','all');if(filter!=='all')u.searchParams.set('filter',filter);else u.searchParams.delete('filter');if(q)u.searchParams.set('query',q);else u.searchParams.delete('query');history.replaceState(null,'',u);
}
function download(){
 const lines=[['graph_order','graph6','status','lower_bound','upper_bound','witness_host_graph6','witness_vertices','host_order_limit','coherent_lower_bound','coherent_upper_bound','coherent_exact','certified_strict_separation','coherent_witness_host_graph6','coherent_witness_vertices']];
 for(const r of rows){const c=coherentRows.get(r.graph6);lines.push([r.n,r.graph6,r.kind,r.lower,r.upper,r.witness?.host,r.witness?.vertices.join(' '),get('hostLimit'),c?.lower,c?.upper,c?.exact,c?.strict,c?.witness?.host,c?.witness?.vertices.join(' ')]);}
 const url=URL.createObjectURL(new Blob([lines.map(l=>l.map(csvEscape).join(',')).join('\n')+'\n'],{type:'text/csv;charset=utf-8'}));
 const a=element('a');a.href=url;a.download='eppa-numbers-n'+get('graphOrder')+($('groupComplements').checked?'-complement-classes':'')+'.csv';a.click();setTimeout(()=>URL.revokeObjectURL(url),1000);
}
try{
 const r=await fetch('eppa-numbers-data.json',{cache:'no-cache'});if(!r.ok)throw Error('Reverse index unavailable.');
 data=validateData(await r.json());
 // Availability is derived from the current source-bound registry, not the
 // historical reverse audit. Never increase lower bounds without a scan.
 const [regRes,legacyRes,extraRes]=await Promise.all(['compact-catalogue/index.json','catalogue/index.json','large-ordinary.json'].map(p=>fetch(p,{cache:'no-cache'})));
 if(!regRes.ok||!legacyRes.ok||!extraRes.ok)throw Error('Catalogue availability could not be verified.');
 const [reg,legacy,extra]=await Promise.all([regRes.json(),legacyRes.json(),extraRes.json()]);
 if(reg.schema!=='eppa-compact-registry-v1'||legacy.complete!==true||extra.schema!=='eppa-ordinary-extension-v1')throw Error('Catalogue availability schema mismatch.');
 const all=[...legacy.orders,...extra.orders],orders=new Map(all.map(c=>[c.order,c]));
 if(orders.size!==all.length||orders.size!==Object.keys(reg.orders).length)throw Error('Catalogue availability coverage mismatch.');
 for(const [n,c] of orders){const x=reg.orders[n];if(!x||x.order!==n||x.records!==c.hosts||x.source_sha256!==c.sha256||!(c.scope==='ordinary-eppa-complete'?c.complete===true:c.statuses?.complete===c.hosts&&Object.keys(c.statuses).length===1&&JSON.stringify(c.min_vertices)==='[1]'))throw Error('Catalogue availability certificate mismatch: '+n);}
 for(const s of data.scannedOrders){const c=orders.get(s.order);if(!c||s.hosts!==c.hosts||s.source_sha256!==c.sha256)throw Error('Reverse scan source has changed: '+s.order);}
 data.publishedOrders=[...orders.keys()].sort((a,b)=>a-b);
 validateData(data);
 try{const c=await fetch('coherent-eppa-numbers-data.json',{cache:'no-cache'});if(c.ok){coherentData=await c.json();const cache=new Map();const canon=A=>{let t=cache.get(A.length);if(!t){t=classTable(A.length);cache.set(A.length,t);}return canonicalGraph6(A,t);};coherentMap=validateCoherentData(coherentData,data,decode,canon);$('coherentProvenance').textContent='Coherent reverse audit: '+coherentData.scannedOrders.length+' host orders processed; source snapshot '+coherentData.sourcePagesCommit+'.';}}catch(e){$('coherentProvenance').textContent='Coherent reverse index could not be validated: '+e.message;}
 const published=new Set(data.publishedOrders);completePrefix=0;while(published.has(completePrefix+1))completePrefix++;
 const params=new URL(location.href).searchParams,requested=Number(params.get('n')||5),requestedLimit=Number(params.get('max')||Math.max(...data.publishedOrders));
 const n=Number.isInteger(requested)&&requested>=1&&requested<=MAX_SMALL?requested:5;
 const max=Math.max(...data.publishedOrders),limit=Number.isInteger(requestedLimit)&&requestedLimit>=1&&requestedLimit<=max?requestedLimit:completePrefix;
 options($('graphOrder'),Array.from({length:MAX_SMALL},(_,i)=>[i+1,String(i+1)]),n);
 options($('hostLimit'),Array.from({length:max},(_,i)=>[i+1,String(i+1)+(i+1===completePrefix?' (complete interval end)':published.has(i+1)?'':' (unpublished)')]),limit);
 if(Array.from($('numberFilter').options).some(o=>o.value===params.get('filter')))$('numberFilter').value=params.get('filter');
 $('graphQuery').value=params.get('query')??'';
 $('groupComplements').checked=params.get('complements')!=='all';
 for(const id of ['graphOrder','hostLimit','numberFilter','graphQuery','groupComplements'])$(id).addEventListener(id==='graphQuery'?'input':'change',render);
 $('useCompleteRange').onclick=()=>{$('hostLimit').value=completePrefix;render();};
 $('showUnresolved').onclick=()=>{$('numberFilter').value='unresolved';$('graphQuery').value='';render();};
 $('downloadNumbers').onclick=download;
 $('numberProvenance').append('Base reverse-audit snapshot: ',element('code',data.sourcePagesCommit),'. '+data.scannedOrders.length+' host orders processed; '+num(data.scannedOrders.reduce((s,x)=>s+x.hosts,0))+' host records indexed.');
 for(const s of data.scannedOrders.filter(s=>s.sourcePagesCommit))$('numberProvenance').append(' Order '+s.order+' reverse-audit extension: ',element('code',s.sourcePagesCommit),'.');
 $('numberControls').hidden=$('numberResults').hidden=$('extremalSection').hidden=false;
 status.textContent='Published ordinary census complete through host order '+completePrefix+'.';
 render();
}catch(e){status.textContent='Cannot load EPPA number results: '+e.message;}
