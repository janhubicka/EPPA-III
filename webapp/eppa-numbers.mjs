import {decode} from './core.mjs';
import {MAX_SMALL,canonicalGraph6,reportFor,validateData,extremalReport,complementRepresentatives,groupedReport} from './eppa-numbers-model.mjs?v=3';
import {coherentBounds,validateCoherentData} from './coherent-numbers-model.mjs?v=1';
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
let data,coherentData,current,rows,completePrefix;
const coherence=(r,limit)=>coherentBounds(r,coherentData.get(r.graph6),limit);
const boundText=c=>c.exact?String(c.lower):c.upper===null?'≥ '+c.lower:c.lower+'–'+c.upper;
function rowNode(r,limit){
  const tr=element('tr'),g=element('td'),code=element('td'),number=element('td'),links=element('td');
  g.append(picture(r.graph6),element('span',r.edges+' edges','small muted'));
  code.append(element('code',r.graph6));
  const bound=r.kind==='exact'?String(r.lower):r.upper===null?'≥ '+r.lower:r.lower===r.upper?'≤ '+r.upper:r.lower+'–'+r.upper;
  number.append(element('span',bound,'number-bound'),element('span',r.kind==='exact'?'Proven minimum':r.kind==='upper'?'Upper bound':'Unresolved','number-badge number-'+r.kind));
  const coh=coherence(r,limit),cohCell=element('td');
  cohCell.append(element('span',boundText(coh),'number-bound'),element('span',coh.strict?'Strictly larger':coh.equal?'Equal minimum':coh.exact?'Proven minimum':coh.upper===null?'Lower bound only':'Interval','number-badge number-'+(coh.exact?'exact':'upper')));
  const actions=element('div',undefined,'number-links');
  if(coh.witness)actions.append(link('Open coherent witness',{host:coh.witness.host,vertices:coh.witness.vertices.join(',')}));
  if(r.witness)actions.append(link('Open witness',{host:r.witness.host,vertices:r.witness.vertices.join(',')}));
  if(limit>=r.n)actions.append(link('All witnesses',{query:r.graph6,min:r.n,max:limit}));
  links.append(actions);tr.append(g,code,number,cohCell,links);return tr;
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
 current=groupedReport(fullReport,n,grouped);renderExtremal(current,n,limit,grouped);const {exact,covered,total,lower,upper,allExact,allCovered,prefix,gaps,notScanned}=current;
 const type=grouped?'complement classes':'graph types';
 const cs=current.rows.map(r=>coherence(r,limit)),cl=Math.max(...cs.map(c=>c.lower)),cu=cs.every(c=>c.upper!==null)?Math.max(...cs.map(c=>c.upper)):null;
 $('coherentSummary').textContent='Coherent worst-case number: '+boundText({lower:cl,upper:cu,exact:cl===cu})+'. '+cs.filter(c=>c.exact).length+' proven coherent minima; '+cs.filter(c=>c.strict).length+' strict separations; '+cs.filter(c=>c.equal).length+' proven equal minima ('+type+').';
 $('numberTotalLabel').textContent=grouped?'Graph types up to complementation':'All nonisomorphic graphs';
 $('numberTotal').textContent=num(total);$('numberExact').textContent=num(exact)+' / '+num(total);$('numberCovered').textContent=num(covered)+' / '+num(total);
 $('numberWorst').textContent=allExact?String(upper):upper===null?'≥ '+lower:lower===upper?'= '+upper:lower+'–'+upper;
 $('numberCoverage').classList.toggle('all-exact',allExact);
 $('numberCoverage').textContent=allExact?'All '+total+' '+type+' have proven minimum witnesses in the selected range.':exact+' of '+total+' '+type+' have proven minima. '+(allCovered?'All types have a witness in the selected range, but some minima are not certified.':(total-covered)+' types have no known witness in this range.');
 if(grouped)$('numberCoverage').textContent+=' (Representing all '+fullReport.total+' nonisomorphic graphs.)';
 $('numberGaps').textContent='Consecutive exhaustively checked host orders, starting at |G|: '+(prefix>=n?n+'–'+prefix:'none')+'. '+(gaps.length?'Unpublished orders in this range: '+gaps.join(', ')+'. ':'')+(notScanned.length?'Published orders not needed or not yet scanned by this reverse index: '+notScanned.join(', ')+'.':'');
 let q=get('graphQuery').trim(),match=null;$('numberQueryError').textContent='';
 if(q){try{const A=decode(q);if(A.length!==n||A.length>MAX_SMALL)throw Error('Enter a graph6 code on '+n+' vertices.');match=canonicalGraph6(A);if(grouped&&reps.get(match)!==match){match=reps.get(match);$('numberQueryError').textContent='Showing the complementary representative '+match+'. Uncheck the box to see the original graph.';}}catch(e){$('numberQueryError').textContent=e.message;}}
 rows=current.rows.filter(r=>(!q||match===r.graph6)&&(filter==='all'||filter==='exact'&&r.kind==='exact'||filter==='unresolved'&&r.kind!=='exact'||filter==='upper'&&r.kind==='upper'||filter==='missing'&&r.kind==='unresolved'||filter==='separated'&&coherence(r,limit).strict));
 rows.sort((a,b)=>(b.kind!=='exact')-(a.kind!=='exact')||b.lower-a.lower||a.edges-b.edges||a.graph6.localeCompare(b.graph6));
 $('numberRows').replaceChildren(...rows.map(r=>rowNode(r,limit)));
 $('numberShown').textContent=num(rows.length)+' of '+num(total)+' '+type;
 const u=new URL(location.href);u.searchParams.set('n',n);u.searchParams.set('max',limit);if(grouped)u.searchParams.delete('complements');else u.searchParams.set('complements','all');if(filter!=='all')u.searchParams.set('filter',filter);else u.searchParams.delete('filter');if(q)u.searchParams.set('query',q);else u.searchParams.delete('query');history.replaceState(null,'',u);
}
function download(){
 const lines=[['graph_order','graph6','status','lower_bound','upper_bound','witness_host_graph6','witness_vertices','host_order_limit','coherent_lower','coherent_upper','strict_separation','coherent_witness_host','coherent_witness_vertices']];
 for(const r of rows){const c=coherence(r,Number(get('hostLimit')));lines.push([r.n,r.graph6,r.kind,r.lower,r.upper,r.witness?.host,r.witness?.vertices.join(' '),get('hostLimit'),c.lower,c.upper,c.strict,c.witness?.host,c.witness?.vertices.join(' ')]);}
 const url=URL.createObjectURL(new Blob([lines.map(l=>l.map(csvEscape).join(',')).join('\n')+'\n'],{type:'text/csv;charset=utf-8'}));
 const a=element('a');a.href=url;a.download='eppa-numbers-n'+get('graphOrder')+($('groupComplements').checked?'-complement-classes':'')+'.csv';a.click();setTimeout(()=>URL.revokeObjectURL(url),1000);
}
try{
 const r=await fetch('eppa-numbers-data.json',{cache:'no-cache'});if(!r.ok)throw Error('Reverse index unavailable.');
 data=validateData(await r.json());
 const cr=await fetch('coherent-numbers-data.json',{cache:'no-cache'});if(!cr.ok)throw Error('Coherence audit unavailable.');const cd=await cr.json();coherentData=validateCoherentData(cd,data,decode,canonicalGraph6);
 $('coherentProvenance').textContent='Coherence audit snapshot: '+cd.sourcePagesCommit+'. '+cd.scannedOrders.filter(s=>s.complete).length+' completed host-order sweeps; '+cd.scannedOrders.filter(s=>!s.complete).length+' partial sweeps. Unchecked or unresolved cases remain unknown.';
 const published=new Set(data.publishedOrders);completePrefix=0;while(published.has(completePrefix+1))completePrefix++;
 const params=new URL(location.href).searchParams,requested=Number(params.get('n')||5),requestedLimit=Number(params.get('max')||completePrefix);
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
 $('numberProvenance').append('Source catalogue snapshot: ',element('code',data.sourcePagesCommit),'. '+data.scannedOrders.length+' host orders processed; '+num(data.scannedOrders.reduce((s,x)=>s+x.hosts,0))+' host records indexed.');
 $('numberControls').hidden=$('numberResults').hidden=$('extremalSection').hidden=false;
 status.textContent='Published ordinary census complete through host order '+completePrefix+'.';
 render();
}catch(e){status.textContent='Cannot load EPPA number results: '+e.message;}
