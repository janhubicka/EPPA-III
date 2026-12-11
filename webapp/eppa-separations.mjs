import {decode} from './core.mjs';
import {canonicalGraph6,statusFor,validateData} from './eppa-numbers-model.mjs?v=3';
import {coherentBounds,validateCoherentData} from './coherent-numbers-model.mjs?v=1';
const $=id=>document.getElementById(id);
const el=(tag,txt)=>{const e=document.createElement(tag);if(txt!==undefined)e.textContent=txt;return e;};
const load=async file=>{const r=await fetch(file,{cache:'no-cache'});if(!r.ok)throw Error(file+' (HTTP '+r.status+')');return r.json();};
const bound=(l,u)=>u===null?'≥ '+l:l===u?String(l):l+'–'+u;
const link=(text,w)=>{const a=el('a',text),u=new URL('index.html',location.href);u.searchParams.set('host',w.host);u.searchParams.set('vertices',w.vertices.join(','));a.href=u;return a;};
try{
 const ordinary=validateData(await load('eppa-numbers-data.json'));
 const limit=Math.max(...ordinary.publishedOrders);
 let map=new Map(),available=false;
 try{
   const d=await load('coherent-numbers-data.json');
   map=validateCoherentData(d,ordinary,decode,canonicalGraph6);available=true;
   $('separationProvenance').textContent='Ordinary snapshot: '+ordinary.sourcePagesCommit+'. Coherence snapshot: '+d.sourcePagesCommit+'. '+d.scannedOrders.filter(s=>s.complete).length+' completed order sweeps; '+d.scannedOrders.filter(s=>!s.complete).length+' partial sweeps.';
 }catch(e){
   $('separationProvenance').textContent='Ordinary snapshot: '+ordinary.sourcePagesCommit+'. Coherence reverse index not yet available or not validated: '+e.message+'. No absence claims are made.';
 }
 const rows=ordinary.graphs.map(r=>{const o={...r,...statusFor(ordinary,r,limit)},c=coherentBounds(o,map.get(r.graph6),limit);return {o,c};});
 const strict=rows.filter(r=>r.c.strict).length,equal=rows.filter(r=>r.c.equal).length;
 $('separationStatus').textContent=available?strict+' certified strict inequalities; '+equal+' certified equal minima; '+(rows.length-strict-equal)+' not yet distinguished (nonisomorphic graph types).':'Awaiting verified coherence metadata. Ordinary lower bounds remain valid for coherent EPPA, but no strict inequalities are reported from missing data.';
 function render(){
   const f=$('separationFilter').value;
   const shown=rows.filter(({c})=>f==='all'||f==='strict'&&c.strict||f==='equal'&&c.equal||f==='open'&&!c.strict&&!c.equal);
   const nodes=shown.map(({o,c})=>{
     const tr=el('tr'),w=el('td'),code=el('td');code.append(el('code',o.graph6));
     tr.append(el('td',o.n),code,el('td',bound(o.lower,o.upper)),el('td',bound(c.lower,c.upper)),el('td',c.strict?'Strict inequality':c.equal?'Equal minimum':'Undetermined'),w);
     if(o.witness)w.append(link('Ordinary',o.witness));
     if(c.witness)w.append(document.createTextNode(' · '),link('Coherent',c.witness));
     const details=el('a',' Numbers');details.href='eppa-numbers.html?complements=all&n='+o.n+'&query='+encodeURIComponent(o.graph6);w.append(details);
     return tr;
   });
   if(!nodes.length){const tr=el('tr'),td=el('td',available?'No certified cases in this view.':'No validated coherence reverse index yet.');td.colSpan=6;tr.append(td);nodes.push(tr);}
   $('separationRows').replaceChildren(...nodes);
 }
 $('separationControls').hidden=false;$('separationFilter').onchange=render;render();
}catch(e){$('separationStatus').textContent='Cannot validate the ordinary catalogue: '+e.message;}
