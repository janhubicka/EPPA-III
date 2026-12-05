const $=id=>document.getElementById(id);
const fmt=n=>n.toLocaleString('en-US');
const mb=n=>(n/1e6).toFixed(n<1e6?3:2)+' MB';
function fill(prefix,before,after){
  if(!Number.isFinite(before)||!Number.isFinite(after)||before<=0||after<=0)return;
  $(prefix+'Before').textContent=mb(before);$(prefix+'After').textContent=mb(after);
  const ratio=(before/after).toFixed(1)+'×';$(prefix+'Ratio').textContent=ratio+' smaller';
  $(prefix+'Bar').style.width=(100*after/before)+'%';
}
async function metrics(){
  const load=async file=>{const r=await fetch(file,{cache:'no-cache'});if(!r.ok)throw Error('Report unavailable');return r.json();};
  const [first,whole]=await Promise.all([load('orbital-migration-report.json'),load('whole-orbital-report.json')]);
  if(first.schema!=='eppa-orbital-publication-audit-v1'||whole.schema!=='eppa-whole-orbital-publication-v1')return;
  $('graphCount').textContent=fmt(whole.records);$('compressionFactor').textContent=(first.oldArchiveBytes/first.newArchiveBytes).toFixed(1)+'×';
  $('siteBytes').textContent=(whole.siteBytes/1e6).toFixed(1)+' MB';
  fill('first',first.oldArchiveBytes,first.newArchiveBytes);
  const o=whole.changes.find(x=>x.order===43);if(o)fill('order43',o.before,o.after);
  for(const [id,r] of [['First',first],['Whole',whole]]){
    $('table'+id+'Before').textContent=mb(r.oldArchiveBytes);$('table'+id+'After').textContent=mb(r.newArchiveBytes);
    $('table'+id+'Ratio').textContent=(r.oldArchiveBytes/r.newArchiveBytes).toFixed(id==='First'?1:2)+'×';
  }
}
metrics().catch(()=>{}); // The verified December snapshot is useful offline too.
const xy=[[150,29],[226,73],[226,161],[150,205],[74,161],[74,73]];
const colours=['#176b61','#8c5e95','#a35620'];
function show(complement){
  const bits=complement?[0,1,1]:[1,0,0],g=$('recipeEdges');g.replaceChildren();let edges=0;
  for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){
    const d=Math.min(j-i,6-(j-i));if(!bits[d-1])continue;
    const e=document.createElementNS('http://www.w3.org/2000/svg','line');
    for(const [k,v] of Object.entries({x1:xy[i][0],y1:xy[i][1],x2:xy[j][0],y2:xy[j][1],stroke:colours[d-1]}))e.setAttribute(k,v);
    g.append(e);edges++;
  }
  bits.forEach((v,i)=>$('bit'+(i+1)).textContent=v);
  $('cycleRecipe').setAttribute('aria-pressed',String(!complement));$('complementRecipe').setAttribute('aria-pressed',String(complement));
  $('recipeDrawing').setAttribute('aria-label',complement?'Complement of the six-cycle, with 9 edges':'Six-cycle C6, with 6 edges');
  $('recipeCaption').textContent='Recipe '+bits.join('')+' · '+edges+' edges. '+(complement?'All pair-orbit bits have been flipped.':'Click Complement to flip every bit.');
}
$('cycleRecipe').addEventListener('click',()=>show(false));$('complementRecipe').addEventListener('click',()=>show(true));
