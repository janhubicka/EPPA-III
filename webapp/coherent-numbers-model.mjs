// Catalogue-inverse coherent EPPA bounds. A negative is only a fully audited
// graph-specific absence, never the status of a larger marked selection.
export function coherentBounds(row,record,limit){
  let lower=row.lower;
  const checks=record?.checks??{};
  while(lower<=limit&&checks[lower]?.status==='no')lower++;
  const best=Object.entries(checks).filter(([h,c])=>Number(h)<=limit&&c.status==='yes').sort((a,b)=>Number(a[0])-Number(b[0]))[0]?.[1];
  const witness=best?.witness??null,upper=witness?.order??null;
  if(upper!==null&&lower>upper)throw Error('Inconsistent coherence bounds');
  return {lower,upper,witness,examples:best?.examples??(witness?[witness]:[]),exact:upper!==null&&lower===upper,
    strict:row.upper!==null&&lower>row.upper,
    equal:row.kind==='exact'&&upper===row.lower};
}
export function validateCoherentData(d,ordinary,decode,canonicalGraph6){
  if(d.schema!=='coherent-eppa-numbers-v2'||d.ordinarySource!==ordinary.sourcePagesCommit||!/^[a-f0-9]{40}$/.test(d.sourcePagesCommit))throw Error('Coherence index provenance mismatch');
  const orders=new Map(d.scannedOrders.map(s=>[s.order,s]));
  if(orders.size!==d.scannedOrders.length)throw Error('Duplicate coherence order');
  for(const s of orders.values()){
    if(!ordinary.publishedOrders.includes(s.order)||!/^[a-f0-9]{64}$/.test(s.source_sha256)||typeof s.complete!=='boolean'||!Number.isSafeInteger(s.hosts)||s.hosts<1||!Number.isSafeInteger(s.examined)||s.examined<0||s.examined>s.hosts||s.complete&&s.examined!==s.hosts)throw Error('Coherence order certificate mismatch');
    const o=ordinary.scannedOrders.find(x=>x.order===s.order);
    if(o&&(o.hosts!==s.hosts||o.source_sha256!==s.source_sha256))throw Error('Ordinary/coherent source mismatch');
  }
  const map=new Map(d.graphs.map(r=>[r.graph6,r]));
  if(map.size!==d.graphs.length||map.size!==ordinary.graphs.length)throw Error('Coherence graph coverage mismatch');
  for(const r of ordinary.graphs){
    const c=map.get(r.graph6);
    if(!c||c.n!==r.n)throw Error('Coherence graph mismatch');
    for(const [h,x] of Object.entries(c.checks)){
      const s=orders.get(Number(h));
      if(!s||Number(h)<r.n||!['yes','no','unknown'].includes(x.status)||x.status==='no'&&!s.complete)throw Error('Invalid coherence result');
      if(x.status==='yes'){
        const examples=x.examples??[x.witness];
        if(!examples.length||!x.witness||examples[0].host!==x.witness.host||examples[0].vertices.join(',')!==x.witness.vertices.join(','))throw Error('Missing coherent example');
        for(const w of examples){
          const A=decode(w.host),v=w.vertices;
          if(w.order!==Number(h)||A.length!==w.order||v.length!==r.n||new Set(v).size!==v.length||v.some(i=>!Number.isInteger(i)||i<0||i>=A.length)||canonicalGraph6(v.map(i=>v.map(j=>A[i][j])))!==r.graph6)throw Error('Invalid coherent witness labels');
        }
      }
    }
  }
  return map;
}
export function coherentReport(ordinary,map,limit){
  const rows=ordinary.rows.map(r=>{const c=coherentBounds(r,map.get(r.graph6),limit);return {...r,ordinary:r,...c,kind:c.exact?'exact':c.witness?'upper':'unresolved'};});
  const lower=Math.max(...rows.map(r=>r.lower)),upper=rows.every(r=>r.upper!==null)?Math.max(...rows.map(r=>r.upper)):null;
  return {...ordinary,rows,lower,upper,exact:rows.filter(r=>r.exact).length,covered:rows.filter(r=>r.witness).length};
}
