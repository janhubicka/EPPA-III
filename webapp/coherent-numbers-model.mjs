// Bounds from a complete ordinary catalogue plus bounded exact coherence checks.
export function coherentBounds(row,record,limit){
  let lower=row.lower;
  const checks=record?.checks??{};
  while(lower<=limit&&checks[lower]?.status==='no')lower++;
  const witness=Object.entries(checks).filter(([h,c])=>Number(h)<=limit&&c.status==='yes').sort((a,b)=>Number(a[0])-Number(b[0]))[0]?.[1].witness??null;
  const upper=witness?.order??null;
  if(upper!==null&&lower>upper)throw Error('Inconsistent coherence bounds');
  return {lower,upper,witness,exact:upper!==null&&lower===upper,
    strict:row.upper!==null&&lower>row.upper,
    equal:row.kind==='exact'&&upper===row.lower};
}
export function validateCoherentData(d,ordinary,decode,canonicalGraph6){
  if(d.schema!=='coherent-eppa-numbers-v1'||d.ordinarySource!==ordinary.sourcePagesCommit||!/^[a-f0-9]{40}$/.test(d.sourcePagesCommit))throw Error('Coherence index provenance mismatch');
  const orders=new Map(d.scannedOrders.map(s=>[s.order,s]));
  if(orders.size!==d.scannedOrders.length)throw Error('Duplicate coherence order');
  for(const s of orders.values()){
    const o=ordinary.scannedOrders.find(x=>x.order===s.order);
    if(!o||s.hosts!==o.hosts||s.source_sha256!==o.source_sha256||typeof s.complete!=='boolean'||!Number.isInteger(s.examined)||s.examined<0||s.examined>s.hosts)throw Error('Coherence order certificate mismatch');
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
        const w=x.witness,A=decode(w.host),v=w.vertices;
        if(w.order!==Number(h)||A.length!==w.order||v.length!==r.n||new Set(v).size!==v.length||v.some(i=>!Number.isInteger(i)||i<0||i>=A.length)||canonicalGraph6(v.map(i=>v.map(j=>A[i][j])))!==r.graph6)throw Error('Invalid coherent witness labels');
      }
    }
  }
  return map;
}
