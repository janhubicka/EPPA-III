// Experimental lossless compact catalogue codec and exact first-stage search.
// Do not replace the authoritative archive with this format until validated.
const fields=["schema","host_graph6","canonical_graph6","order","edges","generators","connected","complement_graph6","minimum_vertices","computed_from","complement_transport","status","method","witnesses"];
function require(ok,msg){if(!ok)throw new Error(msg);}

function graphOrder(s){const n=typeof s==="string"?s.charCodeAt(0)-63:0;require(Number.isInteger(n)&&n>=1&&n<=62&&s.length===1+Math.ceil(n*(n-1)/12)&&[...s].every(c=>c.charCodeAt(0)>=63&&c.charCodeAt(0)<=126),"invalid graph6");const pad=(6-n*(n-1)/2%6)%6;require(!((s.charCodeAt(s.length-1)-63)&((1<<pad)-1)),"nonzero graph6 padding");return n;}

function inducedCode(h,S){let out=String.fromCharCode(S.length+63),v=0,k=0;for(let j=1;j<S.length;j++)for(let i=0;i<j;i++){const p=S[j]*(S[j]-1)/2+S[i];v=2*v+((h.charCodeAt(1+Math.floor(p/6))-63)>>(5-p%6)&1);if(++k===6){out+=String.fromCharCode(63+v);v=k=0;}}if(k)out+=String.fromCharCode(63+(v<<(6-k)));return out;}

function encodeSelection(S,n){if(!Array.isArray(S)||S.some((v,i)=>!Number.isInteger(v)||v<0||v>=n||(i&&S[i-1]>=v)))return null;const bits=new Uint8Array(Math.ceil(n/6));for(const v of S)bits[Math.floor(v/6)]|=1<<(v%6);return String.fromCharCode(...Array.from(bits,x=>x+63));}

function decodeSelection(s,n){require(typeof s==="string"&&s.length===Math.ceil(n/6)&&[...s].every(c=>c.charCodeAt(0)>=63&&c.charCodeAt(0)<=126),"invalid selection mask");const S=[];for(let v=0;v<s.length*6;v++)if((s.charCodeAt(Math.floor(v/6))-63)&(1<<(v%6))){require(v<n,"selection padding");S.push(v);}return S;}

function packRecord(r){
  // Preserve uncommon record shapes as ordinary JSON rather than silently dropping fields.
  if(!r||typeof r!=="object"||Object.keys(r).length!==fields.length||!fields.every(k=>Object.hasOwn(r,k))||r.schema!=="eppa-catalogue-v1"||!Array.isArray(r.witnesses)||!Array.isArray(r.generators)||!Number.isInteger(r.order)||r.order<1||r.order>62)return [0,r];
  const h=r.host_graph6,n=r.order;require(graphOrder(h)===n,"order mismatch");
  if(r.generators.some(g=>!Array.isArray(g)||g.length!==n||g.some(v=>!Number.isInteger(v)||v<0||v>=n)))return [0,r];
  const gs=r.generators.map(g=>String.fromCharCode(...g.map(v=>v+63))).join("");
  const ws=r.witnesses.map(w=>{
    if(!w||Object.keys(w).length!==2||!Object.hasOwn(w,"selected_vertices")||!Object.hasOwn(w,"subgraph_graph6"))return w;
    const s=encodeSelection(w.selected_vertices,n);
    // A nonstandard representation remains unchanged. Reconstruct only if EXACT.
    return s!==null&&inducedCode(h,w.selected_vertices)===w.subgraph_graph6?s:w;
  });
  return [1,h,r.canonical_graph6===h?0:r.canonical_graph6,n,r.edges,gs,r.connected,r.complement_graph6,r.minimum_vertices,r.computed_from===h?0:r.computed_from===r.complement_graph6?1:r.computed_from,r.complement_transport,r.status,r.method,ws];
}

function unpackRecord(p){
  require(Array.isArray(p)&&[0,1].includes(p[0]),"bad record tag");
  if(p[0]===0){require(p.length===2,"bad fallback record");return p[1];}
  require(p.length===14,"bad compact record");
  const [tag,h,c,n,edges,gs,connected,complement,minimum,from,transport,status,method,ws]=p;
  require(graphOrder(h)===n&&typeof gs==="string"&&gs.length%n===0&&[...gs].every(x=>x.charCodeAt(0)>=63&&x.charCodeAt(0)<63+n)&&Array.isArray(ws),"bad compact payload");
  const generators=[];for(let i=0;i<gs.length;i+=n)generators.push(Array.from(gs.slice(i,i+n),x=>x.charCodeAt(0)-63));
  const witnesses=ws.map(w=>{if(typeof w!=="string")return w;const S=decodeSelection(w,n);return {selected_vertices:S,subgraph_graph6:inducedCode(h,S)};});
  return {schema:"eppa-catalogue-v1",host_graph6:h,canonical_graph6:c===0?h:c,order:n,edges,generators,connected,complement_graph6:complement,minimum_vertices:minimum,computed_from:from===0?h:from===1?complement:from,complement_transport:transport,status,method,witnesses};
}

function filterEntry(r,f,classification){
  const n=r.order;require(Number.isInteger(n)&&n>=1&&n<=62&&Number.isInteger(r.minimum_vertices)&&r.minimum_vertices>=1&&r.minimum_vertices<=n,"bad threshold");
  require(f&&["connected","coconnected","primitive","homogeneous"].every(k=>typeof f[k]==="boolean"),"missing graph properties");
  const groups=["1","2","3a","3b","3c","4","other","unknown"];
  require(Array.isArray(classification)&&classification.length>0&&classification.every(k=>groups.includes(k)),"bad classification");
  const cm=classification.reduce((m,k)=>m|(1<<groups.indexOf(k)),0);
  const max=(r.witnesses||[]).reduce((m,w)=>Math.max(m,w.selected_vertices.length),0);require(max<=n,"bad selection size");
  const flags=(r.status==="complete"?1:0)|(f.connected?2:0)|(f.coconnected?4:0)|(f.primitive?8:0)|(f.homogeneous?16:0);
  const degree=2*r.edges/n;require(Number.isInteger(degree)&&degree>=0&&degree<n,"invalid regular degree");
  return Uint8Array.of(max,r.minimum_vertices,flags,cm,degree);
}

function screen(index,i,q){
  const p=5*i,max=index[p],min=index[p+1],flags=index[p+2],cm=index[p+3];
  if((q.connected&&!(flags&2))||(q.coconnected&&!(flags&4))||((flags&8)?!q.primitive:!q.imprimitive)||(q.nonhomogeneous&&(flags&16)))return "excluded";
  if(!(cm&q.classMask))return cm&128?"unknown":"excluded";
  if(q.mode==="host")return "candidate";
  if(q.querySize!==null&&q.querySize<q.required)return "excluded";
  if(!(flags&1))return "unknown";
  const required=q.querySize??q.required;
  if(max<required)return min>required?"unknown":"negative";
  return q.querySize===null&&q.coherence==="all"?"match":"candidate";
}

function scanIndex(index,q){
  require(index instanceof Uint8Array&&index.length%5===0,"bad index");
  const counts={match:0,candidate:0,negative:0,excluded:0,unknown:0},ids=[];
  for(let i=0;i<index.length/5;i++){const s=screen(index,i,q);counts[s]++;if(s==="match"||s==="candidate")ids.push(i);}
  return {counts,ids};
}
// A result set is a union of intervals of row identifiers. The index
// is sorted by filter properties, so ordinary browse queries typically
// need very few intervals, even if millions of graphs match.
function scanIndexRuns(index,q){
  require(index instanceof Uint8Array&&index.length%5===0,"bad index");
  const counts={match:0,candidate:0,negative:0,excluded:0,unknown:0},runs=[];
  let i=0,total=0;
  const n=index.length/5;
  while(i<n){
    const p=i*5;let end=i+1;
    // All current screen decisions depend only on the first four bytes.
    // Valency is stored in byte five but not a filter in this query path.
    while(end<n){const j=end*5;if(index[j]!==index[p]||index[j+1]!==index[p+1]||index[j+2]!==index[p+2]||index[j+3]!==index[p+3])break;end++;}
    const s=screen(index,i,q),length=end-i;counts[s]+=length;
    if(s==="match"||s==="candidate"){
      const k=runs.length-3;
      if(k>=0&&runs[k]+runs[k+1]===i)runs[k+1]+=length;
      else runs.push(i,length,total);
      total+=length;
    }
    i=end;
  }
  return {counts,runs:Uint32Array.from(runs),total};
}
function indexAt(runs,offset){
  require(runs instanceof Uint32Array&&runs.length%3===0&&Number.isSafeInteger(offset)&&offset>=0,"bad result range");
  let lo=0,hi=runs.length/3;
  while(lo<hi){const m=(lo+hi)>>>1;if(runs[3*m+2]<=offset)lo=m+1;else hi=m;}
  const p=3*(lo-1);
  require(p>=0&&offset-runs[p+2]<runs[p+1],"result offset outside range");
  return runs[p]+offset-runs[p+2];
}
export {graphOrder,inducedCode,encodeSelection,decodeSelection,packRecord,unpackRecord,filterEntry,screen,scanIndex,scanIndexRuns,indexAt};
