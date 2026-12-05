// Lossless labelled orbital codec: graph strings are represented by an
// orbital partition, a mask and a labelling. All other fields remain exact.
import {graphFromMask,permutation} from './orbital-recipes.mjs';
import {relabel} from './compact-pairs.mjs';
function require(ok,msg){if(!ok)throw Error(msg);}
export function dictionary(n,keys){
  require(Array.isArray(keys)&&new Set(keys).size===keys.length,'Invalid labelled orbital dictionary');
  return keys.map(key=>{
    require(typeof key==='string'&&key.length===n*(n-1)/2,'Invalid labelled action partition');
    const ids=Array.from(key,c=>c.charCodeAt(0)-63),r=Math.max(-1,...ids)+1;
    require(r>=1&&r<n&&ids.every(x=>x>=0&&x<r)&&new Set(ids).size===r,'Invalid labelled orbital colours');
    return {n,ids,pairs:Array(r)};
  });
}
export function decodeLabelledGraph(code,actions){
  if(typeof code==='string'||code===0||code===1||code===null||code===undefined)return code;
  require(Array.isArray(code)&&code.length===3,'Invalid labelled orbital token');
  const [i,hex,p]=code,a=actions[i];
  require(Number.isInteger(i)&&a&&typeof hex==='string'&&/^[0-9a-f]+$/.test(hex),'Invalid labelled recipe');
  const h=graphFromMask(a,BigInt('0x'+hex));
  if(p===null)return h;
  require(typeof p==='string','Invalid orbital labelling');
  const order=Array.from(p,c=>c.charCodeAt(0)-63);
  require(permutation(order,a.n),'Invalid orbital labelling');return relabel(h,order);
}
// Enumerate only the graph6-bearing fields, never selection masks or
// annotations, whose original byte-for-byte values must remain untouched.
export function transformLabelledRow(row,paired,fn){
  function raw(r){
    for(const k of ['host_graph6','canonical_graph6','complement_graph6','computed_from'])if(Object.hasOwn(r,k))r[k]=fn(r[k]);
  }
  function record(p){
    if(p[0]===0)raw(p[1]);
    else {require(p[0]===1&&p.length===14,'Invalid record tag');for(const i of [1,2,7,9])p[i]=fn(p[i]);}
  }
  if(!paired){record(row);return row;}
  const q=row[1];
  if(q[0]===0){record(q[1]);record(q[2]);}
  else if(q[0]===1)record(q[2]);
  else if(q[0]===2)q[1].forEach(raw);
  else if(q[0]===3)record(q[1]);
  else if(q[0]===4)raw(q[1]);
  else throw Error('Unknown labelled group tag');
  return row;
}
