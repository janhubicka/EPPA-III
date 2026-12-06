import fs from 'node:fs';
import zlib from 'node:zlib';
import crypto from 'node:crypto';
import {classTable,graph6For,smallMask,twinClasses,visitSubsets} from './seven-class-model.mjs';
const [D,out]=process.argv.slice(2); if(!D||!out) throw Error('usage: invert-seven.mjs <catalogue folder> <output json>'); const t=classTable(7),found=new Map(),seen=new Set();
const meta=new Map(JSON.parse(fs.readFileSync(D+'/index.json')).orders.map(r=>[r.order,r]));
const decode=s=>{const n=s.charCodeAt(0)-63,a=Array.from({length:n},()=>Array(n).fill(0));let k=0;for(let j=1;j<n;j++)for(let i=0;i<j;i++,k++)a[i][j]=a[j][i]=((s.charCodeAt(1+(k/6|0))-63)>>(5-k%6))&1;return a;};
for(const n of fs.readdirSync(D).filter(s=>s.endsWith('.gz')).map(s=>parseInt(s)).sort((a,b)=>a-b)){
 const raw=zlib.gunzipSync(fs.readFileSync(D+'/'+n+'.gz')),r=meta.get(n);
 if(n!==24&&crypto.createHash('sha256').update(raw).digest('hex')!==r.sha256)throw Error('digest '+n);
 const rows=raw.toString().trim().split('\n').map(JSON.parse);
 if(rows.length!==r.hosts||new Set(rows.map(x=>x.host_graph6)).size!==r.hosts)throw Error('coverage '+n);
 for(const r of rows){
  if(r.status!=='complete'||r.minimum_vertices!==1)throw Error('incomplete '+n);
  for(const w of r.witnesses){
   const s=w.subgraph_graph6;if(w.selected_vertices.length<7||seen.has(s))continue;seen.add(s);
   const A=decode(s);if(A.length!==w.selected_vertices.length)throw Error('length');
   visitSubsets(twinClasses(A),7,vs=>{
    const m=t.canon[smallMask(A,vs)];
    if(!found.has(m)){
     const vertices=vs.map(i=>w.selected_vertices[i]);
     if(t.canon[smallMask(decode(r.host_graph6),vertices)]!==m)throw Error('embedding');
     found.set(m,{order:n,host:r.host_graph6,vertices});
    }
    return found.size===t.reps.length;
   });
  }
 }
 console.log(n,'covered',found.size);
}
const full=(1<<21)-1; for(const m of t.reps)if(found.get(m)?.order!==found.get(t.canon[m^full])?.order)throw Error('complement');
fs.writeFileSync(out,JSON.stringify(t.reps.map(m=>({mask:m,graph6:graph6For(7,m),complement:t.canon[m^full],certificate:found.get(m)??null}))));
