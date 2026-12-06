// Read-only search of complete, already certified host records; no solver invocation.
import fs from 'node:fs';
import path from 'node:path';
import zlib from 'node:zlib';
import readline from 'node:readline';
import assert from 'node:assert/strict';
import {decode} from '../webapp/core.mjs';
import {classTable,canonicalGraph6,smallMask,graph6For,twinClasses,visitSubsets,complementRepresentatives} from '../webapp/eppa-numbers-model.mjs';
const [root,out,budget='300']=process.argv.slice(2),t=classTable(6),rep=complementRepresentatives(6);
const targets=new Set(['E}??','E{_?','E^o?','EKa?','EJY?','E}o?','ETr?']);
assert([...targets].every(g=>rep.get(g)===g));
const summary=JSON.parse(fs.readFileSync(path.join(root,'summary.json'),'utf8'));
assert.equal(summary.order,42);assert.equal(summary.archive_md5,'29d55f2cb65895f68561e5b8889a34dd');
const start=performance.now(),deadline=start+Number(budget)*1000,seen=new Set(),found={},scanned=[];
let records=0,large=0,stopped=false;
function save(){fs.writeFileSync(out,JSON.stringify({checkpoint:{pass:summary.pass,complete_graphs:summary.complete_graphs,source_archive_sha256:summary.source_archive_sha256},records,large,distinctSelections:seen.size,scanned,found,stopped,elapsed_seconds:(performance.now()-start)/1000},null,2)+'\n');}
for(const s of [...summary.strata].reverse()){
 const dir=path.join(root,'degree'+String(s.degree).padStart(2,'0'));
 const files=fs.readdirSync(dir).filter(x=>/^shard\d+\.jsonl\.gz$/.test(x)).sort();
 let count=0;
 for(const f of files){
  if(performance.now()>deadline||targets.size===0){stopped=true;break;}
  const stream=fs.createReadStream(path.join(dir,f)).pipe(zlib.createGunzip());
  const rl=readline.createInterface({input:stream,crlfDelay:Infinity});
  let k=0;
  for await(const line of rl){
   if(performance.now()>deadline||targets.size===0){stopped=true;rl.close();stream.destroy();break;}
   const row=JSON.parse(line);assert.equal(row.order,42);assert.equal(row.status,'complete');
   records++;count++;k++;
   let host=null;
   for(const w of row.witnesses){
    if(w.selected_vertices.length<6||seen.has(w.subgraph_graph6))continue;
    large++;
    const A=decode(w.subgraph_graph6);assert.equal(A.length,w.selected_vertices.length);
    const groups=twinClasses(A);
    visitSubsets(groups,6,vs=>{
      if(performance.now()>deadline){stopped=true;return true;}
      const code=graph6For(6,t.canon[smallMask(A,vs)]),key=rep.get(code);
      if(targets.has(key)){
       const v=vs.map(i=>w.selected_vertices[i]).sort((a,b)=>a-b);
       host??=decode(row.host_graph6);assert.equal(host.length,42);
       assert.equal(graph6For(6,t.canon[smallMask(host,v)]),code);
       found[key]={order:42,host_graph6:row.host_graph6,selected_vertices:v,graph6:code,degree:s.degree,shard:f};
       targets.delete(key);console.log('POSITIVE',key,JSON.stringify(found[key]));save();
      }return targets.size===0;
    });
    if(!stopped)seen.add(w.subgraph_graph6);
    if(stopped||!targets.size)break;
   }
   if(stopped||!targets.size){rl.close();stream.destroy();break;}
  }
  console.log('SHARD',s.degree,f,k,'records',records,'distinct selections',seen.size);
  save();if(stopped||!targets.size)break;
 }
 if(!stopped&&targets.size>0)assert.equal(count,2*s.complete_pairs);
 scanned.push({degree:s.degree,records:count,expected:2*s.complete_pairs,complete:count===2*s.complete_pairs});
 save();if(stopped||targets.size===0)break;
}
save();console.log(JSON.stringify({records,large,found,stopped,scanned}));
