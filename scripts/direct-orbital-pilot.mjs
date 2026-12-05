// Compute ordinary EPPA from graph6 + exact native full automorphism group.
// The old data is consulted only by the independent verification pass.
// An unclosed action or an intrinsic budget exception is explicitly unresolved.
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import {pathToFileURL} from 'node:url';
import {resolve} from 'node:path';
import {spawnSync} from 'node:child_process';
import {performance} from 'node:perf_hooks';
import {openOrbital} from '../webapp/orbital-reader.mjs';
import {makeNormalizer} from './orbital-normalizer.mjs';
import {intrinsicTemplates,IntrinsicBudget} from '../webapp/orbital-intrinsic.mjs';
import {graphMask,graphFromMask,witnesses,prepareTemplates,canonicalSelection,lex,identity} from '../webapp/orbital-recipes.mjs';
import {decode,mask,imageMask,validGenerator} from '../webapp/core.mjs';
import {relabel} from '../webapp/compact-pairs.mjs';
const [root,graphIndex,actionIndex,out,frozen]=process.argv.slice(2);assert(root&&graphIndex&&actionIndex&&out);
const result=[];
for(const n of [32,36,38]){
  const reader=await openOrbital(pathToFileURL(resolve(root,'full'+n,'manifest.json')),async u=>new Response(await fs.readFile(u)));
  const input=[],ids=new Set(),seen=new Set();
  for(let i=0;i<4096;i++)ids.add(2*Math.floor(i*(reader.manifest.groups-1)/4095));
  // Every action, including rare ones; one graph per complementary pair.
  for(const c of reader.manifest.chunks)if(!seen.has(c.action)){seen.add(c.action);ids.add(2*c.first);}
  for(const id of ids){const ref=await reader.detail(id),p=identity(n);let state=(id+1234567)>>>0;
    for(let j=n-1;j>0;j--){state=(Math.imul(state,1664525)+1013904223)>>>0;const k=state%(j+1);[p[j],p[k]]=[p[k],p[j]];}
    const graph6=relabel(ref.host_graph6,p);input.push({id,graph6,p,ref});
  }
  // Pass graph6 only into native group computation. No source generators,
  // witness sets or action dictionary are supplied to the direct solver.
  const t0=performance.now(),normalizer=makeNormalizer(actionIndex),computed=[],tables=new Map();let indexMs=0,tableMs=0,regular=0,small=0,unresolved=0;
  for(let off=0;off<input.length;off+=256){const batch=input.slice(off,off+256),t=performance.now();
    const p=spawnSync(graphIndex,[],{input:batch.map(x=>x.graph6).join('\n')+'\n',encoding:'utf8',maxBuffer:64*1024*1024,timeout:120000});assert.equal(p.status,0,p.stderr);
    const rows=p.stdout.trim().split('\n').map(JSON.parse);assert.equal(rows.length,batch.length);indexMs+=performance.now()-t;
    for(const [i,x] of rows.entries()){assert.equal(x.graph6,batch[i].graph6);assert(x.generators.every(g=>validGenerator(decode(x.graph6),g)));
      const {action:a,order,back}=normalizer.normalize(n,x.generators),m=graphMask(a,x.graph6,order);
      assert.equal(graphFromMask(a,m),relabel(x.graph6,order));
      if(!tables.has(a.key)){const start=performance.now();let entry;
        if(a.mode===0)entry={status:'regular'};
        else if(!a.all)entry={status:'unresolved',reason:'not explicitly closed'};
        else try{const t=intrinsicTemplates(a,{maxSteps:3_000_000,maxCandidates:200_000});
          if(t.masks.length>12000)throw new IntrinsicBudget('Template table too large');
          a.templates=t.masks;a.prepared=prepareTemplates(a,t.masks);entry={status:'small',templates:t.masks.length};
        }catch(e){if(!(e instanceof IntrinsicBudget))throw e;entry={status:'unresolved',reason:e.message};}
        tables.set(a.key,entry);tableMs+=performance.now()-start;
      }
      const table=tables.get(a.key);
      if(table.status==='unresolved'){unresolved++;computed.push({status:'unresolved',a,m,back,reason:table.reason});continue;}
      if(table.status==='regular')regular++;else small++;
      computed.push({status:'complete',a,m,back,ws:witnesses(a,m)});
    }
  }
  const solveMs=performance.now()-t0;
  // Independent reference comparison, outside the measured direct path.
  let verified=0,orbits=0;
  for(const [i,q] of computed.entries())if(q.status==='complete'){
    const {a,back,ws}=q,{ref,p}=input[i],pInv=[];p.forEach((v,j)=>pInv[v]=j);
    const transported=ref.witnesses.map(w=>canonicalSelection(a,imageMask(mask(w.selected_vertices),pInv.map(v=>back[v])))).sort(lex);
    assert.deepEqual(ws,transported,'Direct intrinsic EPPA table differs from certified source at '+n+'/'+input[i].id);verified++;orbits+=ws.length;
  }
  // Bounded fallback test: at most 24 unresolved groups per order, preferring
  // distinct full actions. Only graph6 enters the frozen solver; comparison is
  // independent, by exact set orbit (bounded for large actions).
  const fallback={attempted:0,verified:0,timeouts:0,errors:0,orbitBudget:0,elapsedMs:0};
  if(frozen){
    const todo=[],seenActions=new Set();
    for(const [i,q] of computed.entries())if(q.status==='unresolved'&&!seenActions.has(q.a.key)&&todo.length<24){
      seenActions.add(q.a.key);todo.push(i);
    }
    for(const [i,q] of computed.entries())if(q.status==='unresolved'&&!todo.includes(i)&&todo.length<24)todo.push(i);
    const queries=todo.map(i=>{
      const h=input[i].graph6,{a,m}=computed[i];
      // Complementation preserves the entire maximal EPPA orbit list.
      const edges=a.pairs.reduce((s,P,j)=>s+((m>>BigInt(j))&1n?P.length:0),0);
      return {id:i,graph6:edges>n*(n-1)/4?relabel(h,identity(n),true):h};
    });
    // Use the original query labelling, even for the complement.
    const start=performance.now(),p=spawnSync('python3',['scripts/direct-orbital-fallback.py',frozen],{input:JSON.stringify(queries),encoding:'utf8',timeout:240000,maxBuffer:64*1024*1024});
    assert.equal(p.status,0,p.stderr);fallback.elapsedMs=performance.now()-start;
    const rows=p.stdout.trim().split('\n').filter(Boolean).map(JSON.parse);
    assert.equal(rows.length,todo.length);
    for(const [j,r] of rows.entries()){
      assert.equal(r.id,todo[j]);fallback.attempted++;
      if(r.status==='timeout'){fallback.timeouts++;continue;}
      if(r.status!=='complete'){fallback.errors++;continue;}
      const {a,back}=computed[r.id],{ref,p}=input[r.id],pInv=[];p.forEach((v,j)=>pInv[v]=j);
      const expected=ref.witnesses.map(w=>canonicalSelection(a,imageMask(mask(w.selected_vertices),pInv.map(v=>back[v])))).sort(lex);
      const actual=r.selections.map(S=>canonicalSelection(a,imageMask(mask(S),back))).sort(lex);
      assert.equal(actual.length,expected.length,'Fallback maximal orbit count differs');
      if(a.all){assert.deepEqual(actual,expected);fallback.verified++;continue;}
      const remaining=new Set(actual);assert.equal(remaining.size,actual.length);
      let budgetExhausted=false;
      for(const S of expected){
        let hit=null;
        const todo=[S],seen=new Set(todo);
        for(const x of todo){
          if(remaining.has(x)){hit=x;break;}
          for(const g of a.gs){const y=imageMask(x,g);if(!seen.has(y)){seen.add(y);todo.push(y);}}
          if(todo.length>100000){budgetExhausted=true;break;}
        }
        if(budgetExhausted)break;
        assert(hit!==null,'Fallback witness orbit differs');remaining.delete(hit);
      }
      if(budgetExhausted){fallback.orbitBudget++;continue;}
      assert.equal(remaining.size,0);fallback.verified++;
    }
    console.log('DIRECT_FALLBACK_PILOT',JSON.stringify({order:n,...fallback}));
  }
  assert.equal(verified+unresolved,input.length);
  const r={order:n,groups:input.length,actions:tables.size,regular,small,unresolved,verified,witnessOrbits:orbits,solveMs,indexMs,tableMs,normalizer:normalizer.stats(),graph6Only:true,fallback};result.push(r);console.log('DIRECT_ORBITAL_PILOT_VERIFIED',JSON.stringify(r));
}
await fs.writeFile(out,JSON.stringify({schema:'eppa-direct-orbital-pilot-v1',results:result},null,2)+'\n');
