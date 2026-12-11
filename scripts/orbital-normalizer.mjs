// Node-only bridge to the independent, coloured-incidence canonicalizer.
// The web decoder itself has no native dependencies.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {transversals,orbitals,transportPartition,inverse,compose,permutationKey,permutation,createAction,graphMask,lex,identity,bit,pairPos} from '../webapp/orbital-recipes.mjs';
export function makeNormalizer(binary,{maxTransientKeys=Infinity}={}){
  const cache=new Map(),partitionCache=new Map(),actions=new Map();
  let calls=0,hits=0;
  function canon(n,part){
    const old=partitionCache.get(part.key);if(old)return old;
    const r=spawnSync(binary,[],{input:n+' '+part.pairs.length+' '+part.key+'\n',encoding:'utf8',timeout:30000,maxBuffer:2**20});
    if(r.error)throw r.error;
    assert.equal(r.status,0,r.stderr);
    const out=JSON.parse(r.stdout);
    assert(permutation(out.vertices,n));
    assert.equal(transportPartition(part.ids,out.vertices),out.key,'Wrong canonical partition map');
    for(const [p,q] of out.normalizer){
      assert(permutation(p,n)&&permutation(q,part.pairs.length));
      for(let j=1;j<n;j++)for(let i=0;i<j;i++)
        assert.equal(out.key.charCodeAt(pairPos(p[i],p[j]))-63,q[out.key.charCodeAt(pairPos(i,j))-63],'Wrong normalizer generator');
    }
    calls++;if(partitionCache.size>=maxTransientKeys)partitionCache.clear();partitionCache.set(part.key,out);return out;
  }
  function normalize(n,gs){
    // BFS labels rapidly remove most differences in source labellings;
    // every remaining cache miss is canonically resolved, not guessed.
    const bfs=transversals(n,gs).order,back=inverse(bfs);
    const normalized=gs.map(g=>bfs.map(v=>back[g[v]])).sort((a,b)=>lex(permutationKey(a),permutationKey(b)));
    const raw=normalized.map(permutationKey).join('');
    let entry=cache.get(raw);
    if(!entry){
      const part=orbitals(n,normalized),c=canon(n,part),rev=inverse(c.vertices);
      let action=actions.get(c.key);
      const generators=normalized.map(g=>c.vertices.map(v=>rev[g[v]]));
      if(!action){
        action=createAction(n,generators);
        assert.equal(action.key,c.key);
        action.normalizer=c.normalizer;action.records=[];action.templatesSet=new Set();
        if(action.all)action.fullKeys=new Set(action.all.map(permutationKey));
        actions.set(c.key,action);
      }else{
        assert.equal(action.n,n);
        // Full actions are exactly the colour-preserving groups of their
        // orbital partitions; in small groups independently check membership.
        if(action.all)assert(generators.every(g=>action.fullKeys.has(permutationKey(g))),'Canonical key merged different full actions');
        assert.equal(orbitals(n,generators).key,action.key,'Transported orbital partition differs');
      }
      entry={map:c.vertices,action};if(cache.size>=maxTransientKeys)cache.clear();cache.set(raw,entry);
    }else hits++;
    const order=entry.map.map(v=>bfs[v]);
    return {action:entry.action,order,back:inverse(order)};
  }
  return {normalize,actions,stats:()=>({canonicalizations:calls,cachedBFSKeys:cache.size,bfsHits:hits,actions:actions.size})};
}
function moveMask(m,p){
  let x=0n;for(let i=0;i<p.length;i++)if(bit(m,i))x|=1n<<BigInt(p[i]);return x;
}
// Exact lookup under the orbital normalizer. Only query masks need to be
// traversed. A large orbit is explicitly unresolved under the test budget.
export function locateMask(a,m,has,cap=100000){
  const todo=[{m,p:identity(a.n)}],seen=new Set([m]);
  for(const u of todo){
    const hit=has(u.m);if(hit!==undefined)return {hit,vertexMap:u.p,examined:seen.size};
    for(const [p,q] of a.normalizer){
      const next=moveMask(u.m,q);
      if(!seen.has(next)){
        seen.add(next);if(seen.size>cap)throw Error('Normalizer lookup budget exhausted');
        todo.push({m:next,p:compose(p,u.p)});
      }
    }
  }
  return null;
}
