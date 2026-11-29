// Independent exhaustive check, followed by comparison with the complete
// catalogue's maximal-subgraph and minimal-obstacle records.
import assert from 'node:assert/strict';
import {readFileSync,existsSync} from 'node:fs';
import {join} from 'node:path';
import {gunzipSync} from 'node:zlib';
import {decode,induced,edgeList,validGenerator,budget,checkSelected} from './core.mjs';
import {checkedObstacle,analyse,selectionKey} from './obstacle-model.mjs';
const site=process.argv[2];assert(site);
function read(path){
  const p=join(site,path);
  return existsSync(p)?readFileSync(p,'utf8'):gunzipSync(readFileSync(p+'.gz')).toString('utf8');
}
function allAutomorphisms(H){
  const P=[],G=[],used=new Set();
  function rec(){
    const u=P.length;
    if(u===H.length){G.push(P.slice());return;}
    for(let v=0;v<H.length;v++)if(!used.has(v)&&P.every((w,i)=>H[u][i]===H[v][w])){
      P.push(v);used.add(v);rec();P.pop();used.delete(v);
    }
  }
  rec();return G;
}
function eppa(H,S,group){
  let positive=true,partialMaps=0;
  function rec(i,D,E){
    if(i===S.length){
      partialMaps++;
      if(!group.some(p=>D.every((u,j)=>p[u]===E[j])))positive=false;
      return;
    }
    rec(i+1,D,E);
    for(const v of S)if(!E.includes(v)&&D.every((u,j)=>H[S[i]][u]===H[v][E[j]]))
      rec(i+1,[...D,S[i]],[...E,v]);
  }
  rec(0,[],[]);return {positive,partialMaps};
}
for(const name of ['strict','sensitive']){
  const e=checkedObstacle(name),H=e.H,n=e.n,group=allAutomorphisms(H);
  assert.equal(group.length,2*n);
  assert.deepEqual(new Set(group.map(p=>p.join(','))),new Set(e.group.map(p=>p.join(','))));
  const pad=String(n).padStart(2,'0');
  const row=read('catalogue/eppa'+pad+'.jsonl').trim().split('\n').map(JSON.parse).find(r=>r.host_graph6===e.code);
  assert(row&&row.status==='complete'&&row.minimum_vertices===1);
  const metadata=JSON.parse(read('analysis/filters'+pad+'.json'))[e.code];
  assert(metadata?.obstacle_shard);
  const index=JSON.parse(read('analysis/obstacles'+pad+'-'+metadata.obstacle_shard+'.json'))[e.code];
  assert(Array.isArray(index));
  const triples=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){
    const S=[i,j,k];if(edgeList(induced(H,S)).length!==1)continue;
    const answer=eppa(H,S,group);
    assert.equal(answer.partialMaps,22);
    assert.equal(checkSelected(row,S,budget(5000,1000000)).status,answer.positive?'yes':'no');
    for(let mask=0;mask<7;mask++)assert(eppa(H,S.filter((_,i)=>mask&(1<<i)),group).positive);
    triples.push({S,good:answer.positive});
  }
  assert.equal(triples.length,name==='strict'?12:21);
  assert.equal(triples.filter(t=>t.good).length,name==='strict'?0:7);
  const matchingIndex=index.filter(o=>o.selected_vertices.length===3&&edgeList(decode(o.subgraph_graph6)).length===1);
  assert.equal(matchingIndex.length,1);
  const o=matchingIndex[0];assert.equal(o.strict,e.expectedStrict);
  assert(!eppa(H,o.selected_vertices,group).positive);
  if(!o.strict){
    assert.equal(edgeList(induced(H,o.positive_vertices)).length,1);
    assert(eppa(H,o.positive_vertices,group).positive);
  }else assert(!o.positive_vertices?.length);
  for(const t of e.allowed){
    const a=analyse(e,t);
    assert.equal(a.good,name==='sensitive'&&t===4);
    assert.equal(a.good,eppa(H,a.S,group).positive);
    for(const [i,path] of a.paths.entries()){
      assert.equal(path[0],i===0?a.u:a.v);assert.equal(path.at(-1),a.w);
      for(let k=1;k<path.length;k++)assert(H[path[k-1]][path[k]]);
    }
    if(!a.good){
      assert(!group.some(p=>p[a.u]===a.v&&p[a.v]===a.u&&p[a.w]===a.w));
      assert(group.some(p=>selectionKey(o.selected_vertices.map(v=>p[v]))===selectionKey(a.S)));
    }else{
      assert(validGenerator(H,a.swap));assert(a.swap[a.u]===a.v&&a.swap[a.v]===a.u&&a.swap[a.w]===a.w);
    }
  }
  console.log('OBSTACLE_LESSON_VERIFIED',name,'copies',triples.length,'positive',triples.filter(t=>t.good).length,'complete minimal-obstacle index agrees');
}
