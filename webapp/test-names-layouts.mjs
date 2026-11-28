import assert from 'node:assert/strict';
import fs from 'node:fs';
import {decode,encode,edgeList,findInduced,budget} from './core.mjs';
import {NamedGraphs,graphLayout,basicName,components} from './layouts.mjs';
const data=JSON.parse(fs.readFileSync(process.argv[2],'utf8')),named=new NamedGraphs(data);
assert.equal(data.schema,'eppa-named-graphs-v1');
assert(data.models.length>300);assert(Object.keys(data.hosts).length>100);
const check=P=>{
  assert(P.length>0);
  assert(P.every(p=>Number.isFinite(p.x)&&Number.isFinite(p.y)&&p.x>=21.99&&p.x<=298.01&&p.y>=21.99&&p.y<=238.01));
  assert.equal(new Set(P.map(p=>p.x.toFixed(5)+','+p.y.toFixed(5))).size,P.length);
};
const model=name=>data.models.find(m=>m.name===name);
for(const name of ['Petersen graph','Heawood graph','Dodecahedral graph','Coxeter graph','Icosahedral graph','Clebsch graph','Schläfli graph','Rook graph R4','Shrikhande graph','Hypercube Q5','Odd graph O4','Triangular graph T(9)']){
  const m=model(name);assert(m,name);
  const A=decode(m.code),info=named.recognize(A);assert.equal(info.name,name);
  const P=graphLayout(A,'auto',{template:info.coords});check(P.points);
  assert.deepEqual(graphLayout(A,'auto',{template:info.coords}).points,P.points);
  if(m.coords)assert.equal(P.method,'Standard graph layout');
}
assert.equal(model('Petersen graph').hog,660);assert.equal(model('Heawood graph').hog,1154);
for(const [code,row] of Object.entries(data.hosts)){
  const A=decode(code),m=data.models[row.model],info=named.host(code,A),Q=decode(m.code);
  assert.equal(info.name,m.name);
  assert(Q.every((r,i)=>r.every((v,j)=>v===A[row.map[i]][row.map[j]])));
  if(info.coords)check(graphLayout(A,'auto',{template:info.coords}).points);
}
const cyc=Array.from({length:7},(_,i)=>Array.from({length:7},(_,j)=>[1,6].includes((i-j+7)%7)));
const rel=[0,4,1,6,2,5,3],A=rel.map(i=>rel.map(j=>cyc[i][j])),p=graphLayout(A);
assert.equal(p.method,'Cycle order');check(p.points);
const lengths=edgeList(A).map(([u,v])=>Math.hypot(p.points[u].x-p.points[v].x,p.points[u].y-p.points[v].y));
assert(Math.max(...lengths)-Math.min(...lengths)<1e-6);
const dis=Array.from({length:12},(_,i)=>Array.from({length:12},(_,j)=>i!==j&&Math.floor(i/4)===Math.floor(j/4)));
assert.equal(graphLayout(dis).method,'Connected components');
check(graphLayout(dis).points);
const rook=decode(model('Rook graph R4').code),shr=decode(model('Shrikhande graph').code);
assert.equal(named.recognize(rook).name,'Rook graph R4');
assert.equal(named.recognize(shr).name,'Shrikhande graph');
for(const mode of ['auto','circle','rows','grid','blocks','force'])check(graphLayout(shr,mode).points);
const P32=graphLayout(decode(model('Hypercube Q5').code),'auto');check(P32.points);
console.log('Exact graph names and transported coordinates, equal-parameter SRG distinction, standard and structural layouts passed.');
