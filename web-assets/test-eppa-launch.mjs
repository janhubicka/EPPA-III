import assert from 'node:assert/strict';
import {createResearchDirector} from './eppa-launch-research.mjs';
import {CABARET_COUNTS,drawResearchCampus,drawCabaret} from './eppa-launch-cabaret.mjs';
import {simulation,graphTemplate} from './eppa-launch.mjs';
assert.deepEqual(CABARET_COUNTS,{math:12,joke:44});
// Exercise every scene at several animation phases without a browser.
// In particular the old fallback scenes must not swallow new indices.
const titles=new Set();
for(const W of [360,1200])for(const kind of ['math','joke'])for(let index=0;index<CABARET_COUNTS[kind];index++){
  for(const age of [42.1,44,47,50,52.2]){
    let depth=0;const strings=[];
    const dummy=()=>{};
    const ctx=new Proxy({save(){depth++},restore(){assert(depth>0);depth--},
      measureText(s){return {width:String(s).length*6}}},{
      get(o,key){return key in o?o[key]:dummy}
    });
    const world={W,H:700,ground:645,t:age,age,researchStart:42,assemblyStart:94,
      volume:3,research:{order:Array(5).fill({kind,index})}};
    const finite=(...v)=>assert(v.every(Number.isFinite));
    drawCabaret(ctx,world,{line:(x,y,a,b)=>finite(x,y,a,b),poly:p=>p.forEach(q=>finite(...q)),
      circle:(x,y,r)=>{finite(x,y,r);assert(r>=0)},text:(s,x,y,z)=>{finite(x,y,z);assert(z>0);strings.push(s)},
      roman:n=>String(n),graphTemplate});
    assert.equal(depth,0,'Unbalanced canvas state');
    assert(strings.length>1);
    if(W===360&&age===44){assert(!titles.has(strings[0]),strings[0]);titles.add(strings[0]);}
  }
}
assert.equal(titles.size,56);
assert(!titles.has("Malá Strana versus Karlín"),"Temporarily disabled sketch reached the public deck");
assert(titles.has("Jumbík's UPS firewall"),"Neighbouring sketch must remain enabled");
// Cross-check the exact illustrative graph data.
const tri=graphTemplate("Triangular T(5)");
assert.equal(tri.points.length,10);assert.equal(tri.edges.length,30);
const sch=graphTemplate("Schläfli"),a=[0,1,2,3,4],b=[6,7,8,11,24];
const adj=(i,j)=>sch.edges.some(([x,y])=>x===i&&y===j||x===j&&y===i);
for(const c of [a,b])for(const i of c)for(const j of c)if(i!==j)assert(adj(i,j));
assert.equal(a.flatMap(i=>b.filter(j=>adj(i,j))).length,6);
assert.deepEqual(sch.points.map((_,i)=>i).filter(i=>a.every(j=>adj(i,j))),[5]);
assert.equal(sch.points.map((_,i)=>i).filter(i=>b.every(j=>adj(i,j))).length,0);
// Across a complete shuffled deck, all new scene indices are reachable.
const deck=createResearchDirector(401,1200,CABARET_COUNTS);
const seen={math:new Set(),joke:new Set()};
for(let v=3;v<18;v++){
  const p=deck.next(42,94,910,v);
  assert.equal(p.order.filter(x=>x.kind==='math').length,2);
  assert.equal(p.order.filter(x=>x.kind==='joke').length,3);
  for(const s of p.order)seen[s.kind].add(s.index);
}
assert.equal(seen.math.size,12);assert.equal(seen.joke.size,44);
for(const W of [360,700,1200,1800])for(let seed=0;seed<16;seed++){
  const director=createResearchDirector(seed,W,CABARET_COUNTS);
  const p=director.next(42,94,W*.76,3);
  assert(p.visitor.begin>=60);
  assert.equal(p.visitorAt(59.999),null);
  assert.equal(p.visitorAt(94),null);
  const v=p.visitorAt(p.visitor.begin+(p.visitor.end-p.visitor.begin)*.58);
  assert(v.speak&&!v.walking&&v.x>0&&v.x<W);
  assert(p.visitorAt(p.visitor.begin+.01).walking);
  assert(p.visitorAt(p.visitor.end-.01).walking);
  assert.equal(new Set(p.antics.map(x=>x.kind)).size,2);
  for(const e of p.antics){
    assert(e.end<=94&&(e.end<=p.visitor.begin||e.begin>=p.visitor.end));
    const mid=(e.begin+e.end)/2,g=p.anticAt(mid);
    assert.equal(g.kind,e.kind);
    for(let i=0;i<5;i++){const q=p.position(i,mid);assert(q.x>=18&&q.x<=W-20);}
    if(e.kind==='proofreading'){
      assert(g.chase);
      const q=p.position(0,mid),other=p.position(1,mid);
      assert((other.x-q.x)*g.direction>20);
    }else assert(p.anticAt(e.begin+(e.end-e.begin)*.85).tame>.9);
  }
  assert.equal(p.anticAt(94),null);
}
const world=simulation(800,700,42);
world.setFireworkCeiling(210);
let shells=0,seenGraph=false;
for(let i=0;i<120*113;i++){
  world.step(1/120);
  for(const s of world.shells){assert(s.ty>=Math.min(world.ground-55,320));shells++;}
  if(world.stats.graphs>0)seenGraph=true;
}
assert(shells>0&&seenGraph&&world.stats.launches>=1);
console.log('56 enabled cabaret/proof scenes, shuffled decks, campus choreography and lower fireworks verified.');

