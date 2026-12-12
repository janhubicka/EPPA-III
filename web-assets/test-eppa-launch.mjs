import assert from 'node:assert/strict';
import {createResearchDirector} from './eppa-launch-research.mjs';
import {CABARET_COUNTS,drawResearchCampus} from './eppa-launch-cabaret.mjs';
import {simulation} from './eppa-launch.mjs';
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
console.log('Campus choreography and lower fireworks verified.');
