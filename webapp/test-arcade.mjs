import assert from 'node:assert/strict';
import {GRAPHS,cliqueCover,subconstituents,createGame,startGame,step,wakeDBW,wakePeter,spawnBeer,proofQuip,IDEAS,switchAtVertex,complementGraph,applyUpgrade,setPaused,drainEvents,POS,MAX_ENEMIES,WIDTH,HEIGHT} from './arcade-model.mjs';
function srg(g,n,k,lambda,mu){
  assert.equal(g.n,n);
  assert(g.neighbours.every(v=>v.length===k));
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    const common=g.neighbours[i].filter(v=>g.neighbours[j].includes(v)).length;
    assert.equal(common,g.neighbours[i].includes(j)?lambda:mu,g.name);
  }
}
srg(GRAPHS.clebsch,16,5,0,2);srg(GRAPHS.schlafli,27,16,10,8);
srg(GRAPHS.petersen,10,3,0,1);srg(GRAPHS.rook3,9,4,1,2);srg(GRAPHS.rook,16,6,2,2);
for(const g of Object.values(GRAPHS)){
  assert.equal(g.points.length,g.n);assert(g.edges.every(([u,v])=>0<=u&&u<v&&v<g.n));
  const ch=subconstituents(g);assert.equal(ch.reduce((n,x)=>n+x.n,0),g.n-1);
  for(const x of ch)assert(x.edges.every(([u,v])=>0<=u&&u<v&&v<x.n));
}
for(const g of Object.values(GRAPHS)){
  const c=complementGraph(g),z=switchAtVertex(g);
  assert.equal(c.edges.length+g.edges.length,g.n*(g.n-1)/2);
  assert.equal(z.neighbours[0].length,0);
  assert.deepEqual(complementGraph(c).edges,g.edges);
  for(let i=0;i<g.n;i++)for(let j=i+1;j<g.n;j++)assert.equal(z.neighbours[i].includes(j),g.neighbours[i].includes(j)!==(g.neighbours[0].includes(i)!==g.neighbours[0].includes(j)));
}
assert.equal(cliqueCover(2,3,true).n,12);assert.equal(cliqueCover(2,2,true,3).n,12);
let s=createGame(22);assert(startGame(s));assert.equal(s.wave,1);assert.equal(s.phase,'playing');assert.equal(s.remaining+s.enemies.length,6);
assert(setPaused(s,true));const before=JSON.stringify(s);step(s,.05,{attack:true,x:1});assert.equal(JSON.stringify(s),before);assert(setPaused(s,false));
s.player.x=POS.dbw.x;s.player.y=POS.dbw.y;assert(wakeDBW(s));assert(s.dbwAwake>10);assert.equal(wakeDBW(s),false);
s.player.x=POS.honza.x-20;s.player.y=POS.honza.y;s.player.attackCooldown=0;
step(s,.01,{attack:true});assert(s.nap>7);const remaining=s.remaining;
for(let i=0;i<30;i++)step(s,.05,{});
assert.equal(s.remaining,remaining);assert(drainEvents(s).some(e=>e.type==='bonk'));
// All three of Peter's breakthroughs, their real graph operations, and
// the cooldown prevent farming the same awakening. Use controlled state.
let p=createGame(202,{practice:true});startGame(p);
assert(!wakePeter(p),'cannot wake from across the room');
p.player.x=POS.peter.x;p.player.y=POS.peter.y;
const original=p.enemies.map(e=>e.graph);assert(wakePeter(p));assert.equal(p.idea,'switch');
assert(p.enemies.every((e,i)=>e.graph.n===original[i].n&&e.graph.neighbours[0].length===0));
assert(p.ideaTime===8&&p.peterCooldown===36&&p.ideasFound===1);
const score=p.score;assert(!wakePeter(p));assert.equal(p.score,score);
p.spawnTimer=100;const oldAge=p.enemies[0].age;step(p,.05,{});assert.equal(p.enemies[0].age,oldAge);
p.peterCooldown=0;assert(wakePeter(p));assert.equal(p.idea,'complement');
assert.deepEqual(p.enemies[0].graph.edges,complementGraph(switchAtVertex(original[0])).edges);
p.peterCooldown=0;p.enemies[0].kind='paired';p.enemies[0].partner=GRAPHS.petersen;p.enemies[0].hp=3;
assert(wakePeter(p));assert.equal(p.idea,'local');assert.equal(p.enemies[0].kind,'sub');assert.equal(p.enemies[0].partner,undefined);assert.equal(p.enemies[0].hp,1);assert.equal(p.ideasFound,3);
assert(drainEvents(p).filter(x=>x.type==='idea').length===3);
let r=createGame(8);startGame(r);r.spawnTimer=100;r.recitalCountdown=.01;r.peterCooldown=20;r.hangover=15;r.dbwAwake=0;
r.player.invulnerable=0;r.enemies[0].x=r.player.x;r.enemies[0].y=r.player.y;
step(r,.02,{});assert(r.recital>0&&r.recitals===1);assert(r.dbwAwake>20&&r.hangover===0&&r.ideaTime===12&&r.ideasFound===1);
const peacefulAge=r.enemies[0].age,peacefulRemaining=r.remaining,health=r.integrity,beerClock=r.beerCountdown;
r.idea=null;r.ideaTime=0;
for(let i=0;i<40;i++){r.player.x=r.enemies[0].x;r.player.y=r.enemies[0].y;step(r,.05,{});}
assert.equal(r.integrity,health);assert.equal(r.enemies[0].age,peacefulAge);assert.equal(r.remaining,peacefulRemaining);assert.equal(r.beerCountdown,beerClock);
assert(drainEvents(r).some(x=>x.type==='recital'));r.recital=.01;step(r,.02,{});assert.equal(r.recital,0);assert(r.recitalCountdown>=45);assert(drainEvents(r).some(x=>x.type==='recitalEnd'));
// Beer interception, actual arrival, finite overtime, hangover and music.
{
  const beer=createGame(91,{practice:true});startGame(beer);beer.recitalCountdown=1000;beer.spawnTimer=100;
  const mug=spawnBeer(beer,'honza');assert(mug);assert(!spawnBeer(beer,'dbw'));beer.player.x=mug.x;beer.player.y=mug.y;
  step(beer,.01,{attack:true});assert.equal(beer.beers.length,0);assert.equal(beer.beerStopped,1);assert.equal(beer.overtime,0);assert(drainEvents(beer).some(x=>x.type==='beerStop'));
  let delivery=spawnBeer(beer,'honza');delivery.x=POS.honza.x;delivery.y=POS.honza.y;beer.nap=6;beer.bonkCooldown=10;const pending=beer.remaining;
  step(beer,.01,{});assert(beer.overtime>11&&beer.nap===0&&beer.bonkCooldown===0);assert(beer.remaining>pending);assert.equal(beer.beerDelivered,1);
  beer.player.x=POS.honza.x-10;beer.player.y=POS.honza.y;beer.player.attackCooldown=0;step(beer,.01,{attack:true});assert(beer.nap>0&&beer.overtime===0);
  delivery=spawnBeer(beer,'dbw');delivery.x=POS.dbw.x;delivery.y=POS.dbw.y;beer.dbwAwake=14;step(beer,.01,{});assert(beer.hangover>17&&beer.dbwAwake===0);
  beer.player.x=POS.dbw.x;beer.player.y=POS.dbw.y;assert(!wakeDBW(beer));
  beer.recitalCountdown=.001;step(beer,.02,{});assert(beer.hangover===0&&beer.dbwAwake>20&&beer.ideasFound===1);
  assert(beer.enemies.filter(e=>e.kind==='primary').every(e=>e.boss||e.splitAfter<6));
  for(const [family,g] of Object.entries(GRAPHS)){const q=proofQuip({kind:'primary',family,graph:g},0);assert(q.ref&&q.href&&q.text);}
  assert(proofQuip({kind:'paired'},1).ref.includes('subconstituent'));
}
s=createGame(4,{practice:true});startGame(s);s.remaining=0;s.dbwAwake=0;s.enemies=s.enemies.slice(0,1);s.enemies[0].age=s.enemies[0].splitAfter;
step(s,.01,{});assert(s.enemies.every(e=>e.kind==='sub'));assert(s.enemies.length===2);
for(const e of s.enemies)e.age=e.splitAfter;step(s,.01,{});assert(s.enemies.every(e=>e.kind==='paired'&&e.partner&&e.hp===3));
assert(drainEvents(s).some(e=>e.type==='pair'));assert(s.splits===1&&s.pairings===2);
s.player.damage=3;let tries=0;
while(s.phase==='playing'&&tries++<20){const e=s.enemies[0];if(e){s.player.x=e.x;s.player.y=e.y;}s.player.attackCooldown=0;step(s,.01,{attack:true});}
assert.equal(s.phase,'upgrade');assert.equal(s.upgradeOptions.length,3);assert(s.score>0);assert(!applyUpgrade(s,'not an upgrade'));assert(applyUpgrade(s,s.upgradeOptions[0]));assert.equal(s.wave,2);
s=createGame(7);startGame(s);s.remaining=0;s.integrity=1;s.player.invulnerable=0;s.enemies[0].x=s.player.x;s.enemies[0].y=s.player.y;step(s,.01,{});assert.equal(s.phase,'gameover');
for(const seed of [0,1,71,999]){
  s=createGame(seed,{practice:true});startGame(s);
  for(let i=0;i<7200;i++){
    if(s.phase==='upgrade')applyUpgrade(s,s.upgradeOptions[0]);
    const e=s.enemies[0],x=e?Math.sign(e.x-s.player.x):0,y=e?Math.sign(e.y-s.player.y):0;
    step(s,1/30,{x,y,attack:true,dash:i%41===0,interact:true});
    assert(s.enemies.length<=MAX_ENEMIES);assert(s.beers.length<=1);assert(Number.isFinite(s.player.x)&&Number.isFinite(s.player.y));assert(s.player.x>=0&&s.player.x<=WIDTH&&s.player.y>=0&&s.player.y<=HEIGHT);
    assert(s.integrity>=0&&s.integrity<=s.maxIntegrity);
  }
  assert(s.wave>1,'waves must progress');assert(s.cleared>20);
}
const a=createGame(42),b=createGame(42);startGame(a);startGame(b);for(let i=0;i<600;i++){const input={x:Math.sin(i/40),y:Math.cos(i/37),attack:i%4===0};step(a,.025,input);step(b,.025,input);}assert.deepEqual(a,b);
console.log('ARCADE_MODEL: actual SRG parameters, subconstituents, sleeping producers, wake/bonk, evolution, upgrades, deterministic waves, Peter’s actual complement/switching/local ideas and cooldown, peaceful Chris recital and musical awakenings, moving beer interception/delivery/overtime/hangover, proof quips, pause, defeat, bounded swarm passed');
