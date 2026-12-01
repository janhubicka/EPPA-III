import assert from 'node:assert/strict';
import {GRAPHS,cliqueCover,subconstituents,createGame,startGame,step,wakeDBW,applyUpgrade,setPaused,drainEvents,POS,MAX_ENEMIES,WIDTH,HEIGHT} from './arcade-model.mjs';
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
assert.equal(cliqueCover(2,3,true).n,12);assert.equal(cliqueCover(2,2,true,3).n,12);
let s=createGame(22);assert(startGame(s));assert.equal(s.wave,1);assert.equal(s.phase,'playing');assert.equal(s.remaining+s.enemies.length,6);
assert(setPaused(s,true));const before=JSON.stringify(s);step(s,.05,{attack:true,x:1});assert.equal(JSON.stringify(s),before);assert(setPaused(s,false));
s.player.x=POS.dbw.x;s.player.y=POS.dbw.y;assert(wakeDBW(s));assert(s.dbwAwake>10);assert.equal(wakeDBW(s),false);
s.player.x=POS.honza.x-20;s.player.y=POS.honza.y;s.player.attackCooldown=0;
step(s,.01,{attack:true});assert(s.nap>7);const remaining=s.remaining;
for(let i=0;i<30;i++)step(s,.05,{});
assert.equal(s.remaining,remaining);assert(drainEvents(s).some(e=>e.type==='bonk'));
s=createGame(4,{practice:true});startGame(s);s.remaining=0;s.dbwAwake=0;s.enemies=s.enemies.slice(0,1);s.enemies[0].age=s.enemies[0].splitAfter;
step(s,.01,{});assert(s.enemies.every(e=>e.kind==='sub'));assert(s.enemies.length===2);
for(const e of s.enemies)e.age=e.splitAfter;step(s,.01,{});assert(s.enemies.every(e=>e.kind==='paired'&&e.partner&&e.hp===3));
assert(drainEvents(s).some(e=>e.type==='pair'));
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
    assert(s.enemies.length<=MAX_ENEMIES);assert(Number.isFinite(s.player.x)&&Number.isFinite(s.player.y));assert(s.player.x>=0&&s.player.x<=WIDTH&&s.player.y>=0&&s.player.y<=HEIGHT);
    assert(s.integrity>=0&&s.integrity<=s.maxIntegrity);
  }
  assert(s.wave>1,'waves must progress');assert(s.cleared>20);
}
const a=createGame(42),b=createGame(42);startGame(a);startGame(b);for(let i=0;i<600;i++){const input={x:Math.sin(i/40),y:Math.cos(i/37),attack:i%4===0};step(a,.025,input);step(b,.025,input);}assert.deepEqual(a,b);
console.log('ARCADE_MODEL: actual SRG parameters, subconstituents, sleeping producers, wake/bonk, evolution, upgrades, deterministic waves, pause, defeat, bounded swarm passed');
