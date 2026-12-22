import assert from 'node:assert/strict';
import {simulation,graphTemplate} from './eppa-launch.mjs';
import {drawResearchCampus} from './eppa-launch-cabaret.mjs';
import {createSnowfall} from './eppa-launch-snow.mjs';
import {christmasKeyMatcher,christmasStage,createChristmas,drawChristmas,christmasScoreBetween,CHRISTMAS_END,GIFTS,GIFT_POOLS,christmasGifts} from './eppa-launch-christmas.mjs';
for(const spelling of ['chrismas','christmas','CHRISTMAS']){
 const match=christmasKeyMatcher();let results=[...spelling].map((k,i)=>match(k,i*100));
 assert.equal(results.filter(Boolean).length,1);assert.equal(results.at(-1),true);
}
const match=christmasKeyMatcher();
assert(![...'chrism'].some((k,i)=>match(k,i*100)));assert(!match('a',3500));assert(!match('s',3600));
for(const W of [360,800,1800]){
 const snow=createSnowfall(W,645);
 assert(snow.flakes.length>92);assert(snow.bins.every(x=>x===0));assert.equal(snow.landed,0);
 const old=snow.flakes.slice(),coords=old.map(f=>[f.x,f.y]);
 snow.advanceTo(.1);
 for(let i=0;i<old.length;i++){assert(old[i].x>coords[i][0]);assert(old[i].y>coords[i][1]);assert(old[i].y-coords[i][1]<4.2);}
 snow.advanceTo(7);assert(snow.landed>0);assert(snow.bins.some(x=>x>0));
 const m=snow.deposited,b=snow.bins.slice();snow.advanceTo(12);
 assert(snow.deposited>m);assert(snow.bins.every((x,i)=>x>=b[i]));
 const w=createChristmas(W,700,645),stages=new Set(),words=new Set();
 let depth=0;const finite=(...args)=>{assert(args.every(Number.isFinite));};
 const ctx=new Proxy({globalAlpha:1,save(){depth++;},restore(){assert(depth>0);depth--;},createLinearGradient(){return {addColorStop(){}};},measureText(s){return {width:String(s).length*6}},fillText(s,...p){words.add(s);finite(...p);},moveTo:finite,lineTo:finite,translate:finite,scale:finite,arc:finite,ellipse:finite,fillRect:finite,strokeRect:finite,rotate:finite,quadraticCurveTo:finite},{get(o,k){return k in o?o[k]:()=>{};}});
 const campus=simulation(W,700,82),deps={line:(a,b,c,d)=>finite(a,b,c,d),poly:p=>p.forEach(q=>finite(...q)),circle:(a,b,c)=>finite(a,b,c),text:(s,x,y,z)=>{words.add(s);finite(x,y,z);},roman:n=>String(n),graphTemplate,drawRocket:()=>{},sceneryOnly:true};
 drawResearchCampus(ctx,campus,deps);assert.equal(depth,0);assert(words.has('ROCKET WORKSHOP'));assert(words.has('Overleaf'));assert(!words.has('Sofia'));
 for(let t=0;t<CHRISTMAS_END;t+=.5){w.step(t-w.t);stages.add(christmasStage(t)[0]);drawChristmas(ctx,w);assert.equal(depth,0);}
 // Observe depth ordering directly: a back dancer is drawn before the tree's label, a front dancer after it.
 w.t=33;const order=[];const prior=ctx.fillText;ctx.fillText=(s,...p)=>{order.push(s);prior(s,...p);};drawChristmas(ctx,w);ctx.fillText=prior;
 const tree=order.indexOf('Vánoční stromeček');const people=['Sofia','Honza','DBW','Peter','Řehořek','Jařík','Petra'];assert(people.some(n=>order.indexOf(n)<tree));assert(people.some(n=>order.indexOf(n)>tree));
 assert.deepEqual([...stages],['snow','battle','arrival','carol','guitar','cello','clarinet','sad','comet','give','gift','farewell']);
 for(const name of ['Sofia','Honza','Jařík','Petra','Řehořek','Erdős','Euler','Gauss','Secretary','Vánoční stromeček'])assert(words.has(name),name);
 for(const [name] of GIFTS)assert(words.has(name+' · HURRAH!'),name);
 words.clear();w.t=115;drawChristmas(ctx,w);for(const [name] of GIFTS)assert(words.has(name+' · HURRAH!'),name);
 for(const name of ['Erdős','Euler','Gauss'])assert(words.has(name));
}
const events=christmasScoreBetween(-1,CHRISTMAS_END);
for(const [kind,start,end] of [['voice',27,43],['guitar',43,55],['cello',55,67],['clarinet',67,79],['star',81,105],['pad',81,105]]){
 const notes=events.filter(e=>e.kind===kind&&e.time>=start&&e.time<end);assert(notes.length>=(kind==='pad'?9:12),kind);
}
assert(events.every(e=>e.time>=0&&e.time<CHRISTMAS_END&&e.duration>0));
for(let t=0;t<CHRISTMAS_END;t+=.1)assert(events.some(e=>e.time<=t+1e-8&&e.time+e.duration>=t),`musical gap at ${t}`);
assert.equal(christmasStage(81)[0],'comet');
for(const [name,pool] of GIFT_POOLS){const values=new Set(Array.from({length:100},(_,i)=>christmasGifts(i*98413+17).find(x=>x[0]===name)[1]));assert.equal(values.size,pool.length,name);}
// All distinct gift titles are chosen once per show and never change during it.
const first=createChristmas(360,700,645,1);const before=JSON.stringify(first.gifts);first.step(114);assert.equal(JSON.stringify(first.gifts),before);

console.log('Christmas secret keyboard trigger, dense drifting precipitation with physical landings, all musical scenes, gift recipients and complete choreography verified.');
