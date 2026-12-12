// Fictional EPPA celebration sketches. Procedural drawing only.
const mathematicalEpisodes=[["Moving pairs into G","§3 · More than half: move each pair into G, extend there, then transport back."],["The equality case","§3 · A missing edge orbit at exactly half forces a bipartition or blocks."],["Two triangles, different origins","§4 · In T(n), a star and a triangle both become K₃; their common intersections differ."],["Rooks ride a triangular graph","§4 · R₄ = L(K₄,₄) sits in T(8). 16 vertices in a 28-vertex witness."],["The two-point blocks","§5 · In the Taylor-double case, each block has two vertices and G selects one."],["Taylor double: parity survives","§2,5 · Switching toggles two edges of a triple or none; odd parity is unchanged."],["The separating transversal","§5 · Choose an EPPA transversal with t(a) ≠ t(b): complementary types then agree."],["Fix v, descend to the neighbours","§7 · Fixing v extends a local map and preserves both subconstituents."],["The minimal counterexample trap","§8 · One subconstituent is again large enough; induct, then eliminate the rank-3 families."]];
const episodes=[
 ["The finish-line theorem","Řehoř: I am already carrying you over the finish line!"],
 ["The imaginary SB invasion","Sam: one more row? Řehoř: compress the table!"],
 ["The FINAL-final-final version","DBW: a tiny correction. Řehořek: all 72 pages. Again."],
 ["Sofia vs. the subconstituents","Some graphs are not ready for their classification."],
 ["The sleeping co-author lemma","Peter wakes up: a much prettier proof appears."],
 ["Chris saves the seminar","Classical piano: even the Schläfli graph calms down."],
 ["The dreaded letter c","Honza: c. Řehořek: another million graphs?!"],
 ["The compression theorem","The graphs fit. The suitcase has other ideas."],
 ["The twins' family dispute","EPPA and coherent EPPA: identical twins? Not quite."],
 ["The sauna corollary","DBW celebrates a theorem. The next proof is waiting."],
 ["Honorary co-authorship","Lean: kernel checked. Řehoř: where is my medal?"],
 ["The British spelling audit","Colour. Neighbour. Generalise. Rocket fuel: petrol."],
 ["A very Czech corollary","Honza gets a beer: all the Řehořeks work overtime."],
 ["GitHub Actions versus infinity","The budget is finite. Honza’s research programme is not."],
 ["The AllTrans expedition","Order 42 first. Then 40. Nobody mention 44 or 46."],
 ["The arXiv suitcase diet","31 orders in the suitcase. 27 if the suitcase refuses."],
 ["The missing Pictures directory","There are 49 figures. The ZIP has thoughtfully supplied zero."],
 ["The trial of the overfull boxes","The accused: four boxes. Maximum offence: 2.24 pt."],
 ["The wandering theorem number","Theorem 1.2 becomes 1.3. The classifier requests a recount."],
 ["The one-third expedition","Below one half, the classification theorem cannot save you."],
 ["The nauty–dejavu race","Different runners, identical results. Řehořek checks the checksum."],
 ["The Lean marker parade","Verified statement, related result, partial proof: read the labels!"],
 ["The EPPA number factory","Every new order needs witnesses, lower bounds and another search."],
 ["The comment-removal theorem","72 pages before. 72 pages after. Not a pixel out of place."]
];
export const CABARET_COUNTS={math:mathematicalEpisodes.length,joke:episodes.length};
// The same stylised cast is used on the research campus and the cabaret stage.
const HAIR={David:"#121218",Sofia:"#c58d55",Honza:"#75472e",DBW:"#cb6931",Peter:"#f5f3ed","Štěpán":"#845f43"};
const NAMES=["Sofia","Honza","DBW","Peter","Řehoř"];
const SHIRTS={David:"#637b9a",Sofia:"#ac68bf",Honza:"#4da4c6",DBW:"#cf8750",Peter:"#5caa8e","Řehoř":"#e7c65e","Řehořek":"#dabc58","Štěpán":"#5b829b"};
const clamp=x=>Math.max(0,Math.min(1,x));
const smooth=x=>{x=clamp(x);return x*x*(3-2*x);};
function drawCharacter(ctx,world,{line,circle,text},name,x,y,o={}){
 const shirt=o.shirt||SHIRTS[name]||"#8ba6ca",sz=(o.scale||1)*(name==="Sofia"?.88:1),walk=o.walk||0,pose=o.pose||"stand",robot=o.robot||name==="Řehoř"||name==="Řehořek",facing=o.facing||1;
 const hair=HAIR[name]||"#6c5051",skin="#efc5a4",gold="#ffe39c";
 ctx.save();ctx.translate(x,y);ctx.scale(sz*facing,sz);
 if(pose==="sleep"){ctx.rotate(-Math.PI/2);ctx.translate(0,-7);}
 const s=Math.sin(world.t*10+walk)*Math.min(2,walk)*2.5;
 line(-4,-16,-6+s,0,"#c8d5e7",4);line(5,-16,7-s,0,"#aebed5",4);
 ctx.fillStyle=shirt;ctx.fillRect(-10,-35,20,20);
 if(pose!=="cheer"&&pose!=="avoid")line(-9,-30,pose==="push"?-22:-17,pose==="push"?-26:-24+s,skin,3.8);
 const armY=pose==="think"?-40:pose==="work"?-26+5*Math.sin(world.t*12):pose==="push"?-26:pose==="lecture"?-40:-24-s;
 if(pose==="cheer"){
   // Both elbows bend outward/upwards; small open hands wave continuously.
   // Never use a single straight raised arm.
   for(const d of [-1,1]){
     const w=Math.sin(world.t*7+d*.8);
     const ex=d*18,ey=-41,hx=d*(20+4*w),hy=-54+2*w;
     line(d*9,-31,ex,ey,skin,3.8);line(ex,ey,hx,hy,skin,3.8);
     circle(hx,hy,2.8,skin);
     for(let f=-1;f<=1;f++)line(hx+f*1.5,hy-1,hx+f*2.1,hy-5,skin,1.2);
   }
 }else if(pose==="avoid"){
   // Open palms in front of the body, declining the offered mug.
   for(const d of [-1,1]){line(d*9,-30,d*17,-26,skin,3.8);line(d*17,-26,d*20,-40,skin,3.8);circle(d*20,-41,3,skin);}
 }else if(pose==="lecture"){
   line(9,-30,18,-24,skin,3.8);line(18,-24,24,-43,skin,3.8);circle(24,-43,2.6,skin);
 }else line(9,-30,pose==="push"?-22:18,armY,skin,3.8);
 if(name==="Sofia"){circle(0,-44,11,hair);circle(7,-37,6,hair);}
 if(name==="Štěpán"){ctx.fillStyle="#f0e8d5";ctx.fillRect(-7,-33,14,16);line(-7,-33,-4,-40,"#d1c5b5",2);line(7,-33,4,-40,"#d1c5b5",2);}
 if(robot){
   ctx.fillStyle="#c3d8eb";ctx.fillRect(-10,-54,20,18);
   ctx.fillStyle="#233b57";ctx.fillRect(-8,-51,16,10);
   circle(-4,-46,2,"#9bf2e5");circle(4,-46,2,"#9bf2e5");
   line(0,-54,0,-60,"#c5dbec",2);circle(0,-61,2.6,gold);
   text("Ř",0,-24,12,"#283b55",850);
 }else{
   circle(0,-45,9,skin);
   ctx.fillStyle=hair;ctx.fillRect(-7,-53,14,5);
   if(name==="DBW"||name==="Peter"){ctx.strokeStyle="#303e54";ctx.lineWidth=1;ctx.strokeRect(-6,-48,5,4);ctx.strokeRect(1,-48,5,4);line(-1,-46,1,-46,"#303e54");}
   if(name==="Peter")circle(0,-40,4,"#f5f3ed");
   if(o.spy){ctx.fillStyle="#28324c";ctx.fillRect(-13,-54,26,4);ctx.fillRect(-8,-63,16,11);ctx.fillRect(-8,-48,16,5);}
   else if(pose!=="sleep"){circle(-3,-45,1,"#233b57");circle(3,-45,1,"#233b57");if(o.happy||pose==="cheer"){line(-3,-40,0,-38,"#974f43",1);line(0,-38,3,-40,"#974f43",1);}}
 }
 if(o.axe){
   // Oversized cartoon theatre axe, held in the lecture hand, never swung at a person.
   ctx.save();ctx.translate(24,-43);ctx.rotate(-.18+.15*Math.sin(world.t*7));
   line(0,5,3,-20,"#c89565",3.8);
   ctx.beginPath();ctx.moveTo(0,-22);ctx.lineTo(15,-25);ctx.quadraticCurveTo(24,-19,19,-11);ctx.lineTo(4,-14);ctx.closePath();
   ctx.fillStyle="#c2d9ee";ctx.fill();ctx.strokeStyle="#70849f";ctx.lineWidth=1;ctx.stroke();ctx.restore();
 }
 if(pose==="read"||pose==="think"){
   ctx.fillStyle="#fff0cc";ctx.fillRect(13,-31,13,18);
   line(16,-25,23,-25,"#7d93aa",.8);line(16,-21,23,-21,"#7d93aa",.8);
 }
 if(pose==="work"){
   line(17,armY,23,armY-9,"#d2dce7",2.5);
   line(20,armY-9,25,armY-10,"#e1b971",2);
 }
 ctx.restore();
 text(name,x,y-(pose==="sleep"?36:65)*sz,Math.max(9,10*sz),"#ffebc9",800);
}
export function drawCabaret(ctx,world,{line,poly,circle,text,roman,graphTemplate}){
 const age=world.age,start=world.researchStart,slots=5;
 if(age<start||age>=world.assemblyStart)return;
 const duration=(world.assemblyStart-start)/slots,elapsed=(age-start)/duration;
 const part=Math.min(slots-1,Math.max(0,Math.floor(elapsed))),raw=clamp(elapsed-part);
 // Act out the joke during the first 55%; hold the payoff, then fade.
 const u=clamp((raw-.06)/.52);
 const slot=world.research.order[part];
 const math=slot.kind==="math";
 const mi=math?slot.index:0,i=math?0:slot.index;
 const episode=math?mathematicalEpisodes[mi]:episodes[i];
 const W=340,H=178,z=Math.min(1.42,(world.W-16)/W),floor=130;
 const gold="#ffe39c",green="#a2e9cf",blue="#cce2f4";
 function actor(name,x,y,o={}){drawCharacter(ctx,world,{line,circle,text},name,x,y,o);}
 function paper(x,y,caption,w=32,h=40,angle=0){
  ctx.save();ctx.translate(x,y);ctx.rotate(angle);
  ctx.fillStyle="#fff0cc";ctx.fillRect(-w/2,-h/2,w,h);
  ctx.strokeStyle="#bc9d6c";ctx.lineWidth=1;ctx.strokeRect(-w/2,-h/2,w,h);
  text(caption,0,-h/2+8,Math.min(9,w/Math.max(3,caption.length)*1.5),"#293b56",800);
  for(let j=0;j<3;j++)line(-w/2+4,-h/2+15+j*5,w/2-5,-h/2+15+j*5,"#9ca3a0",.8);
  ctx.restore();
 }
 function graph(type,x,y,r,color,phase=0){
  const g=graphTemplate(type),m=Math.max(1,...g.points.map(([a,b])=>Math.hypot(a,b)));
  const pts=g.points.map(([a,b])=>[x+(a*Math.cos(phase)-b*Math.sin(phase))*r/m,y+(a*Math.sin(phase)+b*Math.cos(phase))*r/m]);
  for(const [a,b] of g.edges)line(...pts[a],...pts[b],color,.9);
  for(const p of pts)circle(p[0],p[1],1.9,color);
 }
 const robot=(name,x,o={})=>actor(name,x,floor,{robot:true,shirt:"#dabc58",...o});
 const dbw=(x,o={})=>actor("DBW",x,floor,{shirt:"#cf8750",...o});
 const honza=(x,o={})=>actor("Honza",x,floor,{shirt:"#4da4c6",...o});
 ctx.save();ctx.translate(world.W*.5-W*z/2,Math.max(135,Math.min(world.H*.30,world.ground-H*z-148)));ctx.scale(z,z);
 ctx.globalAlpha=Math.min(1,raw/.07,(1-raw)/.06);
 ctx.fillStyle="#101f37ed";ctx.fillRect(0,0,W,H);
 ctx.strokeStyle="#c3a368";ctx.lineWidth=1.5;ctx.strokeRect(0,0,W,H);
 ctx.fillStyle="#243953";ctx.fillRect(1,1,W-2,27);
 text(episode[0],W/2,11,13,gold,850);
 text(math?"A PROOF IN MOTION":"FICTIONAL EPPA CABARET",W/2,22,7,"#a7c6df",700);
 line(14,floor,W-14,floor,"#71839e",1);
 if(math){
   drawProofScene(ctx,{line,poly,circle,text,graphTemplate},mi,u,gold,green,blue);
 }else if(i===0){
  const finish=245;
  line(finish,floor-77,finish,floor,"#e9e6cf",2);
  for(let j=0;j<5;j++)for(let k=0;k<2;k++){ctx.fillStyle=(j+k)%2?"#f7e8cd":"#293950";ctx.fillRect(finish+k*7,floor-77+j*7,7,7);}
  text("arXiv",finish+7,floor-87,10,gold,800);
  const x=62+237*Math.min(1,u*1.18),hx=x-32;
  robot("Řehoř",x,{walk:2,pose:"push"});
  ctx.fillStyle="#8799ad";ctx.fillRect(hx-15,floor-13,35,6);
  circle(hx-9,floor-3,5,"#29394d");circle(hx+15,floor-3,5,"#29394d");
  actor("Honza",hx,floor-12,{shirt:"#4da4c6",scale:.8,pose:"sleep"});
  line(x-11,floor-27,hx+18,floor-15,"#f1c974",1.5);
  if(u>.76)text("HONORARY CO-AUTHOR +1",W/2,40,12,gold,850);
 }else if(i===1){
  // A playful staging of the SB-notation joke; not a real allegation.
  const sx=Math.min(286,305-67*Math.min(1,u*1.8)+(u>.65?(u-.65)*135:0));
  actor("Sam Braunfeld (SB)",sx,floor,{shirt:"#575078",spy:true,walk:1,pose:"push"});
  robot("Řehoř",49,{pose:"push"});
  const compact=u>.55,tw=compact?75:118,th=compact?35:58,tx=155,ty=81;
  ctx.fillStyle="#fff0d0";ctx.fillRect(tx-tw/2,ty-th/2,tw,th);
  ctx.strokeStyle="#ac986e";ctx.strokeRect(tx-tw/2,ty-th/2,tw,th);
  for(let j=1;j<(compact?3:6);j++)line(tx-tw/2,ty-th/2+j*th/(compact?3:6),tx+tw/2,ty-th/2+j*th/(compact?3:6),"#8a8d93",.9);
  for(let j=1;j<4;j++)line(tx-tw/2+j*tw/4,ty-th/2,tx-tw/2+j*tw/4,ty+th/2,"#8a8d93",.9);
  text(compact?"SB-resistant table":"Rank-3 table",tx,ty-th/2-11,10,gold,750);
  if(!compact)paper(217-45*u,65,"SB?",28,32,-.2);
  else{text("✓",204,80,25,green,850);text("INVASION FOILED",167,116,9,green,850);}
 }else if(i===2){
  dbw(62);robot("Řehořek",285);
  const n=1+Math.floor(12*u);
  for(let j=0;j<n;j++)paper(165+(j%3-1)*15,115-j*4,j===n-1?"FINAL":"diff",42,36,j*.035);
  text("LaTeX run "+(1+Math.floor(4*u)),174,43,11,gold,800);
 }else if(i===3){
  const x=60+110*u;
  actor("Sofia",x,floor,{shirt:"#ac68bf",walk:2});
  const swing=Math.sin(u*18);
  line(x+13,105,x+30+5*swing,76+11*swing,"#be945f",3);
  poly([[x+24,76+11*swing],[x+40,72+11*swing],[x+43,83+11*swing],[x+29,85+11*swing]],"#bccad9","#637992");
  for(let j=0;j<3;j++)graph(["Petersen","C₅","Cube"][j],185+j*48+Math.sin(u*7+j)*10,91-8*Math.abs(Math.sin(u*10+j)),18,green,u*2+j);
  text(u>.6?"classified!":"subconstituents on the loose",205,44,10,gold,800);
 }else if(i===4){
  const awake=u>.48;
  actor("Peter",124,floor,{shirt:"#5caa8e",pose:awake?"stand":"sleep"});
  dbw(260,{pose:"sleep"});actor("Sofia",55,floor,{shirt:"#ac68bf",pose:"push"});
  if(awake){circle(174,58,13,"#ffdc74");ctx.fillStyle="#c0a276";ctx.fillRect(169,69,10,6);graph("Cube",208,92,22,green,u);}
  else text("Z z z",160,60,15,blue,850);
  text("Z z z",290,61,12,blue,800);
 }else if(i===5){
  actor("Chris",72,floor,{shirt:"#4da4c6"});
  ctx.fillStyle="#61718b";ctx.fillRect(103,86,95,16);
  for(let j=0;j<10;j++){ctx.fillStyle="#f3e9d5";ctx.fillRect(106+j*9,87,8,12);}
  for(let j=0;j<8;j++){ctx.fillStyle="#24364d";ctx.fillRect(111+j*10,87,4,7);}
  for(let j=0;j<5;j++)text(j%2?"♫":"♪",109+j*20,75-24*((u+j*.17)%1),16,gold,800);
  graph("Schläfli",268,85,33,green,.2*Math.sin(u*4));
 }else if(i===6){
  honza(62);robot("Řehořek",280);
  ctx.fillStyle="#e0c570";ctx.fillRect(140,55,60,56);
  text("c",170,80,32+8*Math.sin(u*24),"#273d56",850);
  for(let j=0;j<Math.floor(u*7);j++)paper(225+j*8,116-j*6,"job",18,26,.14);
  text("New computation queued",170,43,10,gold,750);
 }else if(i===7){
  robot("Řehořek",52);honza(290);
  const h=32+32*Math.sin(u*Math.PI),y=floor-h;
  ctx.fillStyle="#b88b5a";ctx.fillRect(115,y,110,h);
  ctx.strokeStyle="#f1d096";ctx.strokeRect(115,y,110,h);ctx.strokeRect(151,y-10,38,10);
  text("catalogue.zip",170,y+17,11,"#2c3a54",850);
  for(let j=0;j<4;j++)graph(["Cube","Clebsch","Petersen","Wagner"][j],119+j*34,45+40*u,13,green,u*3);
 }else if(i===8){
  graph("C₅",105,83,33,"#9edbd7",u);graph("C₅",235,83,33,"#e9b0d8",-u);
  text("EPPA",105,44,11,blue,800);text("coherent EPPA",235,44,11,blue,800);
  text(u>.4?"≠":"?",170,86,30,gold,850);
 }else if(i===9){
  dbw(170);
  for(let j=0;j<5;j++)line(116+j*25,92-15*u,121+j*25+5*Math.sin(u*8+j),54-10*u,"#c8e7e8",1.8);
  text("SAUNA",170,40,11,gold,850);
  if(u>.6)paper(280-55*u,91,"EPPA "+roman(world.volume+1),38,44,-.12);
 }else if(i===10){
  robot("Řehoř",94);robot("Řehořek",250);
  paper(172,83,"Lean ✓",54,60);
  const my=53+20*Math.sin(Math.PI*u);circle(94,my,11,"#e9c15c");text("HON.",94,my,8,"#273a54",800);
 }else if(i===11){
  dbw(62);honza(278);paper(168,83,".tex",74,64);
  text(u<.4?"color → colour":u<.7?"neighbor → neighbour":"generalize → generalise",168,45,10,gold,800);
 }else if(i===12){
  honza(62);
  const x=210-123*u;
  ctx.fillStyle="#c89239";ctx.fillRect(x,83,19,24);
  ctx.strokeStyle="#e7ca88";ctx.strokeRect(x+19,87,7,13);
  for(let j=0;j<4;j++)circle(x+3+j*5,82,4,"#fff0cf");
  for(let j=0;j<3;j++)robot("Řehoř"+(j===0?"ek":""),177+j*55,{walk:u>.5?2:0,scale:.75});
  if(u>.5)text("OVERTIME × 3",225,43,10,gold,850);
 }else if(i===13){
  honza(44);robot("Řehořek",293);
  text("GitHub Actions",170,43,12,gold,800);
  ctx.fillStyle="#33485f";ctx.fillRect(95,61,150,15);
  ctx.fillStyle=u>.78?"#e59a80":"#91dbb1";ctx.fillRect(95,61,150*(1-u),15);
  text("CI minutes: "+Math.ceil(100*(1-u))+"%",170,69,9,"#fff0ce",750);
  for(let j=0;j<5;j++)paper(107+j*30,106-10*Math.sin(u*5+j),"job",23,29,.12*Math.sin(j));
  if(u>.78)text("one more worker?",170,124,9,gold,850);
 }else if(i===14){
  robot("Řehořek",45);
  const orders=[27,31,42,40,44,46];
  for(let j=0;j<orders.length;j++){
   const x=101+(j%3)*76,y=59+Math.floor(j/3)*42,done=j<Math.floor(u*4);
   ctx.fillStyle=j>3?"#573f55":done?"#315e59":"#435673";ctx.fillRect(x-25,y-12,50,24);
   text(String(orders[j]),x,y,12,"#fff0ce",800);
   if(done)text("✓",x+20,y-10,12,green,800);
   if(j>3)line(x-23,y+10,x+23,y-10,"#ec9c90",2);
  }
  text("ALLTRANS",170,39,10,gold,800);
 }else if(i===15){
  honza(49);robot("Řehořek",291);
  const shrink=u>.58,w=shrink?84:120,h=shrink?47:64;
  ctx.fillStyle="#b88b5a";ctx.fillRect(170-w/2,floor-h,w,h);ctx.strokeStyle=gold;ctx.strokeRect(170-w/2,floor-h,w,h);ctx.strokeRect(155,floor-h-10,30,10);
  text(shrink?"order 27":"order 31",170,floor-h+18,12,"#273950",850);
  text(shrink?"8.85 MB":"25.25 MB",170,floor-h+32,10,"#273950",800);
  text("arXiv size check",170,42,11,gold,800);
 }else if(i===16){
  robot("Řehořek",47);dbw(293);
  ctx.fillStyle="#cb9e54";ctx.fillRect(113,60,114,64);ctx.fillRect(113,51,48,12);
  ctx.fillStyle="#e7bc73";ctx.fillRect(111,68,118,55);
  text("Pictures/",170,82,12,"#273950",800);
  text(u<.42?"0 files":"49 figures!",170,105,14,"#273950",850);
  if(u>.42)for(let j=0;j<4;j++)graph(["Petersen","Cube","C₅","Clebsch"][j],125+j*30,45-7*Math.sin(u*6+j),9,green,u);
 }else if(i===17){
  dbw(56);robot("Řehořek",291);
  ctx.fillStyle="#f7e8cf";ctx.fillRect(111,45,108,78);
  for(let j=0;j<4;j++){line(121,61+j*14,212+(j===3?9:4),61+j*14,"#51667d",2);circle(224,61+j*14,2,"#d38d71");}
  text("2.24 pt",170,39,11,gold,850);
  if(u>.60)text("ACQUITTED",172,110,11,"#37694e",850);
 }else if(i===18){
  robot("Řehořek",56);dbw(284);
  paper(170,80,u<.44?"Thm 1.2":"Thm 1.3",100,70);
  text(u<.44?"classifier: 1.2":"classifier: 1.3",170,107,11,gold,800);
  text("Renumbering in progress",170,39,10,blue,800);
 }else if(i===19){
  actor("Sofia",49,floor,{shirt:"#ac68bf"});robot("Řehořek",290);
  line(94,82,249,82,"#6985a4",3);
  for(const [n,x] of [["1/2",115],["1/3",190],["1/4",242]]){line(x,76,x,88,"#e4ca91",2);text(n,x,97,11,gold,800);}
  graph(u<.5?"C₅":"Wagner",110+125*u,60,21,green,u);
  text(u<.4?"classified territory":"beyond the theorem",170,35,10,gold,800);
 }else if(i===20){
  const x=62+205*Math.min(1,u*1.15);
  for(let j=0;j<2;j++){const y=58+45*j;line(40,y+15,302,y+15,"#71839e",1);graph("Cube",x,y,14,j?"#e8b5db":green,u*2);text(j?"dejavu":"nauty",Math.max(40,x-26),y-18,9,blue,750);}
  if(u>.8)text("SAME CHECKSUM ✓",170,36,10,gold,850);
 }else if(i===21){
  robot("Řehořek",55);actor("Peter",292,floor,{shirt:"#5caa8e"});
  const labels=[["statement","#8ed9b4"],["related","#edcc87"],["partial","#d8a4d5"]];
  for(let j=0;j<labels.length;j++){const y=50+j*28;ctx.fillStyle="#3b526b";ctx.fillRect(104,y,138,20);circle(115,y+10,4,labels[j][1]);text(labels[j][0],174,y+10,10,labels[j][1],800);}
  if(u>.65)text("Respect the trust boundary",173,39,9,gold,800);
 }else if(i===22){
  robot("Řehořek",42);honza(298);
  const seq=[1,2,4,9,27,64,224],n=1+Math.floor(u*6.99);
  for(let j=0;j<n;j++){const x=91+(j%4)*49,y=57+Math.floor(j/4)*42;paper(x,y,String(seq[j]),36,30,.04*(j%2?1:-1));}
  text("eppa(n)",170,36,12,gold,850);
  if(u>.9)text("next = ?",266,103,10,gold,850);
 }else{
  robot("Řehořek",46);dbw(292);
  paper(126,83,"72 pp.",66,76);paper(221,83,"72 pp.",66,76);
  text(u>.5?"=":"diff",173,85,25,gold,850);
  text("0 changed pixels",173,39,11,green,800);
  if(u>.5)text("comments removed",173,125,9,gold,750);
 }
 ctx.fillStyle="#243953";ctx.fillRect(1,137,W-2,40);
 ctx.font="600 11px system-ui";
 const words=episode[1].split(" "),lines=[];let row="";
 for(const word of words){
  const s=row?row+" "+word:word;
  if(row&&ctx.measureText(s).width>W-16){lines.push(row);row=word;}else row=s;
 }
 if(row)lines.push(row);
 for(let j=0;j<Math.min(3,lines.length);j++)text(lines[j],W/2,146+j*12,11,"#f1e9d7",600);
 ctx.restore();
}

// Real ground scene, not a second overlay. No asset downloads or video.
export function drawResearchCampus(ctx,world,{line,poly,circle,text,roman,graphTemplate,drawRocket}){
 const {W,H,ground,workshopX,pad,phase,age,t}=world;
 const size=Math.max(.73,Math.min(1.03,W/600)),y=ground-12,boardX=W*.18,deskX=W*.39;
 const bw=Math.min(114,W*.23),bh=54,by=ground-112;
 const gold="#f4d99b",blue="#b5cee9",green="#9fe5c5",next="EPPA "+roman(world.volume+1);
 const active=phase==="research"||phase==="assembly"||phase==="ready",building=phase==="assembly"||phase==="ready";
 const progress=building?clamp((age-world.assemblyStart)/(world.readyAt-world.assemblyStart)):0;
 const offsets=[-49,-26,29,53,77].map(x=>x*size);
 const bound=x=>Math.max(18,Math.min(W-20,x));
 const crewAt=(x,i)=>bound(x+offsets[i]);
 const quiet=phase==="research"||building;
 // A little blackboard, a writing desk and the permanent rocket workshop.
 ctx.save();
 {
   ctx.fillStyle="#202d42";ctx.fillRect(boardX-bw/2-3,by-3,bw+6,bh+6);
   ctx.strokeStyle="#8d785c";ctx.strokeRect(boardX-bw/2-3,by-3,bw+6,bh+6);
   ctx.fillStyle="#244742";ctx.fillRect(boardX-bw/2,by,bw,bh);
   line(boardX-bw*.37,by+bh+3,boardX-bw*.43,ground-5,"#8b775d",3);
   line(boardX+bw*.37,by+bh+3,boardX+bw*.43,ground-5,"#8b775d",3);
   text(quiet?"Theorem?":"EPPA institute",boardX,by+8,8,gold,750);
   const g=graphTemplate(["C₅","Cube","Petersen","K₃,₃"][(world.volume-3)%4]);
   const max=Math.max(1,...g.points.map(p=>Math.hypot(...p))),r=Math.min(17,bw*.25);
   const pts=g.points.map(([x,y])=>[boardX+x*r/max,by+31+y*r/max]);
   for(const [a,b] of g.edges)line(...pts[a],...pts[b],green,.8);
   for(const p of pts)circle(p[0],p[1],1.4,gold);
   // Desk and paper stacks.
   ctx.fillStyle="#81694c";ctx.fillRect(deskX-25,ground-35,50,5);
   line(deskX-18,ground-30,deskX-18,ground-6,"#81694c",3);
   line(deskX+18,ground-30,deskX+18,ground-6,"#81694c",3);
   for(let k=0;k<4;k++){ctx.fillStyle=k===3?"#fff2d3":"#c7c7bd";ctx.fillRect(deskX-11+(k%2)*3,ground-40-k*2,27,3);}
   text("Overleaf",deskX,ground-48,8,blue,700);
 }
 // Permanent research institute and garage. The door and lighting are
 // continuous in time; the assembled next rocket occupies the exact same
 // coordinates as the rocket that will roll out at the next cycle.
 const shopW=Math.min(146,W*.29),shopY=ground-151;
 const left=workshopX-shopW/2,right=workshopX+shopW/2;
 const doorW=Math.min(76,shopW-18),doorLeft=workshopX-doorW/2,doorTop=shopY+29,doorH=ground-4-doorTop;
 const instituteL=Math.max(8,left-Math.min(130,W*.22)),instituteR=left-3;
 const open=phase==="night"?smooth((age-(world.rolloutStart-2.6))/2.6)
    :phase==="rollout"?1
    :phase==="countdown"?1-smooth((age-world.rolloutEnd)/3)
    :phase==="assembly"?smooth((age-world.assemblyStart)/1.5)
    :phase==="ready"?1:0;
 // Side building and continuously lit windows.
 ctx.fillStyle="#26344b";ctx.fillRect(instituteL,shopY+27,instituteR-instituteL,124);
 poly([[instituteL-3,shopY+27],[instituteL+17,shopY+11],[instituteR-12,shopY+11],[instituteR+3,shopY+27]],"#354963","#718098");
 const ww=(instituteR-instituteL-14)/2;
 for(let j=0;j<2;j++){
   const x=instituteL+4+j*(ww+5);
   ctx.fillStyle="#1a283e";ctx.fillRect(x-2,shopY+42,ww+4,35);
   ctx.fillStyle="#c9ad69";ctx.fillRect(x,shopY+44,ww,31);
   ctx.fillStyle="#eed18c";ctx.fillRect(x+2,shopY+46,Math.max(0,ww-4),27);
   line(x+ww/2,shopY+44,x+ww/2,shopY+75,"#766b59",1.5);
   line(x,shopY+59,x+ww,shopY+59,"#766b59",1.5);
 }
 text("RESEARCH",instituteL+(instituteR-instituteL)/2,shopY+90,Math.min(9,(instituteR-instituteL)*.13),blue,750);
 ctx.fillStyle="#374a60";ctx.fillRect(left,shopY,shopW,151);
 poly([[left-5,shopY],[left+9,shopY-14],[right-9,shopY-14],[right+5,shopY]],"#465b70","#8998a8");
 for(let y0=shopY+6;y0<ground;y0+=11)line(left+2,y0,right-2,y0,"#42556b",.7);
 ctx.fillStyle="#25334a";ctx.fillRect(doorLeft-4,doorTop-4,doorW+8,doorH+5);
 ctx.fillStyle="#101b2d";ctx.fillRect(doorLeft,doorTop,doorW,doorH);
 // Warm spill from the opening. The rocket is fully behind the shutter
 // until the first rollout, rather than appearing out of nowhere.
 ctx.globalAlpha=.18*open;
 poly([[doorLeft,ground-4],[doorLeft-17,ground+15],[doorLeft+doorW+17,ground+15],[doorLeft+doorW,ground-4]],"#fbd993");
 ctx.globalAlpha=1;
 if(phase==="night"){
   ctx.save();ctx.beginPath();ctx.rect(doorLeft,doorTop,doorW,doorH);ctx.clip();
   drawRocket(workshopX,pad,world.label,1,false);ctx.restore();
 }
 if(building){
   const built=progress>=.999;
   text(built?"READY ✓":Math.round(progress*100)+"% assembled",workshopX,shopY+23,8.5,built?green:gold,750);
   if(progress>.22&&progress<.57){
     const z=smooth((progress-.25)/.28),tipY=pad-54-38*(1-z);
     line(workshopX,shopY+28,workshopX,tipY,"#b9c9dd",1.2);
   }
   if(progress>.47&&progress<.75){
     line(left+6,ground-24,workshopX-21,ground-24,"#b9c9dd",1.3);
     line(right-6,ground-24,workshopX+21,ground-24,"#b9c9dd",1.3);
   }
   if(progress>.01){
     ctx.fillStyle="#65798c";ctx.fillRect(workshopX-26,ground-14,52,5);
     for(const dx of [-17,17]){circle(workshopX+dx,ground-6,5,"#16273c");circle(workshopX+dx,ground-6,1.7,"#bdcadc");}
     drawRocket(workshopX,pad,next,progress,false);
   }
 }
 // Draw the sliding shutter over the interior, from top to bottom.
 const closedH=doorH*(1-open);
 if(closedH>0.01){
   ctx.fillStyle="#54667a";ctx.fillRect(doorLeft,doorTop,doorW,closedH);
   for(let sy=doorTop+5;sy<doorTop+closedH;sy+=7)line(doorLeft+1,sy,doorLeft+doorW-1,sy,"#7c8b9a",.8);
   line(doorLeft,doorTop+closedH,doorLeft+doorW,doorTop+closedH,"#c5aa75",2);
   if(closedH>28)text("EPPA",workshopX,doorTop+closedH*.60,Math.min(10,doorW*.23),blue,850);
 }
 ctx.fillStyle="#25364a";ctx.fillRect(left+3,shopY+4,shopW-6,15);
 text("ROCKET WORKSHOP",workshopX,shopY+11,Math.min(8.5,shopW*.10),blue,800);
 circle(left+8,doorTop-6,2.5,open>.95?"#9ae2ad":"#f2c277");
 if(phase==="rollout"){
   const x=world.rocket.x;
   ctx.fillStyle="#65798c";ctx.fillRect(x-26,ground-14,52,5);
   for(const dx of [-17,17]){circle(x+dx,ground-6,5,"#16273c");circle(x+dx,ground-6,1.7,"#bdcadc");}
 }
 // Each researcher takes a route between genuine stations, with smooth stops
 // for conversations. All paths end in the same workshop formation.
 const safe=world.research.safe;
 const plan=world.research;
 const castPositions=[];
 const gag=phase==="research"?plan.anticAt(age):null;
 for(let i=0;i<NAMES.length;i++){
   const name=NAMES[i];let x,pose="stand",walk=0,facing=1;
   if(phase==="night"){
     x=crewAt(workshopX,i);pose="stand";facing=i<2?-1:1;
   }else if(phase==="rollout"){
     x=crewAt(world.rocket.x,i);pose="push";walk=2;facing=i<2?-1:1;
   }else if(phase==="countdown"){
     const u=smooth((age-world.rolloutEnd)/Math.max(1,world.countdown-3));
     x=bound(crewAt(W*.5,i)+(safe[i]*W-crewAt(W*.5,i))*u);walk=u>.02&&u<.98?1.5:0;pose="stand";
   }else if(phase==="celebration"){
     x=bound(safe[i]*W);pose=age<world.ignition+10?"cheer":"stand";
   }else if(phase==="research"){
     const q=clamp((age-world.researchStart)/(world.assemblyStart-world.researchStart));
     const p=plan.position(i,age);x=p.x;facing=p.facing;walk=p.walking?1.6:0;pose=p.walking?"read":"think";
     const idea=age-plan.lastBreakthrough>=0&&age-plan.lastBreakthrough<2.2;
     if(idea&&i===((world.volume-3+Math.floor(q*3))%4)){
       pose="cheer";circle(x,y-83*size,7*size,"#ffe08c");
       line(x,y-92*size,x,y-96*size,gold,1.3);
       text("!",x,y-83*size,10,"#38415a",900);
     }
   }else{
     x=crewAt(workshopX,i);pose=phase==="ready"?"cheer":"work";facing=i<2?1:-1;
   }
   let jump=0,happy=false;
   const event=phase==="research"&&!gag?plan.reactionAt(i,age):null;
   if(event){
     const f=age-event.arrival;
     happy=event.reaction!=="refuse";
     if(event.reaction==="sofiaCoffee"){
       jump=Math.abs(Math.sin(f*5.8))*Math.max(3,18-f*1.6);pose=f<2.6?"cheer":"work";walk=0;
     }else if(event.reaction==="refuse"){pose="avoid";walk=0;}
     else if(event.reaction==="honzaMath"){pose=f<1.7?"cheer":"work";}
     else if(event.reaction==="lecture"){pose="lecture";walk=0;}
     else if(event.reaction==="happy"){pose=f<2.5?"cheer":"read";jump=Math.abs(Math.sin(f*4))*Math.max(0,6-f);}
   }
   if(gag&&gag.blend>.1){
     happy=true;
     if(gag.kind==="proofreading"){
       pose=gag.chase?(i===0?"lecture":"read"):"work";walk=gag.chase?2:0;
       if(gag.chase&&i!==0)jump=3*Math.abs(Math.sin(t*10+i));
     }else{
       pose=gag.f<.24&&i===4?"push":gag.tame>.85?"cheer":"think";
       walk=gag.f<.52?1.8:0;
     }
   }
   const ay=y-(i%2)*3-jump;
   castPositions.push({x,y:ay,event,pose});
   ctx.save();
   if(phase==="night")ctx.globalAlpha=smooth((age-(world.rolloutStart-2.5))/2.5);
   if(jump>1){ctx.globalAlpha=.30;circle(x,y+1,5+2*jump/18,"#172338");ctx.globalAlpha=1;}
   drawCharacter(ctx,world,{line,circle,text},name,x,ay,{scale:size,walk,pose,facing,happy,axe:gag?.kind==="proofreading"&&gag.chase&&gag.blend>.1&&i===0});
   ctx.restore();
 }
 if(phase==="research"){
   if(gag)drawResearchAntic(ctx,world,{line,poly,circle,text,graphTemplate},castPositions,gag);
   else {
     drawCollaborations(ctx,world,{line,poly,circle,text,graphTemplate},castPositions);
     drawRefreshments(ctx,world,{line,poly,circle,text,graphTemplate},castPositions);
   }
   const visitor=plan.visitorAt(age);
   if(visitor&&t>=60){
     const vy=ground-8;
     drawCharacter(ctx,world,{line,circle,text},"David",visitor.x,vy,{scale:size,walk:visitor.walking?1.7:0,pose:"stand",facing:visitor.facing});
     if(visitor.speak||visitor.stare){
       const msg=visitor.speak?"Nothing interesting":"…";
       const fs=Math.max(10,Math.min(12,W*.027));ctx.font="750 "+fs+"px system-ui";
       const w=ctx.measureText(msg).width+18,cx=Math.max(w/2+6,Math.min(W-w/2-6,visitor.x));
       const cy=ground-103;
       ctx.fillStyle="#142740ee";ctx.fillRect(cx-w/2,cy-10,w,20);
       ctx.strokeStyle="#647d94";ctx.strokeRect(cx-w/2,cy-10,w,20);
       text(msg,cx,cy,fs,gold,750);
     }
   }
 }
 ctx.restore();
}

// Brief research-campus comedy, not a statement of a mathematical result.
function drawResearchAntic(ctx,world,{line,circle,text,graphTemplate},cast,gag){
 const {W,ground,t}=world,{f,blend,direction,tame}=gag;
 const gold="#ffe3a2",green="#9ce8bf",hot="#ffac8d",ink="#172a43";
 const bound=x=>Math.max(30,Math.min(W-30,x)),mix=(a,b,u)=>a+(b-a)*u;
 function bubble(x,y,s,color=gold){
   const fs=Math.max(9,Math.min(13,W*.026));ctx.font="750 "+fs+"px system-ui";
   const w=Math.min(W-10,ctx.measureText(s).width+16);
   x=Math.max(w/2+4,Math.min(W-w/2-4,x));
   ctx.fillStyle="#142740ee";ctx.fillRect(x-w/2,y-10,w,20);
   ctx.strokeStyle="#647d94";ctx.strokeRect(x-w/2,y-10,w,20);text(s,x,y,fs,color,800);
 }
 function manuscript(x,y,label){
   ctx.fillStyle="#fff0cb";ctx.fillRect(x-10,y-12,20,24);
   for(let j=0;j<3;j++)line(x-6,y-4+j*4,x+6,y-4+j*4,"#8392a0",.8);
   text(label,x,y-8,6.5,ink,800);
 }
 ctx.save();ctx.globalAlpha=blend;
 if(gag.kind==="proofreading"){
   bubble(cast[0].x,ground-114,gag.chase?gag.task:"Proofreading complete! ✓",gag.chase?gold:green);
   for(let i=1;i<cast.length;i++){
     const p=cast[i];
     if(gag.chase){
       for(let j=0;j<2;j++)line(p.x-direction*(15+j*5),p.y-10-j*7,p.x-direction*(25+j*5),p.y-10-j*7,"#bacce488",1.1);
       manuscript(p.x+direction*14,p.y-18,i%2?"Thm":"Proof");
     }else{
       manuscript(p.x+10,p.y-27,"✓");
       if(i===2)text("+1 lemma",p.x,p.y-82,10,green,800);
     }
   }
 }else{
   const robot=cast[4],center=W*.5,release=smooth(f/.25),r=18;
   const roaming=bound(center+direction*Math.min(90,W*.20)*Math.sin(f*28)*(1-tame));
   const x=bound(mix(robot.x+direction*17,mix(roaming,center,tame),release));
   const hop=Math.abs(Math.sin(f*46))*30*(1-tame)*release;
   const y=ground-28-hop;
   const g=graphTemplate(gag.graph),m=Math.max(1,...g.points.map(p=>Math.hypot(...p))),a=(1-tame)*f*9;
   const points=g.points.map(([px,py])=>[x+(px*Math.cos(a)-py*Math.sin(a))*r/m,y+(px*Math.sin(a)+py*Math.cos(a))*r/m]);
   ctx.globalAlpha=blend*.3;ctx.beginPath();ctx.ellipse(x,ground-3,15,3,0,0,Math.PI*2);ctx.fillStyle=ink;ctx.fill();ctx.globalAlpha=blend;
   const col=tame>.85?green:hot;
   for(const [a,b] of g.edges)line(...points[a],...points[b],col,1.4);
   for(const p of points)circle(...p,2.4,col);
   circle(x-4,y-1,2,"#fff0d0");circle(x+4,y-1,2,"#fff0d0");
   circle(x-4,y-1,.8,ink);circle(x+4,y-1,.8,ink);
   if(tame>.05){
     const cage=27+17*(1-tame);
     ctx.strokeStyle=green;ctx.lineWidth=1.2;ctx.setLineDash([4,3]);
     ctx.strokeRect(center-cage,ground-61,2*cage,59);ctx.setLineDash([]);
     for(let i=0;i<4;i++){const p=cast[i];manuscript(p.x+(p.x<center?12:-12),p.y-24,i%2?"Case":"Lemma");}
   }
   bubble(f<.22?robot.x:center,ground-114,f<.22?"Řehoř: a new counterexample!":tame>.85?"Tamed by a new lemma! ✓":"Catch that counterexample!",tame>.85?green:gold);
   if(tame>.85)text("QED",center,ground-71,11,green,900);
 }
 ctx.restore();
}

// These are illustrations of particular proof steps, not a claim that
// pictures alone establish the classification. Labels use section numbers.
function drawProofScene(ctx,{line,poly,circle,text,graphTemplate},i,u,gold,green,blue){
 const muted="#7a8ea8",edge="#b5cee9",hot="#f3aa80",ink="#1c2b42";
 const ring=(cx,cy,n,r)=>Array.from({length:n},(_,k)=>[cx+r*Math.cos(-Math.PI/2+k*2*Math.PI/n),cy+r*Math.sin(-Math.PI/2+k*2*Math.PI/n)]);
 const lerp=(a,b,f)=>a+(b-a)*f;
 const mix=(a,b,f)=>[lerp(a[0],b[0],f),lerp(a[1],b[1],f)];
 const eCycle=n=>Array.from({length:n},(_,j)=>[j,(j+1)%n]);
 function graph(p,e,selected=[],highlight=[],labels=[]){
   const s=new Set(selected);
   for(const [a,b] of e)line(...p[a],...p[b],highlight.some(([x,y])=>x===a&&y===b||x===b&&y===a)?gold:edge,1.3);
   for(let j=0;j<p.length;j++){circle(...p[j],4.3,s.has(j)?green:muted);if(labels[j]!==undefined)text(labels[j],p[j][0],p[j][1]-9,8,"#fff1d4",750);}
 }
 function arrow(x,y,x2,y2,col=gold){
   line(x,y,x2,y2,col,1.6);const a=Math.atan2(y2-y,x2-x);
   poly([[x2,y2],[x2-6*Math.cos(a-.45),y2-6*Math.sin(a-.45)],[x2-6*Math.cos(a+.45),y2-6*Math.sin(a+.45)]],col);
 }
 function box(x,y,w,h,s,col=blue){
   ctx.fillStyle="#30465c";ctx.fillRect(x-w/2,y-h/2,w,h);ctx.strokeStyle="#587189";ctx.strokeRect(x-w/2,y-h/2,w,h);text(s,x,y,10,col,750);
 }
 function gag(s){
   if(u<.72)return;
   ctx.globalAlpha=smooth((u-.72)/.14);
   ctx.fillStyle="#14263c";ctx.fillRect(8,120,324,15);
   text(s,170,127,9.2,gold,800);ctx.globalAlpha=1;
 }
 if(i===0){
   const p=ring(77,79,5,31),q=ring(253,79,5,31),e=eCycle(5);
   graph(p,e,[0,1,2],[[3,4]]);graph(q,e,[0,1,2]);
   arrow(118,78,208,78);text("rotate +2",165,63,10,gold,800);
   // A genuine cyclic permutation moves 3→0 and 4→1.
   const f=smooth((u-.08)/.55);
   const pair=[3,4].map(k=>[253+31*Math.cos(-Math.PI/2+(k+2*f)*2*Math.PI/5),79+31*Math.sin(-Math.PI/2+(k+2*f)*2*Math.PI/5)]);
   line(...pair[0],...pair[1],gold,2.8);for(const v of pair)circle(...v,4.5,gold);
   text("G = green",77,38,10,green,800);text("move the pair into G",253,38,9,gold,800);
   if(u>.55)text("2|H \\ G| = 4 < 5",170,108,10,blue,750);
   gag("All pairs must fit. This is mathematics, not airline luggage.");
 }else if(i===1){
   const p=ring(75,79,6,31),e=eCycle(6);
   graph(p,e,[0,2,4],e);text("No E-edge in G",75,37,9,gold,800);
   arrow(114,79,163,79);
   const start=ring(247,79,6,34),target=Array.from({length:6},(_,k)=>[k%2?287:207,49+Math.floor(k/2)*29]);
   const f=smooth((u-.05)/.60),q=start.map((p,k)=>mix(p,target[k],f));
   graph(q,e,[0,2,4],e);
   if(u>.58){ctx.strokeStyle=green;ctx.strokeRect(193,36,28,89);ctx.strokeStyle=muted;ctx.strokeRect(273,36,28,89);}
   gag("At equality: no passport, no edge inside the green half.");
 }else if(i===2){
   const star=[[69,79],[35,51],[35,107],[105,79]],tri=ring(262,79,3,31);
   const se=[[0,1],[0,2],[0,3]],te=eCycle(3);
   graph(star,se,[0],[],["1","2","3","4"]);graph(tri,te,[],[],["1","2","3"]);
   text("12, 13, 14",70,37,10,blue,800);text("12, 23, 13",262,37,10,blue,800);
   const dest=ring(166,79,3,17),f=smooth((u-.08)/.52);
   for(let k=0;k<3;k++){
     const a=se[k],b=te[k];
     const s=mix(star[a[0]],star[a[1]],.5),v=mix(tri[b[0]],tri[b[1]],.5);
     circle(...mix(s,dest[k],f),3,gold);circle(...mix(v,dest[k],f),3,green);
   }
   if(u>.56){graph(dest,eCycle(3),[0,1,2]);text("K₃",166,79,8,ink,850);}
   if(u>.57){text("common point",70,111,9,green,800);text("empty intersection",262,111,9,hot,800);}
   gag("Identical uniforms. Completely different birth certificates!");
 }else if(i===3){
   const l=Array.from({length:4},(_,k)=>[35,49+20*k]),r=Array.from({length:4},(_,k)=>[98,49+20*k]);
   for(const p of l)for(const q of r)line(...p,...q,green,.8);
   for(const p of [...l,...r])circle(...p,3.3,gold);
   text("K₄,₄",65,35,10,blue,800);arrow(111,79,169,79);
   const p=Array.from({length:16},(_,k)=>[190+Math.floor(k/4)*37,49+(k%4)*20]);
   const edges=[];for(let a=0;a<16;a++)for(let b=a+1;b<16;b++)if(a%4===b%4||Math.floor(a/4)===Math.floor(b/4))edges.push([a,b]);
   const f=smooth((u-.04)/.48),tokens=p.map((v,k)=>mix(mix(l[Math.floor(k/4)],r[k%4],.5),v,f));
   if(u>.50){
     ctx.globalAlpha=smooth((u-.50)/.2);graph(p,edges,Array.from({length:16},(_,k)=>k));ctx.globalAlpha=1;
   }else for(const v of tokens)circle(...v,2.8,gold);
   text("R₄ = L(K₄,₄)",245,35,10,gold,800);
   if(u>.58)text("16 / 28 > 1/2",70,115,9,gold,850);
   gag("Rooks demand union membership: rows and columns only.");
 }else if(i===4){
   const positions=[57,132,207,282],f=smooth((u-.06)/.52);
   for(let k=0;k<positions.length;k++){
     const x=positions[k];ctx.strokeStyle="#8c9fb7";ctx.strokeRect(x-19,44,38,69);
     circle(x,61,6,muted);
     const px=lerp(170+(k-1.5)*11,x,f),py=lerp(113,94,f);
     circle(px,py,5.5,green);text("block "+(k+1),x,36,8,blue,750);
   }
   if(u>.56)text("4 selected / 8 total",170,109,10,green,800);
   gag("One mathematician per room. No sneaking in a third bed.");
 }else if(i===5){
   const p=[[57,49],[29,103],[85,103]],q=[[260,49],[231,103],[289,103]];
   graph(p,[[1,2]],[0],[],["a","b","c"]);graph(q,[[1,2]],[0],[],["a","b","c"]);
   arrow(99,77,207,77);text("switch at a",153,64,10,gold,800);
   const f=smooth((u-.13)/.48);
   for(let k=1;k<3;k++){line(...q[0],...mix(q[0],q[k],f),gold,2);if(f>0)circle(...mix(q[0],q[k],f),2.5,gold);}
   text("1 edge",57,114,10,blue,800);text(u>.62?"3 edges":"1 + two toggles",260,114,9,blue,800);
   gag("Odd stays odd. Parity refuses to resign.");
 }else if(i===6){
   const rows=[[1,0,1],[0,1,0]],f=smooth((u-.12)/.47);
   for(let j=0;j<2;j++){
     const y=61+j*28;text(j?"b":"a",20,y,10,gold,850);
     for(let k=0;k<3;k++)box(43+k*28,y,23,22,String(rows[j][k]),rows[j][k]?green:muted);
     text(j?"b":"a",204,y,10,gold,850);
     for(let k=0;k<3;k++){
       const v=j&&f>.5?1-rows[j][k]:rows[j][k];
       ctx.save();if(j){ctx.translate(231+k*29,y);ctx.scale(1,Math.max(.08,Math.abs(Math.cos(Math.PI*f))));ctx.translate(-(231+k*29),-y);}
       box(231+k*29,y,24,22,String(v),v?green:muted);ctx.restore();
     }
   }
   for(let k=0;k<3;k++){text(["r","s","t"][k],43+k*28,42,9,blue,750);text(["r","s","t"][k],231+k*29,42,9,blue,750);}
   arrow(113,77,187,77);text("t(a) ≠ t(b)",151,61,9,gold,800);
   if(u>.6)text("same adjacency type over R",170,110,10,green,800);
   gag("Different personalities; identical adjacency CVs.");
 }else if(i===7){
   const p=ring(74,79,5,31),e=eCycle(5);
   graph(p,e,[0,1,4]);circle(...p[0],5.6,gold);text("v",p[0][0],p[0][1]-10,10,gold,850);
   arrow(113,79,175,79);
   box(252,51,139,24,"N(v)",green);box(252,94,139,24,"non-neighbours",blue);
   const f=smooth((u-.08)/.52);
   for(const [j,k] of [[1,0],[4,1],[2,2],[3,3]]){
     const target=[230+44*(k%2),k<2?51:94];
     circle(...mix(p[j],target,f),3.2,k<2?green:muted);
   }
   if(u>.56)text("v fixed ⇒ two sets preserved",170,36,10,gold,850);
   gag("Fix v and the two subconstituents cannot swap offices.");
 }else{
   box(170,42,158,22,"Minimal counterexample H",gold);
   const f=smooth((u-.08)/.44);
   arrow(170,54,lerp(170,80,f),lerp(54,71,f));arrow(170,54,lerp(170,259,f),lerp(54,71,f));
   if(u>.32){box(80,80,132,22,"Imprimitive cases",blue);box(259,80,132,22,"Primitive rank 3",blue);}
   if(u>.52){arrow(259,92,259,104);box(259,111,144,20,"Smaller Hᵢ → induction",green);text("classification ✓",80,109,10,green,850);}
   gag("The smallest counterexample runs out of hiding places.");
 }
}

// Refreshment choreography is drawn from persistent, seeded delivery events.
// It does not change the simulation from within the renderer.
function drawRefreshments(ctx,world,{line,poly,circle,text,graphTemplate},cast){
 const {W,ground,age,t}=world,plan=world.research;
 const labels={cappuccino:"Cappuccino",plzen:"Plzeň",unetice:"Únětice"};
 const gold="#ffe3a2",blue="#c9e2f5";
 const bounded=(x,m=34)=>Math.max(m,Math.min(W-m,x));
 function bubble(x,y,s,color=gold){
   const fs=Math.max(9,Math.min(11,W*.025));
   ctx.font="750 "+fs+"px system-ui";
   const w=Math.min(W-12,ctx.measureText(s).width+15);
   x=bounded(x,w/2+5);ctx.fillStyle="#142740ed";ctx.fillRect(x-w/2,y-9,w,18);
   ctx.strokeStyle="#647d94";ctx.strokeRect(x-w/2,y-9,w,18);text(s,x,y,fs,color,750);
 }
 function mug(x,y,type,z=1){
   ctx.save();ctx.translate(x,y);ctx.scale(z,z);
   if(type==="cappuccino"){
     ctx.fillStyle="#ede6d8";ctx.fillRect(-7,-7,14,12);ctx.fillRect(-9,6,20,2);
     circle(0,-7,7,"#cda77e");circle(0,-7,4.5,"#fff2d5");
     ctx.strokeStyle="#ede6d8";ctx.lineWidth=2;ctx.beginPath();ctx.arc(8,-1,4,-Math.PI/2,Math.PI/2);ctx.stroke();
     for(let j=-1;j<=1;j++){const a=t*2+j;line(j*4,-10,j*4+Math.sin(a)*2,-15,"#e4e7ed88",1);line(j*4+Math.sin(a)*2,-15,j*4,-19,"#e4e7ed55",.8);}
   }else{
     ctx.fillStyle="#e5edf6";ctx.fillRect(-6,-10,12,17);
     ctx.fillStyle=type==="plzen"?"#e6b445":"#bd8642";ctx.fillRect(-4,-6,8,11);
     ctx.fillStyle="#fff2cf";ctx.fillRect(-5,-11,10,5);
     ctx.strokeStyle="#e5edf6";ctx.lineWidth=1.8;ctx.beginPath();ctx.arc(7,-1,4,-Math.PI/2,Math.PI/2);ctx.stroke();
     text(type==="plzen"?"P":"Ú",0,0,6,"#443522",900);
   }
   ctx.restore();
 }
 const event=plan.deliveryAt(age);
 if(event){
   const target=cast[event.person],f=age-event.arrival,travel=smooth((age-event.begin)/(event.arrival-event.begin));
   const edge=event.side<0?18:W-18,tx=target.x+event.side*19;
   const returning=clamp((f-1.8)/2.3),route=f<0?travel:1-returning;
   const x=edge+(tx-edge)*route;
   const y=ground-34;
   if(event.mode==="stepan"){
     const sx=bounded(x+event.side*13,18);
     drawCharacter(ctx,world,{line,circle,text},"Štěpán",sx,ground-10,{scale:.81,walk:route>.01&&route<.99?1.5:0,pose:"stand",facing:event.side>0?1:-1});
     if(f<.8){line(sx-event.side*17,y+9,sx-event.side*4,y+9,"#c5d6e2",3);mug(sx-event.side*10,y,event.drink);}
     if(f<.8)bubble(sx,ground-88,"Štěpán's cappuccino service");
   }else if(f<.8||event.reaction==="refuse"){
     let mx=x,my=y;
     if(event.reaction==="refuse"&&f>=0){const back=smooth(f/2.6);mx=tx+(edge-tx)*back;my=y-14*Math.sin(back*Math.PI);}
     if(event.mode==="parachute"){
       my=y-(1-travel)*140;mx=tx+(1-travel)*event.side*22;
       if(f>=0&&event.reaction==="refuse"){mx=tx+(edge-tx)*smooth(f/2.6);my=y-22*Math.sin(Math.PI*smooth(f/2.6));}
       if(f<.15){ctx.beginPath();ctx.arc(mx,my-26,14,Math.PI,2*Math.PI);ctx.fillStyle="#e5b77b";ctx.fill();line(mx-14,my-26,mx,my-9,blue,1);line(mx+14,my-26,mx,my-9,blue,1);}
     }else if(event.mode==="spring"){my-=Math.abs(Math.sin((age-event.begin)*10))*18*(f<0?1:Math.max(0,1-f/2));}
     else if(event.mode==="toy-train"){ctx.fillStyle="#7fa4b8";ctx.fillRect(mx-15,ground-17,30,11);for(const d of [-11,11])circle(mx+d,ground-4,4,"#23364c");my=ground-29;}
     else if(event.mode==="graph-cart"){const g=graphTemplate("C₅"),r=12,cx=mx-event.side*22,cy=ground-17;const points=g.points.map(([a,b])=>[cx+a*r/85,cy+b*r/85]);for(const [a,b] of g.edges)line(...points[a],...points[b],"#f0c578",1.4);for(const p of points)circle(...p,2,"#f0c578");line(cx,cy,mx,ground-12,blue,1.3);ctx.fillStyle="#7894a8";ctx.fillRect(mx-12,ground-18,24,8);for(const d of [-8,8])circle(mx+d,ground-6,4,"#25374c");my=ground-31;}
     mug(bounded(mx,12),my,event.drink,1.12);
     const method={parachute:"Air mail", "graph-cart":"C₅ delivery service","toy-train":"Beer express",spring:"Spring-loaded parcel"}[event.mode];
     bubble(mx,my-24,labels[event.drink]+" · "+method);
   }
 }
 // Drinks already handed over remain visible near their recipients; Sofia
 // never holds a beer, and the rejection gesture explicitly sends it away.
 for(let i=0;i<cast.length;i++){
   const p=cast[i],e=p.event;if(!e)continue;
   const f=age-e.arrival;
   if(e.reaction==="refuse"){bubble(p.x,p.y-87,"No beer, thank you!", "#ffd3b6");continue;}
   if(f<3.7)mug(p.x+18,p.y-23,e.drink,.90);
   if(e.reaction==="sofiaCoffee"){bubble(p.x,p.y-88,f<2.6?"Cappuccino!!":"More lemmas! +++");}
   else if(e.reaction==="honzaMath"){bubble(p.x,p.y-85,"Plzeň → new proof!");}
   else if(e.reaction==="lecture"){
     // A little Bronze Age pottery silhouette as the lecture's slide.
     const cx=bounded(p.x+18,42),cy=p.y-126;
     ctx.fillStyle="#30435b";ctx.fillRect(cx-37,cy-19,74,37);
     ctx.fillStyle="#ca9c69";ctx.beginPath();ctx.moveTo(cx-5,cy-13);ctx.lineTo(cx+5,cy-13);ctx.lineTo(cx+6,cy-7);ctx.quadraticCurveTo(cx+17,cy+12,cx,cy+13);ctx.quadraticCurveTo(cx-17,cy+12,cx-6,cy-7);ctx.closePath();ctx.fill();
     line(cx-6,cy-7,cx+6,cy-7,"#866143",1.2);
     text("Únětice culture",cx,cy+24,9,gold,800);
     bubble(p.x,p.y-91,"An Early Bronze Age lecture!");
   }else if(f<3.8)bubble(p.x,p.y-85,"Lovely "+labels[e.drink]+"!");
 }
}
function drawCollaborations(ctx,world,{line,poly,circle,text,graphTemplate},cast){
 const p=world.research,{W,ground,t,age}=world;
 const gold="#ffe3a2",green="#99e4bc";
 for(const group of p.activeGroups){
   const people=group.map(i=>cast[i]).filter(Boolean);
   if(people.length<2)continue;
   const sorted=people.slice().sort((a,b)=>a.x-b.x);
   const cx=people.reduce((s,c)=>s+c.x,0)/people.length;
   const y=ground-103;
   for(let j=1;j<sorted.length;j++){
     const a=sorted[j-1],b=sorted[j],f=(t*.43+j*.24)%1;
     const px=a.x+(b.x-a.x)*f,py=Math.min(a.y,b.y)-37-18*Math.sin(Math.PI*f);
     // A little manuscript travels from one researcher to another.
     ctx.fillStyle="#fff0cb";ctx.fillRect(px-3,py-4,7,9);line(px-1,py-1,px+2,py-1,"#66839b",.7);
   }
   ctx.globalAlpha=.80;
   const g=graphTemplate(["C₅","Cube","K₃,₃"][group.length%3]),r=12,m=Math.max(1,...g.points.map(v=>Math.hypot(...v)));
   const pts=g.points.map(([a,b])=>[cx+a*r/m,y+b*r/m]);
   for(const [a,b] of g.edges)line(...pts[a],...pts[b],green,1);
   for(const a of pts)circle(...a,1.6,gold);
   ctx.globalAlpha=1;
   text(group.length+" minds → more maths",Math.max(57,Math.min(W-57,cx)),y-19,Math.max(8,Math.min(10,W*.022)),gold,800);
 }
 if(age-p.lastBreakthrough>=0&&age-p.lastBreakthrough<3.5){
   const f=1-(age-p.lastBreakthrough)/3.5;
   ctx.globalAlpha=Math.min(1,f*2);
   text(p.lastJoint?"JOINT BREAKTHROUGH!":"NEW LEMMA!",W*.5,ground-166,Math.min(14,W*.032),green,900);
   ctx.globalAlpha=1;
 }
}
