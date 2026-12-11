// Fictional EPPA celebration sketches. Procedural drawing only.
const mathematicalEpisodes=[["Moving pairs into G","§3 · More than half: move each pair into G, extend there, then transport back."],["The equality case","§3 · A missing edge orbit at exactly half forces a bipartition or blocks."],["Two triangles, different origins","§4 · In T(n), a star and a triangle both become K₃; their common intersections differ."],["Rooks ride a triangular graph","§4 · R₄ = L(K₄,₄) sits in T(8). 16 vertices in a 28-vertex witness."],["Exactly two per block","§5 · For nonhomogeneous G in the imprimitive case, each block contains one selected vertex."],["Taylor double: parity survives","§2,5 · Switching toggles two edges of a triple or none; odd parity is unchanged."],["The separating transversal","§5 · Complementary types become equal on a suitable EPPA transversal."],["Fix v, descend to the neighbours","§7 · Fixing v extends a local map and preserves both subconstituents."],["The minimal counterexample trap","§8 · One subconstituent is again large enough; induct, then eliminate the rank-3 families."]];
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
 ["The EPPA number factory","1, 2, 4, 9, 27, 64, 224… Where is the next one?"],
 ["The comment-removal theorem","72 pages before. 72 pages after. Not a pixel out of place."]
];
// The same stylised cast is used on the research campus and the cabaret stage.
const HAIR={Sofia:"#c58d55",Honza:"#75472e",DBW:"#cb6931",Peter:"#f5f3ed"};
const NAMES=["Sofia","Honza","DBW","Peter","Řehoř"];
const SHIRTS={Sofia:"#ac68bf",Honza:"#4da4c6",DBW:"#cf8750",Peter:"#5caa8e","Řehoř":"#e7c65e","Řehořek":"#dabc58"};
const clamp=x=>Math.max(0,Math.min(1,x));
const smooth=x=>{x=clamp(x);return x*x*(3-2*x);};
function drawCharacter(ctx,world,{line,circle,text},name,x,y,o={}){
 const shirt=o.shirt||SHIRTS[name]||"#8ba6ca",sz=o.scale||1,walk=o.walk||0,pose=o.pose||"stand",robot=o.robot||name==="Řehoř"||name==="Řehořek",facing=o.facing||1;
 const hair=HAIR[name]||"#6c5051",skin="#efc5a4",gold="#ffe39c";
 ctx.save();ctx.translate(x,y);ctx.scale(sz*facing,sz);
 if(pose==="sleep"){ctx.rotate(-Math.PI/2);ctx.translate(0,-7);}
 const s=Math.sin(world.t*10+walk)*Math.min(2,walk)*2.5;
 line(-4,-16,-6+s,0,"#c8d5e7",4);line(5,-16,7-s,0,"#aebed5",4);
 ctx.fillStyle=shirt;ctx.fillRect(-10,-35,20,20);
 if(pose!=="cheer")line(-9,-30,pose==="push"?-22:-17,pose==="push"?-26:-24+s,skin,3.8);
 const armY=pose==="think"?-40:pose==="work"?-26+5*Math.sin(world.t*12):pose==="push"?-26:-24-s;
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
 }else line(9,-30,pose==="push"?-22:18,armY,skin,3.8);
 if(name==="Sofia"){circle(0,-44,11,hair);circle(7,-37,6,hair);}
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
   else if(pose!=="sleep"){circle(-3,-45,1,"#233b57");circle(3,-45,1,"#233b57");}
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
 const sequence=(world.volume-3)*slots+part;
 // Two mathematical scenes in each five-scene cycle, with the remaining
 // three reserved for the original project cabaret.
 const math=part===1||part===3;
 const mi=((world.volume-3)*2+(part===3?1:0))%mathematicalEpisodes.length;
 const i=((world.volume-3)*3+(part===0?0:part===2?1:2))%episodes.length;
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
 const safe=[.16,.30,.42,.63,.86];
 const home=[.18,.39,.62,.30,.80];
 const pairs=[.15,.25,.48,.59,.76];
 const exchange=[.34,.19,.78,.59,.46];
 const together=[.47,.59,.70,.77,.86];
 const key=[0,.17,.34,.52,.76,1];
 function route(i,q){
   const nodes=[safe[i]*W,home[i]*W,pairs[i]*W,exchange[i]*W,together[i]*W,crewAt(workshopX,i)];
   let j=0;while(j<key.length-2&&q>key[j+1])j++;
   const a=clamp((q-key[j])/(key[j+1]-key[j])),f=smooth(a);
   // Dwell at each station instead of constantly walking.
   const dwell=smooth(clamp((a-.12)/.72));
   return {x:bound(nodes[j]+(nodes[j+1]-nodes[j])*dwell),walking:a>.12&&a<.84,facing:nodes[j+1]<nodes[j]?-1:1};
 }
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
     const p=route(i,q);x=p.x;facing=p.facing;walk=p.walking?1.6:0;pose=p.walking?"read":"think";
     const idea=world.milestones.some(s=>Math.abs(age-s)<2.2);
     if(idea&&i===((world.volume-3+Math.floor(q*3))%4)){
       pose="cheer";circle(x,y-83*size,7*size,"#ffe08c");
       line(x,y-92*size,x,y-96*size,gold,1.3);
       text("!",x,y-83*size,10,"#38415a",900);
     }
   }else{
     x=crewAt(workshopX,i);pose=phase==="ready"?"cheer":"work";facing=i<2?1:-1;
   }
   ctx.save();
   if(phase==="night")ctx.globalAlpha=smooth((age-(world.rolloutStart-2.5))/2.5);
   drawCharacter(ctx,world,{line,circle,text},name,x,y-(i%2)*3,{scale:size,walk,pose,facing});
   ctx.restore();
 }
 // Show a small proof bubble when a breakthrough has actually occurred.
 if(phase==="research"){
   const q=age-world.researchStart;
   const k=q<14?"Read. Think. Discuss.":q<19?"New lemma!":q<32?"Check the proof…":q<37?"A second breakthrough!":"Time to assemble the paper.";
   text(k,Math.max(75,Math.min(W-75,W*.49)),ground-143,Math.min(12,W*.027),gold,750);
 }
 ctx.restore();
}

// These are illustrations of particular proof steps, not a claim that
// pictures alone establish the classification. Labels use section numbers.
function drawProofScene(ctx,{line,poly,circle,text,graphTemplate},i,u,gold,green,blue){
 const muted="#7a8ea8",edge="#b5cee9",hot="#f3aa80",ink="#1c2b42";
 const ring=(cx,cy,n,r)=>Array.from({length:n},(_,k)=>[cx+r*Math.cos(-Math.PI/2+k*2*Math.PI/n),cy+r*Math.sin(-Math.PI/2+k*2*Math.PI/n)]);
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
 if(i===0){
   const p=ring(79,84,5,33),q=ring(255,84,5,33),e=Array.from({length:5},(_,j)=>[j,(j+1)%5]);
   graph(p,e,[0,1,2],[[3,4]]);graph(q,e,[0,1,2],u>.43?[[0,1]]:[]);
   circle(...p[3],2.5,gold);circle(...p[4],2.5,gold);
   arrow(119,83,211,83);text("rotate +2",165,67,9,gold,800);
   if(u>.43){circle(...q[0],2.5,gold);circle(...q[1],2.5,gold);}
   text("G = green",79,40,10,green,800);text("pair in G",255,40,10,gold,800);
   text(u>.72?"2|H\\G| = 4 < 5":"H = C₅, |G| = 3",170,121,10,blue,750);
 }else if(i===1){
   const p=ring(80,83,6,36),e=Array.from({length:6},(_,j)=>[j,(j+1)%6]);
   graph(p,e,[0,2,4],u>.35?e:[]);
   text("Missing edge orbit E",80,38,9,gold,800);
   arrow(126,82,172,82);
   const l=[[204,52],[204,82],[204,112]],r=[[291,52],[291,82],[291,112]];
   for(let j=0;j<3;j++)for(const k of [j,(j+2)%3])line(...l[j],...r[k],edge,1.2);
   for(const pt of l)circle(...pt,5,green);for(const pt of r)circle(...pt,5,muted);
   if(u>.62)text("Invariant blocks!",247,38,11,gold,850);
   text("All E-edges cross the two halves",247,124,9,blue,750);
 }else if(i===2){
   const star=[[69,82],[37,53],[37,112],[106,82]],tri=ring(258,82,3,33);
   graph(star,[[0,1],[0,2],[0,3]],[0],[],["1","2","3","4"]);
   graph(tri,[[0,1],[1,2],[2,0]],[],[],["1","2","3"]);
   text("12, 13, 14",73,37,10,blue,800);text("12, 23, 13",258,37,10,blue,800);
   if(u>.30){const p=ring(167,79,3,20);graph(p,[[0,1],[1,2],[2,0]],[0,1,2]);text("K₃",167,79,9,ink,850);arrow(112,82,143,82);arrow(223,82,191,82);}
   if(u>.64){text("common point 1",73,122,10,green,800);text("empty intersection",258,122,10,hot,800);}
 }else if(i===3){
   const left=Array.from({length:4},(_,k)=>[40,48+22*k]),right=Array.from({length:4},(_,k)=>[111,48+22*k]);
   for(const p of left)for(const q of right)line(...p,...q,green,.9);
   for(const p of [...left,...right])circle(...p,3.9,gold);
   text("K₄,₄",75,35,10,blue,800);
   arrow(125,81,175,81);
   const p=Array.from({length:16},(_,k)=>[202+Math.floor(k/4)*25,48+(k%4)*22]);
   const e=[];for(let a=0;a<16;a++)for(let b=a+1;b<16;b++)if(a%4===b%4||Math.floor(a/4)===Math.floor(b/4))e.push([a,b]);
   if(u>.22)graph(p,e,Array.from({length:16},(_,k)=>k));
   text("R₄ = L(K₄,₄)",240,35,10,gold,800);
   if(u>.65)text("16 / 28 > 1/2",170,121,11,gold,850);
 }else if(i===4){
   const n=4,positions=Array.from({length:n},(_,k)=>60+k*73);
   for(let k=0;k<n;k++){
     const x=positions[k];ctx.strokeStyle="#8c9fb7";ctx.strokeRect(x-20,48,40,65);
     circle(x,65,6,muted);circle(x,96,6,u>.25?green:muted);
     text("block "+(k+1),x,39,8,blue,750);
   }
   if(u>.45)for(let k=0;k<n-1;k++)line(positions[k]+6,96,positions[k+1]-6,96,green,1.2);
   text(u>.65?"4 selected / 8 total; no room for larger blocks":"At most one selected vertex per block",170,122,10,gold,800);
 }else if(i===5){
   const p=[[55,55],[30,108],[85,108]],q=[[258,55],[230,108],[287,108]],switched=u>.36;
   graph(p,[[1,2]],[0],[],["a","b","c"]);
   graph(q,switched?[[1,2],[0,1],[0,2]]:[[1,2]],[0],[],["a","b","c"]);
   arrow(100,79,207,79);text("switch at a",153,65,10,gold,800);
   text("1 edge",55,122,10,blue,800);text(switched?"3 edges":"1 edge",258,122,10,blue,800);
   if(u>.6)text("odd = odd",162,111,11,green,850);
 }else if(i===6){
   const rows=[["a",[1,0,1]],["b",[0,1,0]]],after=[[1,1,0],[1,1,0]];
   for(let j=0;j<2;j++){
     const y=64+j*28;text(rows[j][0],27,y,10,gold,850);
     for(let k=0;k<3;k++)box(49+k*28,y,23,22,String(rows[j][1][k]),rows[j][1][k]?green:muted);
     text(rows[j][0],205,y,10,gold,850);
     for(let k=0;k<3;k++)box(231+k*30,y,24,22,String(u>.36?after[j][k]:rows[j][1][k]),(u>.36?after[j][k]:rows[j][1][k])?green:muted);
   }
   for(let k=0;k<3;k++){text(["r","s","t"][k],49+k*28,45,9,blue,750);text(["r","s","t"][k],231+k*30,45,9,blue,750);}
   arrow(119,80,190,80);text("switch",153,63,10,gold,800);
   if(u>.65)text("same type over R → extends",170,123,10,green,850);
 }else if(i===7){
   const p=ring(76,82,5,38),e=Array.from({length:5},(_,k)=>[k,(k+1)%5]);
   graph(p,e,[0,1,2]);circle(...p[0],6,gold);text("v",p[0][0],p[0][1]-10,10,gold,850);
   arrow(119,82,173,82);
   box(249,53,136,24,"H₁ = N(v)",green);
   box(249,92,136,24,"H₂ = non-neighbours",blue);
   if(u>.42)text("v fixed ⇒ both sets preserved",249,117,9,gold,800);
   if(u>.72)text("κ(H) ≤ 1 + κ(H₁) + κ(H₂)",170,39,11,gold,850);
 }else{
   box(170,43,156,23,"Minimal counterexample H",gold);
   arrow(170,55,80,70);arrow(170,55,259,70);
   box(80,79,132,22,"Imprimitive: doubles",blue);
   box(259,79,132,22,"Primitive rank 3",blue);
   if(u>.30){arrow(259,91,259,104);box(259,116,144,22,"Smaller Hᵢ → induction",green);}
   if(u>.66){text("classified ✓",80,113,11,green,850);text("No counterexample",170,129,10,gold,850);}
 }
}
