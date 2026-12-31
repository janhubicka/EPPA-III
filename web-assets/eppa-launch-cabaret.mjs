import { REVIEW_START, DELIVERY_END, READING_END, PARTY_END, LAND_END, TOW_START, TOW_END } from "./eppa-launch-referee.mjs";
import { BANANA_REACTIONS, BANANA_THEOREMS, bananaStage, adamSceneAt, pirateSceneAt, evaSceneAt, evaSlideLayout, evaSlideActor, pinskerOperaAt, penguinSceneAt, penguinLayout, PENGUIN_SPAN, STEINER_CHALK, balkoSceneAt } from "./eppa-launch-research.mjs";
// Fictional EPPA celebration sketches. Procedural drawing only.
const mathematicalEpisodes=[["Moving pairs into G","§3 · More than half: move each pair into G, extend there, then transport back."],["The equality case","§3 · A missing edge orbit at exactly half forces a bipartition or blocks."],["Two triangles, different origins","§4 · In T(n), a star and a triangle both become K₃; their common intersections differ."],["Rooks ride a triangular graph","§4 · R₄ = L(K₄,₄) sits in T(8). 16 vertices in a 28-vertex witness."],["The two-point blocks","§5 · In the Taylor-double case, each block has two vertices and G selects one."],["Taylor double: parity survives","§2,5 · Switching toggles two edges of a triple or none; odd parity is unchanged."],["The separating transversal","§5 · Choose an EPPA transversal with t(a) ≠ t(b): complementary types then agree."],["Fix v, descend to the neighbours","§7 · Fixing v extends a local map and preserves both subconstituents."],["The minimal counterexample trap","§8 · One subconstituent is again large enough; induct, then eliminate the rank-3 families."]];
mathematicalEpisodes.push(
 ["Wagner's Hadamard passport","§6 · A twisted connection matrix gives the Wagner graph; the cube fails a partial-map test."],
 ["Factorial cliques outrun classical groups","§8 · Permuting s cliques requires at least s! automorphisms; compare with classical group bounds."],
 ["Two five-cliques and an extra symmetry","§9 · An octahedral symmetry extends a local map; Schläfli has inequivalent five-cliques."],
 ["Schläfli: the two subconstituents","Fix a vertex: its 16 neighbours induce the halved 5-cube; the other 10 induce K₁₀ minus a perfect matching."],
 ["The double-six disappearing act","Remove E₁,…,E₆ and Q₁,…,Q₆: the 15 remaining lines Lᵢⱼ induce T(6), with 60 edges."],
 ["The one-in, two-out surgery","Schläfli subgraph 08: from the 16-neighbour pole, remove two nonadjacent vertices and add one outside vertex. Fifteen vertices, 66 edges."],
 ["Triangular subconstituents","At a vertex of T(6), the adjacent pairs form two K₄s joined by a matching; the non-neighbours induce T(4)."]
);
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
 ["The comment-removal theorem","72 pages before. 72 pages after. Not a pixel out of place."],
 ["The SB macro identity crisis","Blue note signed SB. The initials are isomorphic; only Sofia's algebra is correct."],
 ["Sartorial espionage at MCW","The fictional scanner accepts a conference T-shirt as mathematical identification."],
 ["The Alaska–sauna paradox","95 °C. John calls it spring. Even q = 27 asks to leave the sauna."],
 ["The Urysohn decoy","Andy asks a question. The laptop offers an infinite metric space. Three fictional hours later…"],
 ["The Alaskan two-graph treaty","Last orders: the two-point fibres have been awarded joint custody."],
 ["Abort the refreshment maneuver","The portal has a strict hydration policy. The emergency water committee wins."],
 ["Rule #1: the manuscript is frozen","Two robots independently discover the same tiny exception to Rule #1. Sofia discovers both."],
 ["Revert Řehořek's crimes","A helpful edit meets the enormous cartoon revert lever. The original proof survives."],
 ["Paley(81) versus the 72-vertex buffer","The array is too small. The Swedish moose has been appointed emergency IT."],
 ["The two-diagonal duel","Breaking news from 1800 BC: a square has a second diagonal."],
 ["The Victorian de-humouriser","An elaborate apology enters the mangle. A corrected exponent emerges."],
 ["The vacation alibi banner","Definitely no sauna. The steam has unfortunately not read the statement."],
 ["The Overleaf binary-flag exorcism","Overleaf calls main.tex binary. Long live main-new.tex!"],
 ["Questioning Peter on two-graphs","A stack of computations trembles. DBW suggests the considerably smaller reference."],
 ["The T(5) corridor collision","Two graphs have the same name badge. Peter and Sofia restore order."],
 ["British understatement","DBW: okay. Řehoř: initiating a complete carbonated brain upgrade."],
 ["The definite-article emergency","Andrew repairs two missing articles with remarkable typographical precision."],
 ["The q = 2 polar danger zone","Asymptotics have left the building. The small cases demand a separate argument."],
 ["The nested-proof smiley","The inner proof gets a smile. The outer theorem gets a square."],
 ["Jumbík's UPS firewall","Jumbík intercepts the deadline panic. No speech. Full battery."],
 ["Malá Strana versus Karlín","One delegation wants the graphs, the other wants the groups. Sofia delivers the theorem."],
 ["Aranda and the missing keys","A. Aranda · Structural Ramsey Theory Applied to Finding My Lost Keys. Every copy contains… another key."],
 ["A Polish space at passport control","A. Bartoš · I Swear This Topological Space is Polish, It Has a Passport. The border officer requests a complete metric."],
 ["Fink's dried-out third colour","J. Fink · Coloring Graphs with Only Two Colors Because the Third One Dried Out. The triangle files a complaint."],
 ["Cameron's Schläfli dream","P. Cameron · The Schläfli Graph Spoke to Me in a Dream. Twenty-seven vertices, each with sixteen opinions."],
 ["Kubiś and the arrow to an arrow","W. Kubiś · An Arrow Pointing to Another Arrow That I Forgot Why I Drew. It commutes, but nobody knows where."],
 ["Pultr's forgetful functor","A. Pultr · Every Functor is Forgetful If You Give It Enough Time. First the operation, then the label, then the coffee."],
 ["Ihringer's sandbox geometry","F. Ihringer · Finite Geometries That I Built in My Sandbox. Beautiful incidence structure. One extremely non-collinear sandcastle."],
 ["Ragosta's hyperfinite dumplings","M. Ragosta · Non-standard Set Theory of Meat-Filled Dumplings. A hyperfinite plate; a delicious standard part."],
 ["Konečný's rabbit isomorphism","M. Konečný · Isomorphism Classes of Graphs That Look Like Rabbits. The ears are invariants. The carrot is not."],
 ["Valtr's pizza theorem","P. Valtr · Sharing Pizza with My Students. Extremal result: the pizza disappears before the proof."],
 ["Schläfli versus the laptop","L. Schläfli · I Discovered This Graph Before Computers Existed, Leave Me Alone. The quill wins the first round."],
 ["Řehoř's intense visual proof","Řehoř the AI · Solving the EPPA Problem by Just Looking at It Really Hard. Staring is not a certificate. Sofia requests a proof."],
 ["Taylor's double-cover optician","D. E. Taylor · Double Covers That Will Make You See Double. Every vertex gets a twin; the optician checks parity."],
 ["Clebsch's vertex budget","A. Clebsch · 16 Vertices is Enough for Anybody. Schläfli offers eleven more. The garage has no room."],
 ["Juhász's overheated computation","P. Juhász · My Computer is Hotter Than the Sun and I Am Only Halfway Done. The cooling fan submits its own paper."],
 ["Sofia's subconstituent hotel","Section 8 · Fix v. The neighbours check into a 16-room hotel; ten non-neighbours refuse to share a room with their matched partner."],
 ["Peter's Schläfli customs office","A partial map presents two identical five-clique passports. Peter checks the sixth vertex. One passport cannot be extended."]
];
// Temporarily keep the KTIML–Algebra sketch out of the public rotation.
// Set this to true when it is appropriate to bring it back.
const ENABLE_KTIML_ALGEBRA_SKETCH=false;
const activeJokes=episodes.map((_,i)=>i).filter(i=>ENABLE_KTIML_ALGEBRA_SKETCH||i!==44);
export const CABARET_COUNTS={math:mathematicalEpisodes.length,joke:activeJokes.length};
export const CABARET_TITLES={math:mathematicalEpisodes.map(e=>e[0]),joke:activeJokes.map(i=>episodes[i][0])};
// The same stylised cast is used on the research campus and the cabaret stage.
const HAIR={Jakub:"#15131b","Jarik":"#f5f4ed",Petra:"#e9ca79",Eva:"#76452e",David:"#121218",Sofia:"#c58d55",Honza:"#75472e",DBW:"#cb6931",Peter:"#f5f3ed","Štěpán":"#845f43",John:"#111117",Andy:"#40291f",Andrew:"#74523d","Jumbík":"#b98758",Mariaclara:"#15131b",Max:"#cb6732",Adam:"#151318",Colin:"#85705c",Manuel:"#40342c","Manuel Bodirsky":"#40342c","Michael Pinsker":"#5b4439"};
const NAMES=["Sofia","Honza","DBW","Peter","Řehoř"];
const SHIRTS={"Jarik":"#bc2838",Petra:"#428c9a",Eva:"#4c9c96",David:"#637b9a",Sofia:"#ac68bf",Honza:"#4da4c6",DBW:"#cf8750",Peter:"#5caa8e","Řehoř":"#e7c65e","Řehořek":"#dabc58","Štěpán":"#5b829b",John:"#44627b",Andy:"#56637b",Andrew:"#6b85a2","Jumbík":"#293842",Mariaclara:"#8e73ba",Max:"#fffdf5",Adam:"#f9d24b",Colin:"#749d75",Manuel:"#af8a65","Manuel Bodirsky":"#af8a65","Michael Pinsker":"#7c729d"};
const clamp=x=>Math.max(0,Math.min(1,x));
const smooth=x=>{x=clamp(x);return x*x*(3-2*x);};
export function drawCharacter(ctx,world,{line,circle,text},name,x,y,o={}){
 const shirt=o.sport?"#2465ae":o.shirt||SHIRTS[name]||"#8ba6ca",sz=(o.scale||1)*(name==="Eva"?1.19:name==="Jarik"?.94:["Sofia","Mariaclara"].includes(name)?.88:1),walk=o.walk||0,pose=o.pose||"stand",robot=o.robot||name==="Řehoř"||name==="Řehořek",facing=o.facing||1;
 const hair=o.hair||HAIR[name]||"#6c5051",skin="#efc5a4",gold="#ffe39c";
 ctx.save();ctx.translate(x,y);ctx.scale(sz*facing,sz);
 if(o.tilt)ctx.rotate(o.tilt*facing);
 if(pose==="sleep"){ctx.rotate(-Math.PI/2);ctx.translate(0,-7);}
 const s=Math.sin(world.t*10+walk)*Math.min(2,walk)*2.5;
 const stride=pose==="run"?s*1.55:s,leg=o.sport?"#243f70":name==="Max"?"#171923":name==="Adam"?"#705629":"#c8d5e7";
 const athletic=o.athlete&&pose==="run",pace=o.stridePhase??world.t*13;
 const dance=pose==="kazachok",beat=o.danceBeat??world.t*9.4,dip=dance?7+3*Math.cos(beat*2):0;
 if(dance){
   // Kazachok: squat low, cross the arms, alternate horizontal kicks.
   for(const d of [-1,1]){
     const kick=Math.max(0,d*Math.sin(beat)),hx=d*4,hy=-16+dip;
     const kx=d*(9+8*kick),ky=-3-6*kick,fx=d*(8+20*kick),fy=-10*kick;
     line(hx,hy,kx,ky,leg,4.4);line(kx,ky,fx,fy,leg,4.4);line(fx,fy,fx+d*4,fy-1,"#30303a",3.1);
   }
   ctx.translate(0,dip);
 }else if(pose==="toboggan"){
   // Seated, both legs forward. The rider's hip is at the track, not
   // standing on it; keep the arms visibly up in celebration.
   for(const d of [-1,1]){
     line(d*4,-16,13+d*3,-12,leg,4.4);line(13+d*3,-12,22+d*3,-4,leg,4.4);
     line(22+d*3,-4,27+d*3,-5,"#30303a",3.3);
   }
 }else if(athletic){
   // Alternating bent knees, airborne foot, and distinct running shoes.
   for(const d of [-1,1]){
     const swing=d*Math.sin(pace),hx=d*4,kx=d*2+11*swing,ky=-7-4*Math.max(0,swing);
     const fx=d*2+15*swing,fy=-10*Math.max(0,-swing);
     line(hx,-16,kx,ky,leg,4.7);line(kx,ky,fx,fy,leg,4.7);
     if(o.sport)line(hx-1,-16,kx-1,ky,"#6ee1d8",1.3);
     line(fx-2,fy,fx+5,fy-1,o.sport?"#dcf7ed":"#f5d6e8",3.3);
     line(fx-2,fy+1.5,fx+5,fy+.5,"#29374c",1.2);
   }
 }else{line(-4,-16,-6+stride,0,leg,4);line(5,-16,7-stride,0,o.sport||name==="Max"?leg:"#aebed5",4);}
 ctx.fillStyle=shirt;ctx.fillRect(-10,-35,20,20);
 if(o.santa){ctx.fillStyle="#f8f2e7";ctx.fillRect(-2,-35,4,20);ctx.fillRect(-11,-17,22,4);ctx.fillStyle="#251e26";ctx.fillRect(-11,-23,22,5);ctx.strokeStyle="#f6ca52";ctx.strokeRect(-3,-23,6,5);}
 if(name==="Adam"&&!o.sport){
   // Curved full-body banana costume, with the face exposed.
   ctx.fillStyle="#f8d44d";ctx.strokeStyle="#c09432";ctx.lineWidth=1.2;
   ctx.beginPath();ctx.moveTo(-2,-66);ctx.quadraticCurveTo(23,-60,18,-34);ctx.quadraticCurveTo(11,-11,-20,-9);
   ctx.quadraticCurveTo(-5,-20,-8,-32);ctx.quadraticCurveTo(-24,-56,-2,-66);ctx.closePath();ctx.fill();ctx.stroke();
   ctx.fillStyle="#ffe990";ctx.beginPath();ctx.moveTo(6,-60);ctx.quadraticCurveTo(20,-43,6,-23);ctx.quadraticCurveTo(1,-16,-15,-11);ctx.quadraticCurveTo(3,-26,5,-39);ctx.closePath();ctx.fill();
   line(-2,-65,-4,-72,"#685138",4);line(-20,-9,-23,-9,"#745432",3);
 }
 if(o.sport){
   // Blue zip-up tracksuit with turquoise contrast panels and white trim.
   ctx.fillStyle="#174879";ctx.fillRect(-10,-35,4,20);ctx.fillRect(6,-35,4,20);
   line(-8,-33,-8,-17,"#68dacc",1.7);line(8,-33,8,-17,"#68dacc",1.7);
   line(0,-35,0,-15,"#d4e7ef",1.2);
   line(-5,-35,0,-31,"#ecf8fa",1.1);line(5,-35,0,-31,"#ecf8fa",1.1);
 }
 if(!["cheer","avoid","run","stars","ride","toboggan","kazachok","snowthrow","ears","catch","guitar"].includes(pose))line(-9,-30,pose==="push"?-22:-17,pose==="push"?-26:-24+s,skin,3.8);
 const armY=pose==="think"?-40:pose==="work"?-26+5*Math.sin(world.t*12):pose==="push"?-26:pose==="lecture"?-40:-24-s;
 if(dance){
   line(-9,-30,-16,-24,skin,3.8);line(-16,-24,8,-27,skin,3.8);
   line(9,-30,16,-24,skin,3.8);line(16,-24,-8,-27,skin,3.8);
 }else if(pose==="cheer"||pose==="toboggan"){
   // Both elbows bend outward/upwards; small open hands wave continuously.
   // Never use a single straight raised arm.
   for(const d of [-1,1]){
     const w=Math.sin(world.t*7+d*.8);
     const ex=d*18,ey=-41,hx=d*(20+4*w),hy=-54+2*w;
     line(d*9,-31,ex,ey,o.sport?shirt:skin,3.8);line(ex,ey,hx,hy,o.sport?shirt:skin,3.8);
     circle(hx,hy,2.8,skin);
     for(let f=-1;f<=1;f++)line(hx+f*1.5,hy-1,hx+f*2.1,hy-5,skin,1.2);
   }
 }else if(pose==="guitar"){
   // The front-facing instrument renderer supplies both playing arms.
 }else if(pose==="ears"||pose==="catch"){
   for(const d of [-1,1]){
     const h=pose==="ears"?-46:-57,dx=pose==="ears"?10:13;
     line(d*9,-30,d*18,-36,skin,3.8);line(d*18,-36,d*dx,h,skin,3.8);
     circle(d*dx,h,3,skin);
   }
 }else if(pose==="snowthrow"){
   const v=Math.sin(world.t*8);line(-9,-30,-16,-24,skin,3.8);
   line(9,-30,18,-39,skin,3.8);line(18,-39,24+5*v,-42+6*v,skin,3.8);
   circle(24+5*v,-42+6*v,3.7,"#f6fbff");
 }else if(pose==="ride"){
   // Left hand visibly grips the rocket; the right hand waves to the stars.
   line(-9,-31,-16,-34,skin,3.8);line(-16,-34,-16,-46,skin,3.8);circle(-16,-46,2.8,skin);
   const w=Math.sin(world.t*8);line(9,-31,17,-40,skin,3.8);line(17,-40,21+3*w,-53,skin,3.8);circle(21+3*w,-53,2.8,skin);
 }else if(athletic){
   for(const d of [-1,1]){
     const a=d*Math.sin(pace),ex=d*10-8*a,ey=-24+3*a,hx=ex+9,hy=ey-9;
     line(d*9,-30,ex,ey,o.sport?shirt:skin,4.4);line(ex,ey,hx,hy,o.sport?shirt:skin,4.0);
     circle(hx,hy,2.4,skin);
   }
 }else if(pose==="run"){
   const a=Math.sin(world.t*13)*7;line(-9,-31,-17,-24,skin,3.8);line(-17,-24,-23,-32-a,skin,3.8);
   line(9,-31,19,-26,skin,3.8);line(19,-26,23,-36+a,skin,3.8);
 }else if(pose==="stars"){
   line(-9,-30,-14,-23,skin,3.8);line(9,-30,16,-38,skin,3.8);line(16,-38,22,-52,skin,3.8);circle(22,-52,2.4,skin);
 }else if(pose==="avoid"){
   // Open palms in front of the body, declining the offered mug.
   for(const d of [-1,1]){line(d*9,-30,d*17,-26,skin,3.8);line(d*17,-26,d*20,-40,skin,3.8);circle(d*20,-41,3,skin);}
 }else if(pose==="eat"){
   line(9,-30,18,-32,skin,3.8);line(18,-32,12,-42,skin,3.8);
   ctx.save();ctx.translate(14,-45);drawBananaFruit(ctx,0,0,.72);ctx.restore();
 }else if(pose==="lecture"){
   line(9,-30,18,-24,skin,3.8);line(18,-24,24,-43,skin,3.8);circle(24,-43,2.6,skin);
 }else line(9,-30,pose==="push"?-22:18,armY,skin,3.8);
 if(name==="Jakub"){
   // Long black hair, flowing below the shoulders, with a gentle walking sway.
   const sway=walk?1.8*Math.sin(world.t*7):.4*Math.sin(world.t*2);
   ctx.fillStyle=hair;ctx.beginPath();ctx.moveTo(-11,-45);
   ctx.quadraticCurveTo(-13,-59,0,-58);ctx.quadraticCurveTo(13,-59,12,-44);
   ctx.quadraticCurveTo(11,-32,14+sway,-19);ctx.quadraticCurveTo(8+sway,-18,4,-25);
   ctx.lineTo(-4,-25);ctx.quadraticCurveTo(-8+sway,-18,-14+sway,-21);
   ctx.quadraticCurveTo(-11,-33,-11,-45);ctx.closePath();ctx.fill();
   line(-10,-40,-10+sway,-24,"#34313a",1.3);
   line(10,-41,10+sway,-23,"#34313a",1.3);
 }
 if(name==="Sofia"){circle(0,-44,11,hair);circle(7,-37,6,hair);}
 if(name==="Mariaclara"){circle(0,-46,11,hair);circle(-7,-35,6,hair);circle(7,-35,6,hair);}
 if(name==="Eva"){
   // Shoulder-length brown hair and a tall, natural silhouette.
   ctx.fillStyle=hair;ctx.beginPath();ctx.moveTo(-11,-44);ctx.quadraticCurveTo(-13,-58,0,-57);ctx.quadraticCurveTo(13,-58,11,-43);ctx.lineTo(12,-29);ctx.quadraticCurveTo(7,-26,4,-33);ctx.lineTo(-5,-33);ctx.quadraticCurveTo(-10,-25,-12,-29);ctx.closePath();ctx.fill();
   line(-9,-42,-10,-32,"#b17b51",1.3);line(9,-42,10,-32,"#b17b51",1.3);
 }
 if(name==="Štěpán"){ctx.fillStyle="#f0e8d5";ctx.fillRect(-7,-33,14,16);line(-7,-33,-4,-40,"#d1c5b5",2);line(7,-33,4,-40,"#d1c5b5",2);}
 if(robot){
   ctx.fillStyle="#c3d8eb";ctx.fillRect(-10,-54,20,18);
   ctx.fillStyle="#233b57";ctx.fillRect(-8,-51,16,10);
   circle(-4,-46,2,o.annoyed?"#ff8b79":"#9bf2e5");circle(4,-46,2,o.annoyed?"#ff8b79":"#9bf2e5");
   if(o.annoyed){line(-7,-50,-1,-47,"#ff8b79",1.3);line(7,-50,1,-47,"#ff8b79",1.3);line(-3,-41,0,-43,"#ff8b79",1);line(0,-43,3,-41,"#ff8b79",1);}
   if(o.speaking){ctx.fillStyle="#9bf2e5";ctx.beginPath();ctx.ellipse(0,-42,2.7,.65+1.6*Math.abs(Math.sin(world.t*8)),0,0,Math.PI*2);ctx.fill();}
   line(0,-54,0,-60,"#c5dbec",2);circle(0,-61,2.6,gold);
   text("Ř",0,-24,12,"#283b55",850);
   if(o.foil){
     ctx.beginPath();ctx.moveTo(-14,-53);ctx.lineTo(2,-73);ctx.lineTo(14,-53);ctx.closePath();ctx.fillStyle="#d9e5ec";ctx.fill();
     line(-9,-54,2,-68,"#8598ae",1);line(2,-68,7,-54,"#ffffff",1.2);
   }
   if(o.carbonated){
     ctx.beginPath();ctx.arc(0,-49,15,Math.PI,0);ctx.lineTo(15,-36);ctx.lineTo(-15,-36);ctx.closePath();ctx.fillStyle="#65c8de66";ctx.fill();ctx.strokeStyle="#a1e7ef";ctx.stroke();
     for(let k=0;k<6;k++)circle(-9+k*3.5,-38-((world.t*12+k*7)%19),1.2+k%2*.4,gold);
   }
   if(o.monocle){ctx.strokeStyle=gold;ctx.lineWidth=1.2;ctx.beginPath();ctx.arc(4,-46,5,0,Math.PI*2);ctx.stroke();line(8,-42,14,-31,gold,1);}
 }else{
   ctx.save();if(o.headShake)ctx.translate(3.2*Math.sin(world.t*10),.5*Math.cos(world.t*20));
   if(o.parka){circle(0,-45,14,"#d9d1bb");circle(0,-45,11,shirt);}
   circle(0,-45,9,skin);
   ctx.fillStyle=hair;
   if(name==="Adam"||name==="Paul Erdős"){
     // Sparse hair at the sides; conspicuous bald crown.
     ctx.beginPath();ctx.moveTo(-9,-49);ctx.quadraticCurveTo(-9,-55,-4,-53);ctx.lineTo(-5,-47);ctx.lineTo(-7,-43);ctx.lineTo(-9,-44);ctx.closePath();ctx.fill();
     ctx.beginPath();ctx.moveTo(9,-49);ctx.quadraticCurveTo(9,-55,4,-53);ctx.lineTo(5,-47);ctx.lineTo(7,-43);ctx.lineTo(9,-44);ctx.closePath();ctx.fill();
   }else if(name==="Jakub"){
     ctx.beginPath();ctx.moveTo(-10,-43);ctx.quadraticCurveTo(-12,-58,0,-56);
     ctx.quadraticCurveTo(12,-58,10,-43);ctx.lineTo(7,-45);
     ctx.quadraticCurveTo(5,-52,0,-53);ctx.quadraticCurveTo(-6,-51,-7,-45);ctx.closePath();ctx.fill();
   }else if(name==="Eva"){
     ctx.beginPath();ctx.moveTo(-9,-48);ctx.quadraticCurveTo(-10,-59,1,-57);ctx.quadraticCurveTo(11,-57,9,-45);ctx.quadraticCurveTo(6,-53,-1,-53);ctx.quadraticCurveTo(-5,-51,-9,-48);ctx.closePath();ctx.fill();
   }else ctx.fillRect(-7,-53,14,5);
   if(name==="Max"){
     ctx.beginPath();ctx.moveTo(-9,-48);ctx.quadraticCurveTo(-11,-59,0,-57);ctx.quadraticCurveTo(10,-58,9,-48);ctx.lineTo(4,-52);ctx.lineTo(-5,-50);ctx.closePath();ctx.fill();
   }else if(name==="John"){
     // Black, rounded Stone Age cartoon quiff with a distinctive scalloped fringe.
     ctx.beginPath();ctx.moveTo(-9,-47);ctx.lineTo(-10,-53);ctx.quadraticCurveTo(-8,-60,0,-57);ctx.quadraticCurveTo(8,-61,12,-53);ctx.lineTo(7,-49);ctx.lineTo(3,-53);ctx.lineTo(-1,-49);ctx.lineTo(-5,-52);ctx.closePath();ctx.fill();
   }else if(name==="Andy"||name==="Jumbík"){
     ctx.beginPath();ctx.moveTo(-9,-49);ctx.quadraticCurveTo(-12,-58,0,-56);ctx.quadraticCurveTo(11,-56,9,-49);ctx.lineTo(1,-52);ctx.lineTo(-6,-49);ctx.closePath();ctx.fill();
   }
   if(name==="DBW"||name==="Peter"||name==="Andrew"||o.glasses){ctx.strokeStyle="#303e54";ctx.lineWidth=1;ctx.strokeRect(-6,-48,5,4);ctx.strokeRect(1,-48,5,4);line(-1,-46,1,-46,"#303e54");}
   if(name==="Peter")circle(0,-40,4,"#f5f3ed");
   if(name==="Petra"){ctx.fillStyle=hair;ctx.fillRect(-9,-54,18,6);ctx.fillRect(-9,-51,3,7);}
   if(o.santa){
     ctx.fillStyle="#f7f5ea";ctx.beginPath();ctx.moveTo(-8,-43);ctx.quadraticCurveTo(-11,-31,0,-28);ctx.quadraticCurveTo(11,-31,8,-43);ctx.lineTo(3,-40);ctx.lineTo(-3,-40);ctx.closePath();ctx.fill();
   }
   if(o.santaHat??o.santa){
     ctx.fillStyle="#c22c40";ctx.beginPath();ctx.moveTo(-11,-53);ctx.quadraticCurveTo(-2,-75,13,-63);ctx.lineTo(15,-55);ctx.lineTo(8,-53);ctx.closePath();ctx.fill();
     line(-11,-53,11,-53,"#fff9ec",4);circle(15,-55,4,"#fff9ec");
   }
   if(o.spy){ctx.fillStyle="#28324c";ctx.fillRect(-13,-54,26,4);ctx.fillRect(-8,-63,16,11);ctx.fillRect(-8,-48,16,5);}
   else if(o.shades){ctx.fillStyle="#232833";ctx.fillRect(-7,-49,14,5);line(-8,-48,-10,-49,"#232833",1.5);line(8,-48,10,-49,"#232833",1.5);}
   else if(pose!=="sleep"){circle(-3,-45,1,"#233b57");circle(3,-45,1,"#233b57");if(o.speaking){ctx.fillStyle="#934a48";ctx.beginPath();ctx.ellipse(0,-39,2.2,1.0+1.1*Math.abs(Math.sin(world.t*9)),0,0,Math.PI*2);ctx.fill();}else if(o.sad){line(-3,-38,0,-41,"#974f43",1);line(0,-41,3,-38,"#974f43",1);}else if(o.happy||pose==="cheer"){line(-3,-40,0,-38,"#974f43",1);line(0,-38,3,-40,"#974f43",1);}}
   if(name==="Max"){
     // Full ginger beard ending in a long tied plait (cop), over a white shirt.
     ctx.fillStyle=hair;ctx.beginPath();ctx.moveTo(-8,-43);ctx.quadraticCurveTo(-10,-35,-4,-29);ctx.lineTo(-4,-23);ctx.quadraticCurveTo(0,-18,4,-23);ctx.lineTo(4,-29);ctx.quadraticCurveTo(10,-35,8,-43);ctx.lineTo(4,-40);ctx.lineTo(-4,-40);ctx.closePath();ctx.fill();
     for(let k=0;k<5;k++){const yy=-31+k*2.5;line(-3.8,yy,3.8,yy+2,"#f29b50",1.8);line(3.8,yy,-3.8,yy+2,"#8e4124",1.1);}
     line(-4,-20,4,-20,"#1b2436",2);circle(0,-17,3.2,hair);
   }
   ctx.restore();
   if(o.ups){line(-8,-35,0,-24,"#9aafbd",1);line(8,-35,0,-24,"#9aafbd",1);ctx.fillStyle="#8de4bf";ctx.fillRect(2,-31,7,8);text("⚡",5.5,-27,7,"#263847",900);}
   if(o.parka){line(-8,-35,0,-25,"#d9d1bb",2);line(8,-35,0,-25,"#d9d1bb",2);}
   if(o.conference){text("MCW",0,-28,6,"#f0e9d5",900);for(const d of [-1,1])line(d*4,-25,0,-20,"#e6ca83",.7);circle(0,-20,1.7,"#e6ca83");}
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
 const ny=y-(pose==="sleep"?36:name==="Adam"&&!o.sport?81:65)*sz+(o.nameOffsetY||0);
 if(name==="Eva"){ctx.fillStyle="#19364b";ctx.fillRect(x-16*sz,ny-7*sz,32*sz,14*sz);}
 text(name,x+(o.nameOffsetX||0),ny,Math.max(9,10*sz),"#ffebc9",800);
}
// One shared campus performance, not a cutaway or a second animation world.
export function drawPenguinShow(ctx,world,deps,s,cast){
 const {W,ground:g}=world,{line,circle,text}=deps;
 const z=Math.min(1.45,W/430),a=penguinLayout(W,g,z,s,cast);
 const ellipse=(x,y,rx,ry,color)=>{ctx.beginPath();ctx.fillStyle=color;ctx.ellipse(x,y,rx,ry,0,0,Math.PI*2);ctx.fill();};
 const polygon=(points,color)=>{ctx.beginPath();ctx.moveTo(...points[0]);points.slice(1).forEach(p=>ctx.lineTo(...p));ctx.closePath();ctx.fillStyle=color;ctx.fill();};
 const ink='#192a40',gold='#ffdfa3',wood='#c58a53';
 const {host,slots,penguins,unfold}=a;
 // Jakub brings a stack of foldable boxes which expand into six identical
 // numbered boxes. Their front panels hide the feet of actual occupants.
 if(s<9&&s>=4.5){
   ctx.save();ctx.globalAlpha=1-unfold;ctx.fillStyle=wood;
   for(let i=0;i<6;i++)ctx.fillRect(host.x+12*z,host.y-(8+i*3)*z,18*z,2.1*z);
   ctx.restore();
 }
 if(unfold>0){
   for(const box of slots){
     const x=box.x,by=box.y+13*z,rx=box.width/2,h=20*z*unfold;
     ctx.save();ctx.globalAlpha=unfold;
     polygon([[x-rx,by-h],[x+rx,by-h],[x+rx*.76,by-h-6*z],[x-rx*.76,by-h-6*z]],'#714b39');
     ctx.fillStyle='#9f704d';ctx.fillRect(x-rx,by-h,2*rx,h);
     line(x-rx,by-h,x+rx,by-h,'#efc68e',1.2*z);
     ctx.restore();
   }
 }
 // Original caricatures: human-height penguins with distinctive historical
 // hair, clothes and props, all drawn at the same scale as Jakub.
 function penguin(p){
   const {i,x,y,walking,cheer,settled,speaking,reaction}=p;
   const excited=reaction==="welcome",angry=reaction==="object",worried=reaction==="worried";
   const bob=walking?Math.abs(Math.sin(s*9+i*.72))*2.2*z:cheer?3*z*Math.abs(Math.sin(s*6+i)):speaking&&excited?2.5*z*Math.abs(Math.sin(s*8)):0;
   ellipse(x,y+1,13*z,3*z,'#0e203788');
   ctx.save();ctx.translate(x,y-bob);ctx.scale(z,z);ctx.rotate(walking?.08*Math.sin(s*9+i):speaking&&angry?.11*Math.sin(s*15):speaking&&excited?.06*Math.sin(s*8):0);
   const accent=['#8ba875','#a3c4e0','#bc9567','#9ea9c2','#937ab8','#9b6b66','#d3ac69'][i];
   const stride=walking?Math.sin(s*9+i)*3.1:0;
   for(const d of [-1,1])ellipse(d*7+stride*d,-1,6,2.8,'#e4ad55');
   ellipse(0,-25,13,25,'#253145');ellipse(0,-22,9.3,18.3,'#f8f2de');
   for(const d of [-1,1]){
     ctx.save();ctx.translate(d*11,-29);ctx.rotate(d*(cheer?.8+.35*Math.sin(s*9+i):speaking?.9+.55*Math.sin(s*12+i):angry?.48+.18*Math.sin(s*7+i):excited?.55+.30*Math.sin(s*5+i):.22+.16*Math.sin(s*9+i)*Number(walking)));
     ellipse(0,7,3.8,12.7,'#35445a');ctx.restore();
   }
   ellipse(0,-45,12,12,'#273248');ellipse(0,-44,8.5,9.4,'#fff2dc');
   // Stylised penguin costumes, not historical portrait claims.
   if(i===0){ // Ramsey: sweeping hair, college tie
     ellipse(-2,-54,9,3.8,'#9b795a');
   }else if(i===1){ // Halpern: dark hair and glasses
     ellipse(0,-54,9,3.8,'#4c4542');
   }else if(i===2){ // Läuchli: grey hair, russet scarf
     ellipse(-9,-51,3.5,4,'#c7c7c4');ellipse(9,-51,3.5,4,'#c7c7c4');
     ellipse(0,-55,8,2.4,'#c7c7c4');
   }else if(i===3){ // Milliken: neat hair and glasses
     ellipse(0,-54,9,3.5,'#786552');
   }else if(i===4){ // Hales: pale swept hair
     ellipse(0,-55,9,3.6,'#d7d4ca');ellipse(-8,-51,3,3,'#d7d4ca');
   }else if(i===5){ // Jewett: dark swept hair and burgundy tie
     ellipse(-2,-54,9,3.8,'#5a4940');
   }else{ // Hindman: white side hair, round glasses, little satchel
     ellipse(-9,-51,3.7,3,'#cbd2d5');ellipse(9,-51,3.7,3,'#cbd2d5');
     line(-9,-29,11,-10,'#b99966',1.5);ctx.fillStyle='#96764f';ctx.fillRect(7,-20,8,11);
   }
   circle(-3.6,-45,1.1,ink);circle(3.6,-45,1.1,ink);
   if([1,3,6].includes(i)){ctx.strokeStyle='#595d68';ctx.lineWidth=.85;for(const d of [-1,1]){ctx.beginPath();ctx.arc(d*4,-45,3,0,Math.PI*2);ctx.stroke();}line(-1,-45,1,-45,'#595d68',.9);}
   if(angry){
     line(-7,-49,-1.7,-47,'#382538',1.45);line(7,-49,1.7,-47,'#382538',1.45);
   }else if(worried){line(-7,-47,-1.7,-49,'#645147',1.1);line(7,-47,1.7,-49,'#645147',1.1);}
   polygon([[-3.4,-41],[3.4,-41],[0,-37]],'#df9e4e');
   if(speaking)ellipse(0,-38.5,2.4,.8+1.4*Math.abs(Math.sin(s*13)),ink);
   if(excited){circle(-6,-42,1.8,'#e6a591');circle(6,-42,1.8,'#e6a591');}
   line(-8,-35,8,-35,accent,3.5);
   polygon([[-2,-34],[2,-34],[3.6,-22],[0,-18],[-3.6,-22]],accent);
   // Each little mathematical emblem refers to the mathematician's field.
   if(i===0){ // Ramsey: monochromatic triangle
     ctx.strokeStyle='#617d65';ctx.lineWidth=1.1;ctx.beginPath();ctx.moveTo(-5,-22);ctx.lineTo(0,-12);ctx.lineTo(5,-22);ctx.closePath();ctx.stroke();
   }else if(i<=3){ // tree theorems
     line(0,-20,0,-13,accent,1.1);line(0,-17,-5,-22,accent,1.1);line(0,-17,5,-22,accent,1.1);
   }else if(i<=5){ // Hales–Jewett lines in a word cube
     for(let k=0;k<3;k++)for(let j=0;j<3;j++)circle(-4+4*k,-22+4*j,.85,k===j?accent:'#8b98a4');
   }else{ // Hindman: finite sums
     text('Σ',0,-15,9,accent,850);
   }
   ctx.restore();
   // Offset the randomly chosen roommates; emphasize whoever is speaking.
   const shared=p.sharing,off=p.sharedSide*6*z*shared;
   const ny=y-65*z-bob-(p.sharedSide===-1?13*z*shared:0);
   text(p.name,x+off,ny,Math.min(11*z,W*.027),speaking?(angry?'#ffab98':'#9ce5d2'):gold,800);
   if(reaction&&reaction!=='watch'){
     const mark=speaking?(angry?'!!':'♥'):worried?'?':angry?'!':'♥';
     // A whole chorus reacts even when only one penguin has the floor.
     text(mark,x,ny-13*z,Math.min((speaking?16:11)*z,W*.036),angry?'#ff9b88':worried?gold:'#a9eacf',850);
   }
 }
 const layers=[...penguins.map(p=>({y:p.y,draw:()=>penguin(p)})),{y:host.y,draw:()=>drawCharacter(ctx,{...world,t:s},deps,"Jakub",host.x,host.y,{shirt:'#5c8fa9',scale:z,pose:host.walking?'stand':s>=32?'cheer':a.stage==='debate'?'stand':'lecture',walk:host.walking?1.7:0,facing:host.facing,happy:true,speaking:s>=7&&s<17||a.stage==="proof"})}];
 layers.sort((p,q)=>p.y-q.y).forEach(p=>p.draw());
 if(unfold>0){
   for(const b of slots){
     const rx=b.width/2,h=12*z*unfold,by=b.y+13*z,shared=b.occupants.length===2;
     ctx.save();ctx.globalAlpha=unfold;
     ctx.fillStyle=shared?'#d8aa55':wood;ctx.fillRect(b.x-rx,by-h,rx*2,h);
     ctx.strokeStyle=shared?'#fff0a8':'#eec18f';ctx.lineWidth=shared?2*z:1*z;ctx.strokeRect(b.x-rx,by-h,rx*2,h);
     text(String(b.i+1),b.x,by-h/2,Math.max(8,9*z),ink,850);
     if(shared&&s>=32){
       const rr=rx+4*z;ctx.strokeStyle='#ffe897';ctx.lineWidth=2*z;ctx.beginPath();ctx.ellipse(b.x,b.y-26*z,rr,37*z,0,0,2*Math.PI);ctx.stroke();
     }
     ctx.restore();
   }
 }
 // The mathematical explanation sits in the middle sky, well below the HUD
 // and above the scenery, rather than obscuring the animals or audience.
 const width=Math.min(W-20,390*z),cy=Math.max(270,g-280),fs=Math.min(17*z,W*.040);
 const turn=a.turn;
 const message=s<7?'JAKUB AND THE SEVEN MATHEMATICAL PENGUINS':s<10?'7 penguins · 6 identical boxes':s<17?'One penguin per box…':s<32?a.message:'7 > 6  ⇒  two penguins in one box';
 ctx.save();ctx.globalAlpha=smooth(s/.8)*smooth((PENGUIN_SPAN-s)/1.5);
 ctx.fillStyle='#142c47f2';ctx.fillRect(W/2-width/2,cy-30*z,width,60*z);
 ctx.strokeStyle=turn?(turn.stance==='object'?'#ff9b88':'#9ce5d2'):s>=32?'#ffe191':'#87b6d2';ctx.lineWidth=1.3;ctx.strokeRect(W/2-width/2,cy-30*z,width,60*z);
 text('PIGEONHOLE PRINCIPLE',W/2,cy-20*z,Math.min(10*z,W*.027),'#9ce5d2',850);
 if(turn){
   const names=turn.speaker===undefined?'':a.penguins.find(p=>p.i===turn.speaker).name+' → '+a.penguins.find(p=>p.i===turn.target).name;
   text(names+(turn.stance==='object'?'  ·  OBJECTION!':'  ·  COME IN!'),W/2,cy-7*z,Math.min(12*z,W*.030),turn.stance==='object'?'#ffb09c':'#a9ead2',850);
   // Wrap short mathematical quips to two lines at the available width.
   const size=Math.min(14*z,W*.034),limit=(width-12)/(size*.57),lines=[''];
   for(const word of turn.text.split(' ')){
     const k=lines.length-1,joined=lines[k]?lines[k]+' '+word:word;
     if(joined.length>limit&&lines[k])lines.push(word);else lines[k]=joined;
   }
   for(let j=0;j<lines.length;j++)text(lines[j],W/2,cy+7*z+j*12*z,Math.min(size,(width-12)/(lines[j].length*.57)),gold,750);
 }else{
   let labelSize=fs;
   if(message.length*labelSize*.56>width-12)labelSize=(width-12)/(message.length*.56);
   text(message,W/2,cy+1*z,labelSize,gold,850);
   if(s>=32&&s<35)text(a.penguins.find(p=>p.i===a.cast.remaining).name+' + '+a.penguins.find(p=>p.i===a.cast.roommate).name+' — Q.E.D.!',W/2,cy+19*z,Math.min(10*z,W*.027),'#9ce5d2',750);
 }
 ctx.restore();
}

// A miniature proscenium: the fictional mathematical tragedy is performed
// by the maestro and four mechanical chamber musicians, using original art.
function drawPinskerOpera(ctx,world,deps,e){
 const {line,poly,circle,text}=deps,{W,H,ground}=world;
 const w=340,h=253,z=Math.min(1.48,(W-16)/w),x=W/2-w*z/2,y=Math.max(142,Math.min(H*.27,ground-110-h*z));
 const floor=160,gold="#e8c889",rose="#e8a4ab",ivory="#fff2d6",ink="#23182d",steel="#9fbacc";
 const show=smooth(e.s/1.6)*smooth((32-e.s)/1.5),bow=e.stage==="bows";
 const opening=smooth((e.s-2)/2),closing=smooth((e.s-29)/2);
 const curtain=(1-opening*(1-closing))*140;
 ctx.save();ctx.translate(x,y);ctx.scale(z,z);ctx.globalAlpha=show;
 ctx.fillStyle="#1c1328";ctx.fillRect(0,0,w,h);ctx.strokeStyle=gold;ctx.lineWidth=1.5;ctx.strokeRect(0,0,w,h);
 ctx.fillStyle="#352039";ctx.fillRect(2,2,w-4,38);
 text("THE LAMENT OF THE INFINITE REDUCTS",w/2,13,10.6,gold,850);
 text("THOMAS'S CONJECTURE  ·  TRAGIC OPERA IN ONE ACT",w/2,29,8.1,"#e7c9bc",750);
 ctx.save();ctx.beginPath();ctx.rect(5,41,w-10,floor+5-41);ctx.clip();
 ctx.fillStyle="#241c35";ctx.fillRect(5,41,w-10,floor-41);
 // Footlights and a painted moon above the symbolic tower of reducts.
 poly([[136,40],[202,40],[262,floor],[82,floor]],"#50384b");
 ctx.fillStyle="#352638";ctx.fillRect(5,151,w-10,15);
 line(5,151,w-5,151,"#684b50",1);
 for(let i=0;i<8;i++){const xx=18+i*43;circle(xx,155,2.1,"#fbd99d");}
 // A scenic arch and descending stack of hypothetical reducts. Its
 // incomplete dashed links stand for the missing non-definability proof.
 const depth=e.stage==="arrival"||e.stage==="overture"?1:e.stage==="aria"?Math.min(5,1+Math.floor((e.s-9)/1.2)):5;
 const crumble=e.stage==="lament"?smooth((e.s-21)/5.5):e.stage==="bows"?1:0;
 for(let k=depth-1;k>=0;k--){
   const xx=170+Math.sin(k*1.6)*crumble*65,yy=67+k*12+crumble*18+k*crumble*4;
   if(k<depth-1){ctx.save();ctx.setLineDash([2,3]);line(xx,yy+9,170+Math.sin((k+1)*1.6)*crumble*65,yy+12+crumble*4,rose,1);ctx.restore();}
   ctx.fillStyle="#43334f";ctx.fillRect(xx-15,yy-5,30,11);ctx.strokeStyle=k===depth-1?"#e8c889":"#987f91";ctx.strokeRect(xx-15,yy-5,30,11);
   text("R"+(k+1),xx,yy+1,7.5,ivory,750);
 }
 if(depth>=5)text(crumble>.5?"… ?":"⋮",170,122+crumble*13,15,rose,850);
 // Maestro and orchestra enter with their instruments, then take their stations.
 const enter=smooth(e.s/4),leave=smooth((e.s-29)/3),drift=(1-enter+leave)*330;
 const maestroX=170+drift,maestroY=150,conduct=e.stage!=="arrival"&&!bow;
 drawCharacter(ctx,world,deps,"Michael Pinsker",maestroX,maestroY,{scale:1.04,shirt:"#572c44",pose:bow?"stand":conduct?"lecture":"run",walk:conduct||bow?0:1.7,facing:conduct?1:-1,speaking:conduct&&e.stage!=="overture",happy:bow,glasses:true,nameOffsetY:-28});
 // A conductor's baton follows the music; the libretto is in the surtitles.
 if(conduct){const beat=Math.sin(e.s*Math.PI*4),bx=maestroX+24,by=maestroY-43;line(bx,by,bx+14,by-17+beat*6,ivory,1.9);circle(bx+14,by-17+beat*6,1,gold);}
 const players=[{x:39,name:"Violin",color:"#bd9362"},{x:105,name:"Cello",color:"#bd9362"},{x:235,name:"Harp",color:"#d5ac66"},{x:301,name:"Timpani",color:"#d5ac66"}];
 for(let i=0;i<players.length;i++){
   const player=players[i],px=player.x+drift,py=150,beat=Math.sin(e.s*Math.PI*4+i*.8),playing=conduct;
   drawCharacter(ctx,world,deps,player.name,px,py,{robot:true,shirt:i%2?"#aa8d78":"#819aac",scale:.77,pose:bow?"cheer":playing?"stand":"run",walk:playing||bow?0:1.8,facing:i<2?1:-1,happy:bow,nameOffsetY:-4});
   if(i===0||i===1){
     const isCello=i===1,cx=px+(isCello?12:7),cy=py-(isCello?19:31),r=isCello?9:6;
     circle(cx,cy,r,player.color);circle(cx,cy-r*.73,r*.67,player.color);line(cx,cy,cx+(isCello?0:13),cy-(isCello?24:7),"#805548",3);
     line(cx,cy-r*.8,cx+(isCello?0:13),cy-(isCello?24:7),ivory,.8);
     // Moving bows, not just instrument icons.
     line(cx-12+(playing?beat*5:0),cy+7,cx+13+(playing?beat*5:0),cy-7,"#fbdf9c",1.3);
     if(isCello)line(cx,cy+r,cx,py+1,steel,1.3);
   }else if(i===2){
     const a=px-10,b=py-32;
     poly([[a-6,b+31],[a-6,b-4],[a+22,b+31]],"#554046",gold);
     for(let j=1;j<=6;j++)line(a-5+j*4,b+30,a-5+j*4,b-4+j*5.5,ivory,.8);
     circle(a+5+(playing?beat*6:0),b+17,2,steel);
   }else{
     for(let j=0;j<2;j++){const a=px-13+j*19,b=py-13;poly([[a-9,b-2],[a+9,b-2],[a+6,b+9],[a-6,b+9]],"#a36d59",gold);ctx.beginPath();ctx.ellipse(a,b-2,9,3,0,0,Math.PI*2);ctx.fillStyle=ivory;ctx.fill();line(a,b-5,a+(j?-7:7),b-17+(playing?beat*(j?4:-4):0),steel,1.6);}
   }
   if(playing&&Math.floor(e.s*2+i)%4===0)text(i%2?"♪":"♫",px,py-66,11,ivory,750);
 }
 ctx.restore();
 // Curtains draw open as they enter, and close on the final chord.
 for(const side of [-1,1]){
   const edge=side<0?5:w-5;
   const cw=15+curtain;
   poly([[edge,39],[edge+side*-cw,39],[edge+side*-(cw*.72),90],[edge+side*-cw,163],[edge,163]],"#76263f","#a24f57");
   for(let j=1;j<=5;j++){const q=j/6;line(edge+side*-cw*q,40,edge+side*-cw*q*.73,90,"#9f4b58",1.2);line(edge+side*-cw*q*.73,90,edge+side*-cw*q,162,"#4c1c37",1.2);}
   circle(edge+side*-cw*.73,96,3,gold);
 }
 ctx.fillStyle="#391b31";ctx.fillRect(5,39,w-10,7);line(5,46,w-5,46,gold,1);
 // The entire sung libretto is legible even with audio muted.
 ctx.fillStyle="#100f20";ctx.fillRect(5,167,w-10,80);
 text(e.heading,w/2,179,10,gold,800);
 e.lines.forEach((s,i)=>text(s,w/2,197+15*i,Math.min(11,11*(w-20)/Math.max(1,ctx.measureText(s).width)),ivory,650));
 text("FICTIONAL MATHEMATICAL CABARET",w/2,239,7.5,"#bca5b3",750);
 ctx.restore();
}
// A fictional theatre sketch; the exact-threshold problem is real.
export function drawBalkoPerformance(ctx,world,deps,e){
 const {line,poly,circle,text}=deps,{W,H,ground}=world;
 const w=424,h=270,z=Math.min(1.38,(W-16)/w,(ground-118)/h);
 const x=(W-w*z)/2,y=Math.max(112,Math.min(H*.31,ground-12-h*z));
 const gold="#ffdfa1",ivory="#fff2db",mint="#a9efd1",rose="#ff9e92",ink="#182a31";
 const arrival=smooth(e.s/3.5),leave=smooth((e.s-37)/3),drift=-(1-arrival)*385+leave*385;
 const finale=e.stage==="finale",angry=["objection","trap","finale"].includes(e.stage);
 ctx.save();ctx.translate(x,y);ctx.scale(z,z);ctx.globalAlpha=e.blend;
 ctx.fillStyle="#13252f";ctx.fillRect(0,0,w,h);ctx.strokeStyle=gold;ctx.lineWidth=1.5;ctx.strokeRect(0,0,w,h);
 ctx.fillStyle="#2b3847";ctx.fillRect(2,2,w-4,34);
 text("THE UNHAPPY HAPPY ENDING",w/2,13,13,gold,900);
 text("ERDŐS–SZEKERES CONJECTURE  ·  A MATHEMATICAL CABARET",w/2,28,8.5,ivory,750);
 ctx.save();ctx.beginPath();ctx.rect(5,37,w-10,168);ctx.clip();
 ctx.fillStyle="#22443e";ctx.fillRect(74,42,276,82);ctx.strokeStyle="#b49e71";ctx.lineWidth=2;ctx.strokeRect(74,42,276,82);
 if(e.stage==="arrival"){
   text("HAPPY ENDING?",212,69,18,gold,850);
   text("A very old puzzle for a very new robot",212,97,10.5,ivory,650);
 }else if(e.stage==="conjecture"){
   text("g(k) = 2^(k−2) + 1 ?",212,67,20,mint,900);
   text("planar points in general position  →  convex k-gon",212,97,9.5,ivory,700);
 }else if(e.stage==="geometry"){
   // Five vertices and a sixth, interior point: not a convex hexagon.
   const ps=Array.from({length:5},(_,i)=>[135+31*Math.cos(-Math.PI/2+i*2*Math.PI/5),83+31*Math.sin(-Math.PI/2+i*2*Math.PI/5)]);
   const u=smooth((e.s-11)/2);
   for(let i=0;i<5;i++){const a=ps[i],b=ps[(i+1)%5];line(...a,a[0]+u*(b[0]-a[0]),a[1]+u*(b[1]-a[1]),mint,1.8);}
   ps.forEach(p=>circle(...p,3,mint));circle(138,84,3.8,rose);
   text("5 hull vertices",262,66,12,mint,800);
   text("1 interior point",262,87,11,rose,800);
   text("Not a convex hexagon!",262,108,10.5,ivory,650);
 }else if(e.stage==="lower"){
   text("2^(k−2)",140,67,18,rose,850);text("2^(k−2) + 1",284,67,18,mint,850);
   text("lower-bound examples",140,88,9,ivory,650);text("conjectured threshold",284,88,9,ivory,650);
   line(187,103,238,103,gold,2);poly([[238,98],[247,103],[238,108]],gold);
   text("exactly one",212,115,8.5,gold,750);
 }else if(e.stage==="objection"){
   text("SMALL CASES",157,63,12,mint,850);text("ALL k",274,63,13,rose,850);
   for(let i=0;i<3;i++)text(i<Math.floor((e.s-23)*1.5)?"✓":"·",130+i*25,86,20,mint,850);
   text("?",274,93,26,rose,900);line(211,76,211,113,"#9fb5a7",1);
 }else if(e.stage==="trap"){
   text("Stronger ordered-hypergraph analogue",212,63,12,ivory,750);
   text("FALSE",212,88,23,rose,900);
   text("The geometric conjecture is still open.",212,111,10,mint,700);
 }else{
   text("ALL k   ·   EXACT BOUND",212,63,15,gold,900);
   text("REAL GEOMETRY",212,84,15,mint,900);
   text("Q.E.D.  ?",212,109,14,rose,850);
 }
 ctx.fillStyle="#283744";ctx.fillRect(5,184,w-10,22);
 line(5,184,w-5,184,"#927c63",1);
 const cast=[
   {name:"Martin Balko",x:61,shirt:"#357c70",hair:"#4e372b"},
   {name:"Paul Erdős",x:158,shirt:"#67667f",hair:"#e6e2d9",glasses:true},
   {name:"George Szekeres",x:257,shirt:"#796558",hair:"#e9e3d7",glasses:true}
 ];
 for(let i=0;i<cast.length;i++){
   const a=cast[i],px=a.x+drift,py=183;
   const walking=e.s<3.5||e.s>=37,active=e.speaker===a.name,chorus=finale;
   if(active||chorus)poly([[px-8,127],[px+8,127],[px+38,184],[px-38,184]],"#ffe6a51c");
   drawCharacter(ctx,world,deps,a.name,px,py,{scale:.96,shirt:a.shirt,hair:a.hair,glasses:a.glasses,
     walk:walking?1.8:0,pose:walking?"run":chorus?"cheer":active?"lecture":"stand",happy:chorus||!active,speaking:active||chorus,
     tilt:chorus?.23*Math.sin(Math.PI*smooth((e.s-35)/1.8)):0,nameOffsetY:75});
   if(i===0){
     // Squared green bottle; a stage prop, not a drinking animation.
     const bx=px+26,by=py-(active?37:22)+Math.sin(e.s*6)*(walking?2:0);
     ctx.fillStyle="#26734a";ctx.fillRect(bx-8,by-17,16,20);ctx.fillRect(bx-3,by-24,6,8);
     ctx.fillStyle="#c7a05a";ctx.fillRect(bx-4,by-26,8,4);
     ctx.fillStyle="#eeddb7";ctx.fillRect(bx-7,by-14,14,12);
     text("B",bx,by-8,9,"#276a49",900);text("Becherovka",bx,by+9,8.5,gold,800);
   }
 }
 const rx=365,ry=183;
 drawCharacter(ctx,world,deps,"Řehoř",rx,ry,{scale:.94,pose:angry?"think":"work",
   speaking:e.speaker==="Řehoř"||finale,annoyed:angry,nameOffsetY:75,facing:-1});
 ctx.fillStyle="#758697";ctx.fillRect(rx-32,ry-25,22,14);
 ctx.fillStyle=ink;ctx.fillRect(rx-30,ry-23,18,10);
 text(angry?"!?":"AI",rx-21,ry-18,8,angry?rose:mint,850);
 line(rx-35,ry-9,rx+10,ry-9,"#819aac",3);
 if(angry){
   const f=(e.s*2)%1;
   circle(rx+5+6*f,ry-63-13*f,2.5+3*f,"#cad3de66");
   text("!",rx+15,ry-57,16,rose,900);
 }
 ctx.restore();
 ctx.fillStyle="#0e1a25";ctx.fillRect(5,206,w-10,59);
 const fit=(str,max)=>Math.min(max,(w-18)/(Math.max(1,str.length)*.60));
 text(e.heading,w/2,216,fit(e.heading,12.7),gold,850);
 e.lines.forEach((s,i)=>text(s,w/2,232+14*i,fit(s,12.5),ivory,650));
 text("FICTIONAL DIALOGUE  ·  NO CLAIM THAT AI CAN NEVER SOLVE IT",w/2,259,8,"#9cb3c9",750);
 ctx.restore();
}
export function drawCabaret(ctx,world,{line,poly,circle,text,roman,graphTemplate}){
 const age=world.age,preview=world.research.previewCabaret,
   start=preview?.begin??world.research.banana?.end??world.researchStart,slots=preview?1:5,end=preview?.end??world.reviewStart??world.assemblyStart;
 if(age<start||age>=end||world.snow||penguinSceneAt(world.research,age)||pirateSceneAt(world.research,age,world.W)||evaSceneAt(world.research,age,world.W))return;
 const balko=balkoSceneAt(world.research,age);
 if(balko){drawBalkoPerformance(ctx,world,{line,poly,circle,text},balko);return;}
 const opera=pinskerOperaAt(world.research,age);
 if(opera){drawPinskerOpera(ctx,world,{line,poly,circle,text},opera);return;}
 const adam=adamSceneAt(world.research,age,world.W);
 if(adam?.fireworks||adam?.excel){drawAdamShow(ctx,world,{line,poly,circle,text},adam);return;}
 if(world.research.preview&&!preview)return;
 const duration=(end-start)/slots,elapsed=(age-start)/duration;
 const part=Math.min(slots-1,Math.max(0,Math.floor(elapsed))),raw=clamp(elapsed-part);
 // Act out the joke during the first 55%; hold the payoff, then fade.
 const u=clamp((raw-.06)/.52);
 const slot=preview??world.research.order[part];
 const math=slot.kind==="math";
 const mi=math?slot.index:0,i=math?0:activeJokes[slot.index];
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
 ctx.font="bold 13px system-ui";text(episode[0],W/2,11,Math.min(13,13*(W-16)/Math.max(1,ctx.measureText(episode[0]).width)),gold,850);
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
 }else if(i===23){
  robot("Řehořek",46);dbw(292);
  paper(126,83,"72 pp.",66,76);paper(221,83,"72 pp.",66,76);
  text(u>.5?"=":"diff",173,85,25,gold,850);
  text("0 changed pixels",173,39,11,green,800);
  if(u>.5)text("comments removed",173,125,9,gold,750);
 }else if(i<45){
  drawExpansionScene(ctx,world,{line,poly,circle,text,actor,paper,graph},i-24,u,gold,green,blue);
 }else{
  drawBibliographyScene(ctx,world,{line,poly,circle,text,actor,paper,graph,graphTemplate},i-45,u,gold,green,blue);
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

// Director's cut: each scene has its own moving props and a held punchline.
// The little stage is 340×178; keep the action between the title and captions.
function drawExpansionScene(ctx,world,{line,poly,circle,text,actor,paper,graph},i,u,gold,green,blue){
 const t=world.t,hot="#f3aa80",ink="#24344c",purple="#d2a9eb",floor=130;
 const f=smooth((u-.10)/.57),done=u>.68,lerp=(a,b,v=f)=>a+(b-a)*v;
 const person=(name,x,o={})=>actor(name,x,floor,{scale:.78,...o});
 const rehor=(x,o={})=>person("Řehoř",x,{foil:i<6,...o});
 const bot=(x,o={})=>person("Řehořek",x,o);
 function panel(x,y,w,h,s,color=blue,fill="#30465d",size=10){
   ctx.fillStyle=fill;ctx.fillRect(x-w/2,y-h/2,w,h);ctx.strokeStyle="#738ba2";ctx.lineWidth=1;ctx.strokeRect(x-w/2,y-h/2,w,h);
   ctx.font="800 "+size+"px system-ui";text(s,x,y,Math.min(size,size*(w-8)/Math.max(1,ctx.measureText(s).width)),color,800);
 }
 function payoff(s){if(done)panel(170,125,313,14,s,green,"#183b43",10);}
 function arrow(x,y,a,b,c=gold){line(x,y,a,b,c,1.6);const theta=Math.atan2(b-y,a-x);poly([[a,b],[a-6*Math.cos(theta-.5),b-6*Math.sin(theta-.5)],[a-6*Math.cos(theta+.5),b-6*Math.sin(theta+.5)]],c);}
 function mug(x,y,water=false){
   ctx.fillStyle="#e6eaf0";ctx.fillRect(x-7,y-10,14,19);ctx.fillStyle=water?"#9cdcf4":"#d99b41";ctx.fillRect(x-5,y-6,10,13);
   ctx.strokeStyle="#dbe4ee";ctx.strokeRect(x+7,y-5,5,10);if(!water)for(let k=0;k<3;k++)circle(x-4+k*4,y-9,2.4,"#fff1cb");
 }
 function steam(x,y,n=4){
   for(let k=0;k<n;k++){const a=(t*1.1+k*.33)%1;ctx.globalAlpha=(1-a)*.65;line(x+k*8-12+4*Math.sin(t+k),y-21*a,x+k*8-12,y-21*a-8,"#e3f5fa",2);ctx.globalAlpha=1;}
 }
 function spark(x,y,color=gold){for(let k=0;k<6;k++){const a=k*Math.PI/3+t*2,r=6+3*Math.sin(t*8+k);line(x+3*Math.cos(a),y+3*Math.sin(a),x+r*Math.cos(a),y+r*Math.sin(a),color,1.3);}}
 function scroll(x,y,w,h,label){
   ctx.fillStyle="#f4e3b9";ctx.fillRect(x-w/2,y-h/2,w,h);circle(x-w/2,y-h/2,3,"#dbbf88");circle(x+w/2,y+h/2,3,"#dbbf88");
   text(label,x,y-h/2+7,8,ink,800);
   for(let k=0;k<Math.floor((h-14)/6);k++)line(x-w/2+6,y-h/2+14+k*6,x+w/2-6,y-h/2+14+k*6,"#b2a78c",.8);
 }
 switch(i){
 case 0: { // SB macro
   rehor(48,{pose:"think"});person("Sofia",292,{pose:"work",glasses:true});
   paper(163,83,"TeX",92,68);panel(162,53,97,17,"SB: blue margin note","#e7f2ff","#355d8c",8);
   text(done?"3 − 2x":"2x − 3",163,84,15,ink,850);
   if(!done){
     person("Sam (fictional)",252,{spy:true,scale:.55});
     const x=lerp(90,163);circle(x,62,10,"#abc9df66");ctx.strokeStyle=gold;ctx.strokeRect(x-10,52,20,20);line(x+7,69,x+19,81,gold,3);
     if(Math.floor(t*6)%2)text("SB = ?",162,105,10,hot,850);
   }else{spark(205,58,green);text("Sofia ✓",163,106,10,"#37694e",850);}
   payoff("ISOMORPHIC INITIALS");break;
 }
 case 1: { // conference shirt
   const x=lerp(36,191);person("Sam (fictional)",x,{walk:done?0:2,conference:true});
   person("Honza",lerp(325,290),{conference:true});rehor(62,{pose:"think"});
   line(151,38,151,113,done?green:hot,2.5);line(143,38,143,112,"#c0d1e0",1);
   panel(151,43,108,19,done?"2 identical shirts!":"SCAN: MCW T-SHIRT",done?hot:green);
   text(done?"ALLY VERIFIED × 2":"Scanning…",234,58,9,gold,850);if(done)spark(151,68,hot);
   payoff("IDENTITY BY T-SHIRT: NOT A THEOREM");break;
 }
 case 2: { // sauna
   ctx.fillStyle="#6f493d";ctx.fillRect(15,37,310,82);
   for(let k=0;k<7;k++)line(15,45+11*k,325,45+11*k,"#9a6a50",1);
   person("Honza",50,{pose:"avoid"});person("DBW",115,{pose:"read"});person("John",290,{parka:true,happy:true,pose:"stand"});
   panel(236,43,113,16,"95 °C · FAIRBANKS SPRING",gold,"#44353a",8);
   // A tiny thermometer grows just as John's cup of tea remains steady.
   line(22,46,22,94,"#d7c3a8",5);line(22,94,22,lerp(91,48),hot,2.6);circle(22,96,4,hot);
   steam(170,84,7);mug(304,93,true);
   paper(195,87,"Thm 5.7",66,54);
   ctx.globalAlpha=1-f;text("q = 27",195,88+18*f,12,ink,850);ctx.globalAlpha=1;
   if(done)text("q ≡ 3 (mod 4)",195,95,8.5,"#37694e",850);
   payoff("q = 27 HAS REQUESTED A COOLER PROOF");break;
 }
 case 3: { // Urysohn decoy
   person("Andy",lerp(40,81),{shades:true,pose:done?"lecture":"think"});
   person("Honza",290,{pose:"read"});person("DBW",252,{scale:.60});
   panel(169,82,91,49,"","#b9e4f4","#142338");ctx.fillStyle="#8498b3";ctx.fillRect(113,107,112,6);
   for(let k=1;k<=4;k++){ctx.strokeStyle=k%2?purple:green;ctx.beginPath();ctx.arc(169,82,5+k*4+2*Math.sin(t*3+k),0,Math.PI*2);ctx.stroke();}
   text("URYSOHN?",169,61,9,gold,850);text("S∞",169,84,12,blue,850);
   panel(170,38,116,15,done?"3 fictional hours later":"DEADLINE 09:00",gold);
   payoff("ANDY: I DID NOT WRITE THAT WORD!");break;
 }
 case 4: { // treaty
   person("Honza",54,{happy:true});person("DBW",286,{happy:true});rehor(170,{pose:"read",scale:.64});
   for(let k=0;k<4;k++){const x=122+k*30;line(x,53,x,79,blue,1);circle(x-13*f,56,4,gold);circle(x+13*f,77,4,green);}
   panel(97,43,79,14,"50% HONZA",gold);panel(243,43,79,14,"50% DBW",green);
   mug(lerp(78,132),99);mug(lerp(263,208),99);text("LAST ORDERS",170,38,9,blue,850);
   payoff("JOINT CUSTODY OF THE TWO-GRAPH · 50/50");break;
 }
 case 5: { // refreshments aborted, no intoxication instructions
   person("Honza",46,{pose:"avoid"});rehor(286,{pose:"push"});person("DBW",93,{scale:.62});
   panel(170,41,149,19,"OBERWOLFACH PORTAL",gold);
   const y=lerp(49,100);ctx.fillStyle="#566d85";ctx.fillRect(117,53,106,Math.max(0,y-53));if(!done)text("EMERGENCY SHUTTER",170,67,8,blue,850);
   if(done){mug(147,91,true);mug(194,91,true);text("H₂O",170,75,13,green,850);}
   else{panel(143,95,48,25,"RUM",hot);panel(197,95,53,25,"BAIJIU",hot);}
   payoff("MANEUVER ABORTED · HYDRATION APPROVED ✓");break;
 }
 case 6: { // frozen manuscript
   panel(170,48,188,28,"RULE #1: MAIN-NEW.TEX IS FROZEN",gold,"#233c53",10);
   person("Sofia",170,{axe:true,pose:"lecture"});
   const x=done?32:lerp(30,115),y=done?308:lerp(310,225);
   person("Řehoř",x,{walk:2,pose:"read"});bot(y,{walk:2,pose:"read"});
   paper(x+18,94,"tiny diff",20,23,-.3);paper(y-17,94,"tiny diff",20,23,.3);
   if(done)for(let k=0;k<4;k++)paper(83+k*55,77+14*Math.sin(t*7+k),"diff",17,22,k*.4);
   payoff("RULE #1 IS NOW PRINTED ON BOTH ROBOTS");break;
 }
 case 7: { // revert
   bot(43,{pose:"think"});person("Honza",282,{pose:"push"});person("DBW",235,{pose:"push",scale:.66});rehor(111,{scale:.6,happy:true});
   paper(171,76,"TRUE TWINS",74,55);
   for(let k=0;k<4;k++)line(141,62+k*8,199,done?62+k*8:95-k*9,done?green:hot,1.5);
   line(225,108,225-25*f,67+22*f,gold,5);circle(225-25*f,67+22*f,6,hot);
   panel(170,40,158,16,done?"DBW PROOF RESTORED":"CAUTION: HELPFUL PATCH",done?green:hot);
   payoff("CRIMES REVERTED · 384fb11");break;
 }
 case 8: { // moose
   person("Honza",48,{pose:"push"});rehor(288,{pose:"think"});
   const width=lerp(67,113),x=160;panel(x,80,width,44,"",done?green:hot);
   const gx=lerp(65,160);for(let k=0;k<81;k++){const px=gx+18*Math.cos(k*2.39996)*Math.sqrt((k+1)/81),py=80+18*Math.sin(k*2.39996)*Math.sqrt((k+1)/81);circle(px,py,1.0,done?green:gold);}
   text("Paley(81)",gx,48,9,gold,850);panel(160,108,87,13,done?"capacity: 128":"capacity: 72",done?green:hot);if(!done)spark(201,69,hot);
   // A little moose with an eight-vertex, cycle-plus-opposites antler badge.
   const mx=248,my=87;circle(mx,my,10,"#aa8262");circle(mx+8,my+5,6,"#cc9e76");
   circle(mx+4,my-2,1.3,ink);line(mx-5,my+7,mx-7,my+14,"#a6c9d1",2);circle(mx-7,my+14,2.4,done?green:hot);
   for(const d of [-1,1]){line(mx+d*6,my-5,mx+d*14,my-18,"#c3ae88",2);line(mx+d*11,my-14,mx+d*18,my-26,"#c3ae88",2);}
   graph("Wagner",248,47,15,green,t*.3);text("MOOSE IT",248,106,8,gold,850);
   payoff("MAX_VERTICES = 128 · MOOSE BACKUP ONLINE");break;
 }
 case 9: { // two diagonals
   rehor(43,{carbonated:true});bot(298,{pose:"cheer"});
   const p=[[137,51],[205,51],[205,109],[137,109]];
   for(let k=0;k<4;k++){line(...p[k],...p[(k+1)%4],blue,1.5);circle(...p[k],3.6,blue);text(["1","2","5","4"][k],p[k][0]+(k===0||k===3?-9:9),p[k][1],9,gold,800);}
   line(...p[0],...p[2],hot,2);text("−1",157,68,11,hot,850);
   if(u>.34){line(...p[1],lerp(p[1][0],p[3][0]),lerp(p[1][1],p[3][1]),green,2.6);text("+2",190,91,11,green,850);}
   payoff("THE OTHER DIAGONAL · NEW TECHNOLOGY");break;
 }
 case 10: { // Victorian
   rehor(46,{monocle:true,pose:"read"});person("Honza",289,{pose:"work"});person("Sofia",245,{scale:.62,pose:"read"});
   if(!done)scroll(116,82,64,lerp(65,30),"I humbly…");
   ctx.fillStyle="#637c94";ctx.fillRect(157,66,52,35);circle(172,75,7,ink);circle(192,75,7,ink);
   line(205,78,223,80,gold,2);circle(223,80,4,gold);
   if(done)panel(122,83,88,27,"q²² → q²⁶","#315b49","#e9d9aa",15);
   text("DE-HUMOURISER",183,57,8,gold,850);
   payoff("JUST THE BOUND, PLEASE");break;
 }
 case 11: { // alibi
   person("Honza",56,{happy:true});person("DBW",119,{happy:true});rehor(205,{pose:"push"});person("Sofia",lerp(328,289),{pose:"read"});
   mug(66,99);mug(123,99);steam(99,75,6);
   const y=lerp(40,82);panel(155,y,196,33,"100% SMITH NORMAL FORM",gold,"#284657",11);
   if(u>.4)text("DEFINITELY NO SAUNA",155,y+10,8,blue,850);
   steam(120,Math.min(62,y-19),4);payoff("ALIBI: 94% PLAUSIBLE · STEAM: 100%");break;
 }
 case 12: { // binary flag
   person("Honza",50,{pose:"work"});person("Sofia",290,{pose:"read"});rehor(244,{scale:.64});
   const y=lerp(76,117);panel(143,y,94,30,"main.tex",blue,"#575e6e");
   ctx.strokeStyle=gold;ctx.strokeRect(140,y+7,6,6);ctx.beginPath();ctx.arc(143,y+7,2.5,Math.PI,0);ctx.stroke();
   text("BINARY FILE",143,y-22,9,hot,850);
   if(u>.2)paper(lerp(143,214),lerp(76,65),"main-new.tex",80,43,-.1);
   payoff("MAIN-NEW FOREVER · OLD FILE RETIRES");break;
 }
 case 13: { // Peter citation
   rehor(43,{pose:"think"});person("DBW",245,{pose:"read"});person("Peter",298,{happy:true});
   for(let k=0;k<7;k++)paper(109+2*Math.sin(t*7+k),112-k*7,"n ≤ 11",41,23,k*.05);
   paper(lerp(245,174),74,"Cameron 1977",82,43,-.08);
   graph("C₅",280,47,13,green);text("Thm 3.4",174,43,10,gold,850);
   payoff("TWO-GRAPH CAVALRY · ONE REFERENCE");break;
 }
 case 14: { // T(5) ambiguity
   person("Peter",47,{pose:"work"});person("Sofia",291,{pose:"work"});
   const a=lerp(85,126),b=lerp(254,217);
   // T(5) is the complement of Petersen, not Petersen itself.
   graph("Triangular T(5)",a,83,26,blue);graph("C₅",b,83,23,purple);
   panel(a,47,64,17,"T(5)",gold);panel(b,47,64,17,done?"Δ(x)":"T(5)",done?green:hot);
   text(done?"Names disambiguated":"Same badge ≠ same graph",170,113,9,gold,850);
   payoff("SECTION 5: IDENTITY CRISIS RESOLVED");break;
 }
 case 15: { // British understatement
   person("DBW",47,{pose:"read"});person("Honza",297,{happy:true});
   rehor(222,{carbonated:u>.30,pose:done?"cheer":"think"});
   panel(113,68,77,36,done?"properly good":"okay.",done?green:gold);
   if(u>.32){spark(222,49,green);text("BRAIN v4.0",222,42,9,blue,850);}
   graph("Schläfli",152,101,18,green,t*.2);
   payoff("BRITISH PRAISE: SYSTEM-WIDE UPGRADE");break;
 }
 case 16: { // definite articles, editorial gestures only
   person("Andrew",51,{pose:"work"});person("Honza",293,{happy:true});rehor(250,{scale:.56});
   panel(173,53,202,22,"___ group preserves ___ graph",gold);
   for(let k=0;k<2;k++){const target=94+k*108,px=lerp(71,target),py=lerp(91,70);text("^the",px,py,11,hot,850);}
   if(done)panel(173,86,180,22,"the group preserves the graph",green);
   mug(68,108);mug(279,108);
   payoff("DEFINITE ARTICLES +2 · THE END");break;
 }
 case 17: { // q=2, no substitute for proof
   person("Sofia",43,{pose:"work"});rehor(297,{pose:"work"});
   const labels=["NO₆⁻(2)","VO₆⁻(2)","VO₆⁺(2)","VD₅,₅(2)"];
   panel(170,39,211,17,"2¹⁶ > 1147.5 · SMALL-CASE DETOUR",hot);
   for(let k=0;k<4;k++){const x=112+(k%2)*101,y=64+Math.floor(k/2)*34;panel(x,y,94,25,labels[k],u>.2+k*.13?green:blue);if(u>.2+k*.13)text("✓",x+39,y-6,11,green,900);}
   payoff("ASYMPTOTICS OUT · FINITE-FIELD CHECKS IN");break;
 }
 case 18: { // nested QED
   for(const [k,name] of ["DBW","Sofia","Peter","Honza"].entries())person(name,[26,78,263,314][k],{scale:.57,pose:done?"cheer":"read"});
   ctx.fillStyle="#f9edce";ctx.fillRect(112,40,117,76);ctx.strokeStyle="#8b9db0";ctx.strokeRect(120,47,101,60);
   ctx.strokeRect(133,57,74,34);text("inner proof",170,66,9,ink,800);
   if(u>.25)text("☺",197,83,16+2*Math.sin(t*8),ink,850);if(done)text("□",211,99,15,ink,850);
   text("proofdepth = "+(done?1:2),170,106,8,ink,800);
   payoff("☺ → □ · Q.E.D. WITH EMOTIONAL RANGE");break;
 }
 case 19: { // UPS cameo
   person("Honza",286,{pose:"read"});person("Jumbík",lerp(110,214),{ups:true,pose:"lecture"});
   panel(82,45,107,19,"DEADLINE PANIC",purple);const x=lerp(65,225);spark(x,76,purple);
   mug(lerp(128,232),83);if(done){circle(225,76,14,"#97e7c455");panel(169,44,105,18,"UPS 100%",green);}
   payoff("… · PERIMETER STABILISED ✓");break;
 }
 case 20: { // two Prague neighbourhoods
   person("Sofia",170,{walk:2,happy:true,pose:"read"});
   for(let k=0;k<2;k++){const x=k?277:63,dx=k?1:-1;person(k?"Karlín":"Malá Strana",x,{pose:"push",scale:.67});line(x-14*dx,96,170+dx*30,97,gold,3);panel(x,47,112,23,k?"ALGEBRA · GROUPS":"KTIML · GRAPHS",blue);}
   paper(170,lerp(87,64),"EPPA III",52,47,-.06);if(done)spark(170,51,green);
   payoff("SOFIA PROVES THE THEOREM · BOTH SIDES WIN");break;
 }
 default: throw new RangeError("Unknown director's cut scene "+i);
 }
}

// Parody titles from the supplied schlafli.tex bibliography, not actual papers.
// All author actions below are fictional, playful illustrations of wordplay.
function drawBibliographyScene(ctx,world,{line,poly,circle,text,actor,paper,graph,graphTemplate},i,u,gold,green,blue){
 const floor=130,f=smooth(u/.82),done=u>.72,red="#f5a18b",purple="#d6b1ee",ink="#29354b";
 const person=(name,x,o={})=>actor(name,x,floor,{scale:.74,pose:done?"cheer":"work",happy:true,...o});
 const box=(x,y,w,h,label,col=blue,fill="#304860")=>{ctx.fillStyle=fill;ctx.fillRect(x-w/2,y-h/2,w,h);ctx.strokeStyle="#889db2";ctx.strokeRect(x-w/2,y-h/2,w,h);text(label,x,y,Math.min(10,w*1.45/Math.max(1,label.length)),col,750);};
 const key=(x,y,c=gold)=>{ctx.strokeStyle=c;ctx.lineWidth=2;ctx.beginPath();ctx.arc(x,y,4,0,Math.PI*2);ctx.stroke();line(x+4,y,x+15,y,c,2);line(x+11,y,x+11,y+4,c,2);line(x+15,y,x+15,y+4,c,2);};
 const arrow=(x,y,X,Y,c=gold)=>{line(x,y,X,Y,c,1.3);const a=Math.atan2(Y-y,X-x);poly([[X,Y],[X-5*Math.cos(a-.55),Y-5*Math.sin(a-.55)],[X-5*Math.cos(a+.55),Y-5*Math.sin(a+.55)]],c);};
 const stamp=s=>{if(done){ctx.fillStyle="#192d40";ctx.fillRect(82,118,176,14);text(s,170,125,8.3,green,850);}};
 switch(i){
 case 0:{
   person("A. Aranda",36+52*f,{walk:done?0:2,pose:done?"cheer":"think"});
   const p=[[120,55],[175,43],[229,55],[140,89],[200,89],[253,94]];
   for(let a=0;a<p.length;a++)for(let b=a+1;b<p.length;b++)line(...p[a],...p[b],(a+b)%2?red:blue,.8);
   for(const [k,q] of p.entries())circle(...q,3.5,k%2?red:blue);
   for(let k=0;k<Math.floor(f*8);k++)key(113+(k%4)*39,95+Math.floor(k/4)*14,k===6?green:gold);
   paper(298,80,"RAMSEY",41,46);stamp("EVERY COPY CONTAINS KEYS");break;
 }
 case 1:{
   person("A. Bartoš",50+52*f,{walk:done?0:2});person("Border control",285,{pose:"lecture"});
   box(211,48,97,20,"POLISH SPACE");box(211,82,44,49,"PASSPORT",gold,"#713747");
   text("d complete?",211,111,10,gold,800);
   if(done){box(154,62,68,24,"SEPARABLE ✓",green);box(154,90,68,23,"COMPLETE ✓",green);}
   stamp("ADMITTED TO THE TOPOLOGY");break;
 }
 case 2:{
   person("J. Fink",45,{pose:done?"think":"work"});
   const p=[[155,51],[124,105],[186,105]];for(let k=0;k<3;k++)line(...p[k],...p[(k+1)%3],blue,2);
   for(let k=0;k<3;k++)circle(...p[k],9,k===0?red:k===1?blue:done?red:gold);
   for(let k=0;k<3;k++){box(268,53+25*k,43,18,k===2&&u>.3?"DRY!":["RED","BLUE","GOLD"][k],k===0?red:k===1?blue:gold);}
   if(done){line(...p[0],...p[2],red,3);text("×",175,79,16,gold,850);}
   stamp("K₃ APPEALS THE DECISION");break;
 }
 case 3:{
   person("P. Cameron",57,{pose:done?"lecture":"sleep"});
   ctx.fillStyle="#546985";ctx.fillRect(15,111,83,8);
   for(let k=0;k<3;k++)circle(92+k*12,87-k*12,3+k,"#8298b2");
   graph("Schläfli",209,77,46,blue,f*.38);text("27 vertices",209,35,10,gold,800);
   if(done)box(269,114,118,18,"16 opinions each",green);
   break;
 }
 case 4:{
   person("W. Kubiś",42);
   for(let k=0;k<Math.floor(2+f*8);k++){const x=104+(k%4)*56,y=46+Math.floor(k/4)*25;circle(x,y,3.5,blue);if(k%4)arrow(x-48,y,x-5,y,green);if(k>=4)arrow(x,y-19,x,y-5,purple);}
   if(u>.35)arrow(111,58,158,79,red);if(done){arrow(122,42,132,58,red);box(292,49,60,20,"WHY?",gold);}
   stamp("THE ARROWS NOW HAVE ARROWS");break;
 }
 case 5:{
   person("A. Pultr",42,{pose:done?"think":"lecture"});
   const labels=["object + operation","underlying set","just a label","…"];
   for(let k=0;k<4;k++){const x=107+63*k,active=f*4>=k;box(x,64,59,41,active?labels[k]:"?",active?green:blue);if(k)arrow(x-35,87,x-9,87);}
   if(done)text("☕ ?",286,105,18,gold,850);
   stamp("FORGOT THE COFFEE, TOO");break;
 }
 case 6:{
   person("F. Ihringer",39+26*f);
   poly([[91,88],[259,88],[288,116],[74,116]],"#caa36e");
   for(let k=0;k<5;k++){const a=-Math.PI+k*Math.PI/4,X=177+65*Math.cos(a),Y=90+36*Math.sin(a),n=Math.floor(f*6);if(k<n){line(177,90,X,Y,blue,2);circle(X,Y,4,gold);circle((177+X)/2,(90+Y)/2,3,gold);}}
   circle(177,90,4,red);if(done){poly([[249,106],[258,78],[267,106]],"#e6c38a");text("GQ",258,72,10,gold,800);}
   stamp("SANDCASTLE: NON-COLLINEAR");break;
 }
 case 7:{
   person("Mariaclara",43,{pose:done?"cheer":"lecture"});
   ctx.fillStyle="#c0d5e4";ctx.beginPath();ctx.ellipse(172,90,78,27,0,0,Math.PI*2);ctx.fill();
   for(let k=0;k<Math.floor(4+f*20);k++){let x=109+(k%8)*17,y=73+Math.floor(k/8)*13;circle(x,y,7,"#e9c08c");line(x-4,y-2,x+4,y-2,"#b18b69",1.4);}
   text("N ∈ *N",172,42,13,gold,850);if(done)box(282,76,73,24,"st(plate) = ∅",green);
   stamp("A HYPERFINITE APPETITE");break;
 }
 case 8:{
   person("M. Konečný",37,{pose:"lecture"});
   const rabbit=(x,y,m)=>{const p=[[x,y-18],[x-10,y-40],[x+10,y-40],[x-12,y+2],[x+12,y+2],[x+23,y-4]];for(const [a,b] of [[0,1],[0,2],[0,3],[0,4],[3,4],[4,5]])line(...p[a],...p[b],blue,1.7);for(const q of p)circle(...q,4,m);};
   rabbit(131,99,green);rabbit(252,99,gold);arrow(166,80,218,80);
   if(done){poly([[267,109],[283,100],[276,119]],"#ff9454");text("≅",192,52,19,gold,800);}
   stamp("CARROT NOT IN THE SIGNATURE");break;
 }
 case 9:{
   person("P. Valtr",49);person("Students",294,{pose:"cheer"});
   const n=8-Math.floor(f*8);for(let k=0;k<n;k++){const a=k*Math.PI/4,b=a+Math.PI/4;poly([[171,78],[171+36*Math.cos(a+.04),78+36*Math.sin(a+.04)],[171+36*Math.cos((a+b)/2),78+36*Math.sin((a+b)/2)],[171+36*Math.cos(b-.04),78+36*Math.sin(b-.04)]],"#eab777","#a77c4b");circle(171+24*Math.cos((a+b)/2),78+24*Math.sin((a+b)/2),3.2,red);}
   if(done)text("0 slices left",171,78,12,gold,850);else text(n+" slices",171,38,10,gold,800);
   stamp("PROOF BY EXHAUSTION");break;
 }
 case 10:{
   person("L. Schläfli",40,{pose:"lecture"});person("Řehořek",300,{pose:done?"think":"work"});
   graph("Schläfli",156,77,47,gold,-.11*f);line(63,93,93,64,"#e8ddc1",3);box(258,66,56,29,done?"1858!":"RUNNING…",green);
   stamp("QUILL 1 · COMPUTER 0");break;
 }
 case 11:{
   person("Řehoř",52,{pose:"think"});person("Sofia",290,{pose:done?"lecture":"read"});
   graph("Schläfli",169,77,42,blue,.03*f);for(let k=0;k<6;k++)line(73,88-k*2,129,62+k*6,purple,.9);
   if(done){paper(243,85,"CERT?",37,43);text("?",169,77,24,gold,850);}
   stamp("PLEASE PROVIDE A CERTIFICATE");break;
 }
 case 12:{
   person("D. E. Taylor",36,{pose:"lecture"});
   const p=[[108,52],[161,43],[205,70],[146,92]];
   for(let k=0;k<p.length;k++){const [x,y]=p[k],d=8+15*f;circle(x-d,y,4,blue);circle(x+d,y,4,green);line(x-d,y,x+d,y,"#7b93a9",.8);text(String(k+1),x,y-11,8,gold,750);}
   circle(273,71,22,"#a0d1e444");circle(311,71,22,"#a0d1e444");line(290,71,294,71,gold,3);
   stamp("ONE PAIR PER VERTEX");break;
 }
 case 13:{
   person("A. Clebsch",33,{pose:"lecture"});person("L. Schläfli",300,{pose:"push"});
   for(let k=0;k<16;k++)circle(93+(k%4)*13,50+Math.floor(k/4)*15,4,green);
   for(let k=0;k<Math.floor(11*f);k++)circle(258-(k%4)*15-55*f,56+Math.floor(k/4)*17,4,gold);
   text("16",113,115,11,green,800);text("+11",221,115,11,gold,800);
   stamp("27 WON'T FIT IN THE GARAGE");break;
 }
 case 14:{
   person("P. Juhász",46,{pose:"work"});box(170,76,87,56,"COMPUTING",green);
   ctx.fillStyle="#101b2d";ctx.fillRect(132,93,76,8);ctx.fillStyle=green;ctx.fillRect(132,93,38+3*f,8);text("50%",170,97,7,gold,750);
   for(let k=0;k<7;k++){const x=128+k*14;line(x,48-Math.sin(world.t*4+k)*3,x+3,35-7*f,red,2);}
   circle(265,68,22,"#2e435a");for(let k=0;k<3;k++){const a=world.t*8+k*2*Math.PI/3;line(265,68,265+17*Math.cos(a),68+17*Math.sin(a),blue,6);}
   if(done)paper(276,111,"FAN et al.",45,27);stamp("FAN DESERVES CO-AUTHORSHIP");break;
 }
 case 15:{
   person("Sofia",39,{pose:"lecture"});
   box(125,55,112,18,"N(v): 16",green);box(261,55,127,18,"outside: 10",blue);
   for(let k=0;k<16;k++)circle(88+(k%4)*24,73+Math.floor(k/4)*12,3.1,green);
   for(let k=0;k<5;k++){const x=218+21*k;line(x,76,x,109,red,1.2);circle(x,76,3.1,blue);circle(x,109,3.1,blue);if(done)text("×",x,92,9,red,850);}
   circle(183,67,5,gold);text("v",183,67,7,ink,850);
   stamp("FIVE MISSING ROOMMATE EDGES");break;
 }
 case 16:{
   person("Peter",36,{pose:"lecture"});
   const p=Array.from({length:5},(_,k)=>[125+24*Math.cos(k*2*Math.PI/5),79+24*Math.sin(k*2*Math.PI/5)]);
   const q=p.map(([x,y])=>[x+130,y]);
   for(const points of [p,q]){for(let a=0;a<5;a++)for(let b=a+1;b<5;b++)line(...points[a],...points[b],blue,.8);for(const z of points)circle(...z,3.3,blue);}
   text("K₅",125,79,10,gold,850);text("K₅",255,79,10,gold,850);
   if(u>.36){for(const z of p)line(125,40,...z,green,.8);circle(125,40,4,green);text("✓",155,44,15,green,850);}
   if(done)text("×",255,41,19,red,850);
   stamp("THE SIXTH VERTEX IS THE CLUE");break;
 }
 default:throw new RangeError("Unknown bibliography scene "+i);
 }
}

// Guests are deterministic per mission. This is presentation-only state:
// no influence on discoveries, proof decks, simulation or catalogue data.
export function campusGuests(world){
 const {W,ground,age,ignition,researchStart,assemblyStart,volume,rocket}=world;
 const choice=(world.snow||penguinSceneAt(world.research,age)||evaSceneAt(world.research,age,W)||pinskerOperaAt(world.research,age))?5:world.research.preview?world.research.preview==="maria-ride"?0:world.research.preview==="maria-stars"?2:5:(world.research.guestSeed??(volume*2654435761>>>0))%6;
 const size=Math.max(.73,Math.min(1.03,W/600));
 let maria=null,max=null;
 // Two in six missions: enter from the edge under the stars, spot the
 // rocket, dash and jump aboard. After boarding, exactly follow rocket.y.
 if(choice<2){
   const begin=world.rolloutEnd+.25,stop=W*.5+Math.min(94,W*.27),edge=W+45;
   const run=ignition-3.25,jump=ignition-1.45,board=ignition-.45;
   if(age>=begin&&age<board){
     const arrive=smooth((age-begin)/2.4);
     if(age<run)maria={x:edge+(stop-edge)*arrive,y:ground-8,pose:arrive<.999?"stand":"stars",walk:arrive<.999?1.7:0,facing:arrive<.999?-1:1};
     else if(age<jump){const f=smooth((age-run)/(jump-run));maria={x:stop+(rocket.x+45*size-stop)*f,y:ground-8,pose:"run",walk:2.5,facing:-1};}
     else{const f=smooth((age-jump)/(board-jump));maria={x:rocket.x+(45-24*f)*size,y:(ground-8)+(rocket.y+25-(ground-8))*f-14*Math.sin(Math.PI*f),pose:"cheer",walk:0,facing:1};}
   }else if(age>=board&&rocket.y>-90&&age<researchStart)maria={x:rocket.x+21*size,y:rocket.y+25,pose:"cheer",walk:0,facing:1,riding:true};
 }else if(choice<5){
   // Other appearances are quiet strolls; she stops to stargaze, then
   // walks away. These visits do not manufacture an extra launch.
   const side=(world.research.guestSeed>>>10)&1?1:-1;
   const begin=(world.research.banana?world.research.banana.end+1:researchStart+3)+(world.research.guestSeed>>>16)%8,
     end=begin+9+(world.research.guestSeed>>>24)%4,edge=side===1?W+40:-40,stop=W*(side===1?.94:.06);
   if(age>=begin&&age<end){const f=(age-begin)/(end-begin),a=smooth(f/.3),d=smooth((f-.68)/.32);
     maria={x:edge+(stop-edge)*a*(1-d),y:ground-8,pose:f<.3||f>.68?"stand":"stars",walk:f<.3||f>.68?1.7:0,facing:f>.68?side:-side};}
 }
 const b=world.board;
 if(b?.event?.author==="Max"){
   const f=b.f,target=W*.18+Math.min(114,W*.23)*.55;
   max={x:-45+(target+45)*b.travel,y:ground-8,
     pose:f<.25?"run":f<.46?"lecture":f<.81?"work":f<.88?"cheer":"run",walk:f<.25||f>.88?2:0,facing:f>.88?-1:1,
     erase:b.erase,write:b.write,triumph:f>=.81&&f<.88};
 }
 const adam=world.phase==="research"?adamSceneAt(world.research,age,W):null;
 if(adam?.kind==="party"){
   const m=adam.max;max={...m,y:ground-8,walk:m.walking?2:0,
     erase:b?.erase??0,write:b?.write??0,triumph:false,danceBeat:adam.beat};
 }
 return {maria,max,adam,boardErase:b?.erase??0,boardWrite:b?.write??0};
}

export function openingCrewAt(world,i){
 const {W,age,workshopX,rocket,volume,rolloutStart,phase}=world;
 const size=Math.max(.73,Math.min(1.03,W/600)),offset=[-49,-26,29,53,77][i]*size;
 const target=Math.max(18,Math.min(W-20,(phase==="night"||phase==="gather"?workshopX:rocket.x)+offset));
 const first=volume===3&&(world.version??1)===1;
 const rank=world.research?.entranceOrder?.indexOf(i)??i;
 const enter=(world.gatherStart??rolloutStart)-2.6+rank*.20,join=rolloutStart-1.65+(rank*.13);
 const f=first?smooth((age-enter)/(join-enter)):1;
 return {x:W+55+i*23+(target-(W+55+i*23))*f,running:f<.999,progress:f};
}

// Pushout square: maps from A agree in P = B ⨿_A C.
function drawPushoutSquare(ctx,{line,circle,text,poly},cx,cy,w,h,progress=1,fire=false,hue="#d9f3da"){
 const p=[[cx-w/2,cy-h/2],[cx+w/2,cy-h/2],[cx-w/2,cy+h/2],[cx+w/2,cy+h/2]];
 const labels=["A","B","C","P"],edges=[[0,1],[0,2],[1,3],[2,3]];
 const radius=fire?9:4,fs=fire?10:6;
 for(let i=0;i<edges.length;i++){
   const k=clamp(progress*5-i),[a,b]=edges[i],A=p[a],B=p[b],dx=B[0]-A[0],dy=B[1]-A[1],L=Math.hypot(dx,dy),ux=dx/L,uy=dy/L;
   if(k<=0)continue;
   const ex=A[0]+ux*(radius+(L-2*radius)*k),ey=A[1]+uy*(radius+(L-2*radius)*k);
   const sx=A[0]+ux*radius,sy=A[1]+uy*radius,tip=fire?5:3;
   line(sx,sy,ex,ey,hue,fire?2:1);
   if(k>.25)poly([[ex,ey],[ex-tip*ux-tip*.56*uy,ey-tip*uy+tip*.56*ux],[ex-tip*ux+tip*.56*uy,ey-tip*uy-tip*.56*ux]],hue);
 }
 for(let i=0;i<4;i++){const [x,y]=p[i];if(fire)circle(x,y,radius,hue);text(labels[i],x,y,fs,fire?"#142540":hue,850);}
 if(progress>.87){
   // Draw the amalgamated coproduct symbol instead of relying on a rare font glyph.
   const dy=cy+h/2+(fire?19:9),k=fire?1:.53;
   text("P = B",cx-16*k,dy,12*k,hue,800);
   line(cx+2*k,dy-5*k,cx+2*k,dy+4*k,hue,k);line(cx+2*k,dy+4*k,cx+10*k,dy+4*k,hue,k);line(cx+10*k,dy+4*k,cx+10*k,dy-5*k,hue,k);
   text("A",cx+13*k,dy+5*k,7*k,hue,750);text("C",cx+23*k,dy,12*k,hue,800);
 }
}
function drawAdamShow(ctx,world,{line,poly,circle,text},a){
 const W=340,H=178,z=Math.min(1.42,(world.W-16)/W);
 ctx.save();ctx.translate(world.W*.5-W*z/2,Math.max(135,Math.min(world.H*.30,world.ground-H*z-148)));ctx.scale(z,z);
 ctx.fillStyle="#11223bef";ctx.fillRect(0,0,W,H);ctx.strokeStyle="#c3a368";ctx.lineWidth=1.5;ctx.strokeRect(0,0,W,H);
 const gold="#ffe39c",green="#a2e9cf";
 if(a.excel){
   text("Adam's great Excel sheet",170,16,14,gold,850);
   ctx.fillStyle="#123b2b";ctx.fillRect(33,31,274,105);
   ctx.fillStyle="#26734b";ctx.fillRect(33,31,274,19);
   text("A",81,40,9,"#fff",800);text("B",170,40,9,"#fff",800);text("C",259,40,9,"#fff",800);
   // Playful fictional cells; never imply that these are Adam's real data.
   const rows=[["Graph","Witness","Status"],["C5","Checked","OK"],["Petersen","Checked","OK"],["New ideas","Many","!"]];
   for(let j=0;j<rows.length;j++)for(let k=0;k<3;k++){
     const x=38+k*89,y=50+j*20;
     ctx.fillStyle=j===0?"#c3e6cb":(j+k)%2?"#f3faef":"#e6f3e7";ctx.fillRect(x,y,88,19);
     text(rows[j][k],x+44,y+10,9,k===2&&j>0?"#12783a":"#253e32",800);
   }
   const col=Math.floor((a.f-.28)*14)%3,row=Math.floor((a.f-.28)*17)%4;
   ctx.strokeStyle="#159c4b";ctx.lineWidth=2;ctx.strokeRect(38+col*89,50+row*20,88,19);
   if(a.rejoice){for(let j=0;j<16;j++){const v=a.f*12+j*.67;circle(170+145*Math.sin(v),140+12*Math.cos(v*1.4+j),1.6,j%2?gold:green);}text("HONZA + SOFIA: EXCEL-LENT!",170,155,12,gold,850);}
   else text("Behold the spreadsheet!",170,155,11,green,800);
 }else{
   text("CATEGORICAL KAZACHOK",170,15,14,gold,850);
   const time=(a.f-.39)*(a.end-a.begin),cycle=2.65,k=Math.floor(Math.max(0,time)/cycle),u=(Math.max(0,time)%cycle)/cycle;
   const color=["#ffd761","#9eebd9","#e1aaff","#ff9f93"][k%4],cx=170+(k%2?22:-22),cy=73;
   if(u<.23){
     const q=smooth(u/.23),x=cx+(k%2?-1:1)*45*(1-q),y=144-71*q;
     for(let j=0;j<8;j++){const f=j/8;circle(x+(k%2?-1:1)*18*f,y+31*f,Math.max(.7,3-f*2),color);}
   }else{
     const v=clamp((u-.23)/.77),expand=smooth(v/.23),r=24+65*expand;
     ctx.save();ctx.beginPath();ctx.rect(2,27,W-4,115);ctx.clip();
     for(let j=0;j<32;j++){
       const angle=j*2*Math.PI/32+k*.83,rr=r*(.70+.29*Math.sin(j*12.98))+(v*15);
       ctx.globalAlpha=Math.max(0,1-v)*.85;
       line(cx+rr*.74*Math.cos(angle),cy+rr*.50*Math.sin(angle),cx+rr*Math.cos(angle),cy+rr*.68*Math.sin(angle),color,1.3);
       circle(cx+rr*Math.cos(angle),cy+rr*.68*Math.sin(angle),1.8,color);
     }
     ctx.globalAlpha=Math.min(1,expand*2,(1-v)*5);
     drawPushoutSquare(ctx,{line,poly,circle,text},cx,cy,30+84*expand,15+42*expand,smooth(v/.28),true,color);
     ctx.globalAlpha=1;ctx.restore();
   }
   text("The square commutes. The feet don't.",170,155,11,gold,850);
 }
 ctx.restore();
}
function drawCategoryBoard(ctx,{line,circle,text,poly},x,y,w,h,progress){
 const chalk="#d9f3da",violet="#d9b8ee";
 const P=[[.10,.25],[.38,.25],[.67,.25],[.90,.25],[.10,.70],[.38,.70],[.67,.70],[.90,.70]];
 const pos=P.map(([a,b])=>[x-w/2+a*w,y+b*h]);
 const arr=(a,b,c=chalk)=>{const [X,Y]=pos[a],[U,V]=pos[b],dx=U-X,dy=V-Y,L=Math.hypot(dx,dy),ex=U-5*dx/L,ey=V-5*dy/L,sx=X+5*dx/L,sy=Y+5*dy/L,theta=Math.atan2(dy,dx);line(sx,sy,ex,ey,c,.7);poly([[ex,ey],[ex-3*Math.cos(theta-.6),ey-3*Math.sin(theta-.6)],[ex-3*Math.cos(theta+.6),ey-3*Math.sin(theta+.6)]],c);};
 const edges=[[0,1],[1,2],[2,3],[4,5],[5,6],[6,7],[0,4],[1,5],[2,6],[3,7],[0,5],[1,6],[1,4],[2,7]];
 for(let k=0;k<Math.ceil(progress*edges.length);k++)arr(...edges[k],k>=10?violet:chalk);
 for(let k=0;k<Math.ceil(progress*8);k++)text(["A","B","C","D","FA","FB","FC","FD"][k],...pos[k],Math.min(6,w*.07),chalk,750);
 if(progress>.55)text("η : F ⇒ G",x,y+h*.48,Math.min(6.5,w*.075),violet,750);
 if(progress>.87)text("Gf ∘ ηₐ = ηᵦ ∘ Ff",x,y+h*.91,Math.min(6,w*.065),chalk,750);
}

// Cartoon fruit: curved flesh and a small dark stem, not an emoji whose
// appearance would depend on the platform's installed font.
function drawBananaFruit(ctx,x,y,z=1){
 ctx.save();ctx.translate(x,y);ctx.scale(z,z);
 ctx.beginPath();ctx.moveTo(-8,-3);ctx.quadraticCurveTo(-3,6,9,-4);
 ctx.quadraticCurveTo(6,10,-4,9);ctx.quadraticCurveTo(-12,6,-11,-1);ctx.closePath();
 ctx.fillStyle="#f8d258";ctx.fill();ctx.strokeStyle="#b18c38";ctx.lineWidth=.9;ctx.stroke();
 ctx.fillStyle="#746143";ctx.fillRect(-10,-5,3,3);ctx.restore();
}
function drawPeel(ctx,line,x,y,z,angle=0){
 ctx.save();ctx.translate(x,y);ctx.rotate(angle);ctx.scale(z,z);
 for(const d of [-1,1]){
   ctx.beginPath();ctx.moveTo(0,-6);ctx.quadraticCurveTo(d*3,2,d*12,1);
   ctx.quadraticCurveTo(d*5,9,0,2);ctx.closePath();ctx.fillStyle="#f9d65e";ctx.fill();
   ctx.strokeStyle="#a98229";ctx.lineWidth=.8;ctx.stroke();
 }
 line(0,-7,0,1,"#eab742",3);line(0,-8,0,-6,"#72573e",2);
 ctx.restore();
}
function bananaBubble(ctx,{poly,text},world,x,y,message,anchorY){
 const fs=Math.max(9,Math.min(13,world.W*.030));
 ctx.font="750 "+fs+"px system-ui";
 const max=Math.min(world.W-14,280),words=message.split(" "),rows=[];
 let row="";
 for(const word of words){
   const next=row?row+" "+word:word;
   if(row&&ctx.measureText(next).width>max-14){rows.push(row);row=word;}else row=next;
 }
 rows.push(row);
 const w=Math.min(max,Math.max(...rows.map(s=>ctx.measureText(s).width))+16),h=rows.length*(fs+3)+8;
 const cx=Math.max(w/2+5,Math.min(world.W-w/2-5,x)),cy=Math.max(112,y);
 ctx.fillStyle="#142740f5";ctx.fillRect(cx-w/2,cy-h/2,w,h);ctx.strokeStyle="#ab9868";ctx.strokeRect(cx-w/2,cy-h/2,w,h);
 if(anchorY!=null)poly([[cx-5,cy+h/2],[cx+5,cy+h/2],[Math.max(5,Math.min(world.W-5,x)),anchorY]],"#142740f5");
 rows.forEach((s,i)=>text(s,cx,cy-h/2+5+fs/2+i*(fs+3),fs,"#ffe7ac",750));
}
function drawBananaCampus(ctx,world,deps,b,cast,size){
 const {line,poly,circle,text}=deps,{W,ground,t}=world,s=b.s;
 const host=b.host;
 ctx.save();
 if(b.kind==="bananas"){
   if(s<16){
     drawCharacter(ctx,world,deps,"Colin",host.x,ground+3,{scale:size,walk:host.walking?.7:0,pose:"stand",facing:-1,happy:true,nameOffsetX:12*size,nameOffsetY:8*size});
     const bx=host.x-16*size,by=ground-27*size;
     ctx.fillStyle="#a17c50";ctx.fillRect(bx-10*size,by,20*size,10*size);
     for(let i=0;i<3;i++)drawBananaFruit(ctx,bx+(-5+i*5)*size,by-4*size,.65*size);
     if(s>3.5&&s<6)bananaBubble(ctx,deps,world,host.x,ground-116,"Bananas for the theorem team!",ground-81);
   }
   for(const meal of b.meals){
     const a=cast[meal.person];
     if(s>=meal.give&&s<meal.give+.38){
       const f=clamp((s-meal.give)/.38);
       drawBananaFruit(ctx,host.x-16*size+(a.x+17*size-(host.x-16*size))*f,ground-27*size+(a.y-41*size-(ground-27*size))*f,.85*size);
     }
     if(meal.throwing){
       const f=clamp((s-meal.throwAt)/.75);
       drawPeel(ctx,line,a.x+(meal.peelX-a.x)*f,a.y-40*size+(ground-(a.y-40*size))*f-18*Math.sin(Math.PI*f),size,Math.PI*f*3);
     }else if(meal.landed&&!(meal.person===b.source&&s>=16.2)){
       // After impact, the offending peel skids aside rather than vanishing.
       drawPeel(ctx,line,meal.peelX,ground-7,size);
     }
     if(meal.person===b.source&&s>=16.2&&s<31)drawPeel(ctx,line,meal.peelX+Math.min(16,W*.04)*smooth((s-16.2)/.6),ground-7,size,.3);
   }
   if(s>=16&&s<17.15){
     const a=cast[b.victim];text("WHOOPS!",a.x,ground-93,Math.min(16,W*.04),"#f9d65e",900);
     for(let i=0;i<3;i++)line(a.x-26-i*5,ground-35-i*6,a.x-8-i*5,ground-32-i*6,"#f7e1a1",1.3);
   }
   if(cast[b.victim].impact){
     const a=cast[b.victim],x=a.x+b.actors[b.victim].facing*-43*size;
     for(let i=0;i<6;i++){const ang=i*Math.PI/3+t*2;line(x+Math.cos(ang)*5,ground-12+Math.sin(ang)*5,x+Math.cos(ang)*18,ground-12+Math.sin(ang)*18,"#ffe39c",2);}
     text("BONK!",x,ground-29,14,"#ffdd8a",900);
   }
   if(s>=18.3&&s<20.3)bananaBubble(ctx,deps,world,cast[b.victim].x,ground-121,"Wait! I have a theorem!",ground-81);
   if(s>=25.5&&s<32){
     const witnesses=[0,1,2,3,4].filter(i=>i!==b.victim),k=Math.min(2,Math.floor((s-25.5)/2.2));
     const who=witnesses[(b.reaction+k)%witnesses.length];
     const msg=BANANA_REACTIONS[(b.reaction+k*5)%BANANA_REACTIONS.length];
     bananaBubble(ctx,deps,world,cast[who].x,ground-132,msg,cast[who].y-64*size);
   }
 }else{
   if(s<19){
     drawCharacter(ctx,world,deps,"Manuel Bodirsky",host.x,ground-8,{scale:size,walk:host.walking?1:0,pose:host.pose,facing:host.facing,happy:true});
     if(s<8){const x=host.x-16*size,y=ground-40*size;ctx.strokeStyle="#d8c49b";ctx.strokeRect(x-9,y-9,18,17);line(x-9,y-9,x+9,y-9,"#d8c49b",2);drawBananaFruit(ctx,x,y,.75*size);}
     if(s>=4.8&&s<8)bananaBubble(ctx,deps,world,host.x,ground-118,"Fly, my little relational structures!",ground-81);
   }
   const pos=new Map(b.butterflies.map(p=>[p.i,{...p,y:p.height*(ground-15)}]));
   for(const r of b.pairs){
     const a=pos.get(r.a),c=pos.get(r.b);if(!a||!c)continue;
     const dx=c.x-a.x,dy=c.y-a.y,len=Math.hypot(dx,dy);if(len<14)continue;
     const nx=dx/len,ny=dy/len,shift=r.relation==="S"?5:0,x=a.x+8*nx-ny*shift,y=a.y+8*ny+nx*shift;
     const ex=c.x-8*nx-ny*shift,ey=c.y-8*ny+nx*shift;
     const col=r.relation==="R"?"#87dfc6":"#edabdf";
     line(x,y,ex,ey,col,1.3);
     if(r.relation==="S")poly([[ex,ey],[ex-nx*7-ny*3,ey-ny*7+nx*3],[ex-nx*7+ny*3,ey-ny*7-nx*3]],col);
     text(r.relation,(x+ex)/2,(y+ey)/2-5,9,col,800);
   }
   for(const p of pos.values()){
     const z=Math.max(.65,Math.min(1.05,W/650)),flap=.40+.60*Math.abs(p.flap);
     ctx.save();ctx.translate(p.x,p.y);ctx.scale(z,z);
     for(const d of [-1,1]){
       ctx.save();ctx.scale(d*flap,1);ctx.rotate(-.50);drawBananaFruit(ctx,8,-2,1.05);ctx.restore();
     }
     line(0,-7,0,7,"#68513b",2.5);
     line(0,-7,-4,-12,"#e9d8a3",1);line(0,-7,4,-12,"#e9d8a3",1);
     circle(0,-7,2,"#f9e3a8");ctx.restore();
     text(String.fromCharCode(97+p.i),p.x,p.y+15*z,10,"#fff2cb",800);
   }
   if(s>=9&&s<30){
     const msg=s<14?"R(x,y): friends; symmetric":s<23?"S(x,y): follows; not necessarily symmetric":"Induced substructures take flight!";
     bananaBubble(ctx,deps,world,W*.5,Math.max(135,ground*.18),msg);
   }
 }
 ctx.restore();
}

// Eva's design leaves the original rocket bay and launch path intact.
// Masonry, arch, roof and mathematical ornament are progressively assembled.
function drawMathPalace(ctx,{line,poly,circle,text},x,ground,shopW,shopY,doorLeft,doorW,doorTop,p){
 if(p<=0)return;
 const q=shopW/146,L=x-shopW/2-5,R=x+shopW/2+5,roof=shopY-66*q;
 const cream="#e8dcc3",light="#fff0d4",stone="#c3ad89",gold="#ceaa64",teal="#286e79",dark="#1d455c";
 const pillar=(cx,w,top,bottom)=>{
   ctx.fillStyle=stone;ctx.fillRect(cx-w/2,top,w,bottom-top);
   ctx.fillStyle=light;ctx.fillRect(cx-w/2+1.5,top,Math.max(1,w*.26),bottom-top);
   ctx.fillStyle=cream;ctx.fillRect(cx-w*.64,top-3,w*1.28,5);
   ctx.fillRect(cx-w*.64,bottom-5,w*1.28,5);
   line(cx+w*.30,top+5,cx+w*.30,bottom-5,"#a18c72",.9);
 };
 ctx.save();
 // Vertical reveal: lower stonework is placed first, then the upper storey,
 // the roof, domes, and finally the tiny golden finials.
 const top=ground-(ground-(roof-39*q))*p;
 ctx.beginPath();ctx.rect(L-7,top,R-L+14,ground-top+1);ctx.clip();
 ctx.fillStyle=cream;ctx.fillRect(L,shopY-17*q,R-L,ground-shopY+17*q);
 for(let yy=shopY-9*q;yy<ground;yy+=14*q)line(L+2,yy,R-2,yy,"#d4c2a2",.7);
 // Main central pediment and two slender matching observatory towers.
 ctx.fillStyle=cream;ctx.fillRect(L+5,roof+16*q,R-L-10,shopY-roof-8*q);
 poly([[L-4,roof+22*q],[x,roof-7*q],[R+4,roof+22*q]],stone,"#957f67");
 poly([[L+5,roof+20*q],[x,roof-2*q],[R-5,roof+20*q]],teal,"#d0b680");
 poly([[x-32*q,roof+20*q],[x,roof-2*q],[x+32*q,roof+20*q]],"#398694");
 for(const d of [-1,1]){
   const cx=x+d*(shopW*.43),tw=17*q,topY=roof+5*q;
   ctx.fillStyle=cream;ctx.fillRect(cx-tw/2,topY,tw,ground-topY);
   ctx.fillStyle=stone;ctx.fillRect(cx-tw*.62,topY,tw*1.24,5*q);
   ctx.fillStyle=dark;ctx.fillRect(cx-tw*.22,topY+11*q,tw*.44,22*q);
   ctx.fillStyle="#f2d28a";ctx.fillRect(cx-tw*.15,topY+12*q,tw*.30,20*q);
   line(cx,topY+11*q,cx,topY+33*q,teal,1);
   ctx.beginPath();ctx.moveTo(cx-tw*.65,topY);ctx.quadraticCurveTo(cx-tw*.68,topY-18*q,cx,topY-24*q);ctx.quadraticCurveTo(cx+tw*.68,topY-18*q,cx+tw*.65,topY);ctx.closePath();ctx.fillStyle=teal;ctx.fill();ctx.strokeStyle=gold;ctx.lineWidth=1;ctx.stroke();
   line(cx,topY-24*q,cx,topY-32*q,gold,1.3);circle(cx,topY-33*q,2*q,"#ffe5a0");
   pillar(cx,tw*.48,shopY+20,ground-4);
 }
 // Rose window: a genuine pentagon/star graph rendered in coloured glass.
 const cy=shopY-16*q,r=17*q;
 circle(x,cy,r+4*q,stone);circle(x,cy,r+2*q,gold);circle(x,cy,r,dark);
 const pts=Array.from({length:5},(_,i)=>[x+r*.78*Math.cos(i*2*Math.PI/5-Math.PI/2),cy+r*.78*Math.sin(i*2*Math.PI/5-Math.PI/2)]);
 for(let i=0;i<5;i++){
   poly([[x,cy],pts[i],pts[(i+1)%5]],["#83c6c2","#e9ab72","#92afdf","#d594a6","#b7cf9c"][i],gold);
   line(...pts[i],...pts[(i+2)%5],light,1.05);
 }
 for(const v of pts)circle(...v,1.6*q,gold);
 circle(x,cy,2.4*q,light);
 // Triangular mosaic and architrave; blank stone at the actual garage door.
 ctx.fillStyle=stone;ctx.fillRect(L,shopY+2,R-L,20);
 for(let k=0;k<8;k++){
   const a=L+3+k*(R-L-6)/8,b=L+3+(k+1)*(R-L-6)/8;
   poly([[a,shopY+3],[b,shopY+3],[(a+b)/2,shopY+8]],k%2?teal:gold);
 }
 ctx.fillStyle=dark;ctx.fillRect(doorLeft-3,doorTop-4,doorW+6,ground-doorTop+1);
 // The original shutter and rocket interior will be drawn on top.
 const colW=Math.max(5,Math.min(11*q,(shopW-doorW)/4));
 pillar(doorLeft-colW/2-5,colW,doorTop+4,ground-2);
 pillar(doorLeft+doorW+colW/2+5,colW,doorTop+4,ground-2);
 ctx.fillStyle=gold;ctx.fillRect(L-2,ground-4,R-L+4,4);
 ctx.restore();
}
// A contemporary alternative: folded roof plates, a transparent atrium,
// exposed triangulated steel and a low, warm timber-lined research wing.
function drawModernRocketHall(ctx,{line,poly,circle,text},x,ground,w,y,doorLeft,doorW,doorTop,p){
 if(p<=0)return;
 const q=w/146,L=x-w/2-5,R=x+w/2+5,roof=y-57*q;
 const edge="#d5e6e5",frame="#72949f",glass="#20495a";
 ctx.save();
 const top=ground-(ground-roof+30*q)*p;
 ctx.beginPath();ctx.rect(L-7,top,R-L+14,ground-top+1);ctx.clip();
 // Oversailing roof profile and structural frame; the high end is the
 // rocket bay. Angles are echoed in the glazed truss below.
 poly([[L,roof+22*q],[x+w*.15,roof-23*q],[R,roof+1*q],[R,ground],[L,ground]],glass,"#8cb8c0");
 const z=roof+24*q,base=y-5;
 // Multi-panel glass clerestory with contrasting reflections and diagonal
 // triangular steel bracing (real triangles, no decorative random strokes).
 const n=6;
 for(let i=0;i<n;i++){
   const a=L+4+(R-L-8)*i/n,b=L+4+(R-L-8)*(i+1)/n;
   const h=u=>u<=x+w*.15?roof+22*q+(roof-23*q-(roof+22*q))*(u-L)/(x+w*.15-L):roof-23*q+24*q*(u-x-w*.15)/(R-x-w*.15);
   const ha=h(a)+5*q,hb=h(b)+5*q;
   poly([[a,ha],[b,hb],[b,base],[a,base]],["#3b7585","#2b5c70","#438594","#376a7d","#286176","#4c8792"][i],frame);
   poly([[a+2,ha+5],[b-2,hb+5],[a+2,base-6]],"#86b6bd35");
   line(a,ha,b,base,"#c0d8d6",1.3);
   line(a,base,b,hb,"#8aadb5",.8);
   line(a,ha,a,base,edge,1);
 }
 for(let i=0;i<4;i++){const yy=y+36+i*25;line(L+3,yy,R-3,yy,frame,1.1);}
 // Continuous glazing to either side of the rocket door; warm occupied
 // bays and vertical timber sun-shades behind the exposed metal frame.
 for(const d of [-1,1]){
    const a=d<0?L+4:doorLeft+doorW+5,b=d<0?doorLeft-5:R-4;
    ctx.fillStyle="#315b66";ctx.fillRect(a,y+27,Math.max(1,b-a),ground-y-31);
    const ww=b-a;
    if(ww>7){
      ctx.fillStyle="#e1ae70";ctx.fillRect(a+2,y+50,ww-4,38);
      for(let f=1;f<4;f++)line(a+ww*f/4,y+29,a+ww*f/4,ground-5,"#a4c5c6",1);
      line(a,y+88,b,y+88,"#b2d0c8",1.3);
    }
 }
 // The asymmetrical folded white roof, darker underside and an illuminated
 // edge create an unmistakably contemporary silhouette.
 poly([[L-6,roof+21*q],[x+w*.15,roof-30*q],[R+6,roof-4*q],[R+6,roof+3*q],[x+w*.15,roof-21*q],[L-6,roof+30*q]],"#dce5e4","#adc4c5");
 poly([[x+w*.15,roof-30*q],[R+6,roof-4*q],[R+6,roof+3*q],[x+w*.15,roof-21*q]],"#aabcc0");
 line(L-5,roof+29*q,x+w*.15,roof-21*q,"#92eee2",1.6);line(x+w*.15,roof-21*q,R+5,roof+3*q,"#92eee2",1.6);
 // Clean white portal and cantilevered canopy, outside the rocket opening.
 ctx.fillStyle="#d8e2de";ctx.fillRect(L,y-2,R-L,28);
 ctx.fillRect(doorLeft-8,doorTop-4,5,ground-doorTop+3);
 ctx.fillRect(doorLeft+doorW+3,doorTop-4,5,ground-doorTop+3);
 poly([[L-5,y+23],[R+5,y+23],[R+2,y+28],[L-2,y+28]],"#90ccc5",edge);
 ctx.fillStyle="#c6d5d4";ctx.fillRect(L-2,ground-3,R-L+4,3);
 ctx.restore();
}
function drawModernResearchWing(ctx,{line,poly,text},L,R,y,ground,p){
 const w=R-L,cx=(L+R)/2,roof=y+4;
 ctx.save();const top=ground-(ground-roof+16)*p;ctx.beginPath();ctx.rect(L-5,top,w+10,ground-top+1);ctx.clip();
 ctx.fillStyle="#294a58";ctx.fillRect(L,roof,w,ground-roof);
 // Horizontal ribbon of glazing and a sheltered communal terrace.
 ctx.fillStyle="#d3ddda";ctx.fillRect(L-4,roof-5,w+8,7);
 line(L-4,roof+2,R+4,roof+2,"#a2e8d9",1.4);
 ctx.fillStyle="#88aeb4";ctx.fillRect(L+3,roof+9,w-6,20);
 for(let i=1;i<5;i++)line(L+w*i/5,roof+9,L+w*i/5,roof+29,"#284f64",1);
 ctx.fillStyle="#b7c8c8";ctx.fillRect(L,roof+30,w,6);
 ctx.fillStyle="#edd4a1";ctx.fillRect(L+5,roof+40,w-10,46);
 for(let i=0;i<5;i++){
   const a=L+5+(w-10)*i/5,b=L+5+(w-10)*(i+1)/5;
   line(a,roof+40,a,roof+86,"#385864",1.5);
   poly([[a+2,roof+42],[b-1,roof+42],[a+2,roof+69]],"#eaf4e05e");
 }
 line(L+5,roof+68,R-5,roof+68,"#385864",1.4);
 // Timber panels and two planted beds integrated into the base.
 ctx.fillStyle="#b18b5f";ctx.fillRect(L+3,roof+92,w-6,ground-roof-94);
 for(let i=0;i<9;i++)line(L+3+(w-6)*i/9,roof+92,L+3+(w-6)*i/9,ground-2,"#8e755f",.7);
 ctx.fillStyle="#d5e4de";ctx.fillRect(L+4,roof+96,w-8,15);
 text("RESEARCH",cx,roof+103,Math.min(9,w*.13),"#254657",800);
 for(const d of [-1,1]){
   const px=cx+d*w*.32;
   ctx.fillStyle="#657a73";ctx.fillRect(px-6,ground-9,12,8);
   for(let j=0;j<3;j++){
     const a=px+(j-1)*3;
     poly([[px,ground-9],[a-3,ground-21-j%2*4],[a+3,ground-19]],["#78b49b","#a9c5a5","#508a77"][j]);
   }
 }
 ctx.restore();
}
// Eva's independent playground extension, with an S-curve shared by
// the structure and every rider. Construct supports first, then the chute.
function drawMathToboggan(ctx,world,{line,poly,circle,text},p){
 if(p<=0)return;
 const {W,ground}=world,l=evaSlideLayout(W,ground),z=Math.max(.65,Math.min(1,W/650));
 const frame=smooth(p/.42),track=smooth((p-.30)/.59),base=ground-10;
 const steel="#88b9c3",shadow="#35566d",rail="#fff4cc",chute="#ecab65";
 ctx.save();ctx.globalAlpha=frame;
 for(const u of [0,.23,.49,.73]){
   const a=l.point(u),top=base+(a.y-base)*frame;
   line(a.x,base,a.x,top,shadow,5*z);
   line(a.x,base,a.x,top,steel,2.6*z);
   if(u<.7){const b=l.point(Math.min(1,u+.25));line(a.x,top+7*z,b.x,base,steel,1.8*z);}
 }
 const lt=base+(l.top+3-base)*frame,lad=l.ladder;
 line(lad-7*z,base,lad-7*z,lt,shadow,4*z);line(lad+7*z,base,lad+7*z,lt,shadow,4*z);
 line(lad-7*z,base,lad-7*z,lt,steel,2*z);line(lad+7*z,base,lad+7*z,lt,steel,2*z);
 for(let y=base-8*z;y>=lt;y-=10*z)line(lad-7*z,y,lad+7*z,y,rail,1.8*z);
 if(p>.42){
   ctx.fillStyle="#315b6c";ctx.fillRect(l.x-9*z,l.top-2*z,lad-l.x+19*z,5*z);
   for(const x of [l.x-9*z,lad+10*z])line(x,l.top-2*z,x,l.top-19*z,steel,2.4*z);
   line(l.x-9*z,l.top-19*z,lad+10*z,l.top-19*z,steel,2.4*z);
 }
 ctx.restore();
 if(track>0){
   const points=Array.from({length:Math.max(2,Math.ceil(track*54))},(_,i)=>l.point(track*i/Math.max(1,Math.ceil(track*54)-1)));
   const stroke=(color,width,offset=0)=>{
     ctx.beginPath();ctx.moveTo(points[0].x,points[0].y+offset);for(const q of points.slice(1))ctx.lineTo(q.x,q.y+offset);
     ctx.lineCap="round";ctx.lineJoin="round";ctx.strokeStyle=color;ctx.lineWidth=width;ctx.stroke();
   };
   ctx.save();stroke(shadow,15*z,3*z);stroke(chute,12*z);stroke("#ffe8ab",6*z);stroke(rail,1.7*z,-5*z);ctx.restore();
 }
 if(p>.99){
   ctx.fillStyle="#284958";ctx.fillRect(l.x-36*z,l.top-36*z,72*z,13*z);
   ctx.strokeStyle=steel;ctx.strokeRect(l.x-36*z,l.top-36*z,72*z,13*z);
   text("TOBOGGAN",l.x,l.top-29.5*z,9*z,"#fce5b5",850);
 }
}
function drawTobogganRider(ctx,world,deps,name,actor,size){
 const {line,poly,circle,text}=deps,{x,y,u}=actor,z=size*.90;
 const l=evaSlideLayout(world.W,world.ground),a=l.point(Math.max(0,u-.012)),b=l.point(Math.min(1,u+.012));
 const angle=Math.atan2(b.y-a.y,a.x-b.x);
 ctx.save();ctx.translate(x,y-4*z);ctx.rotate(-angle);
 // A small red sled with a curled nose and visible runners.
 poly([[-17*z,-7*z],[16*z,-7*z],[22*z,-12*z],[21*z,-3*z],[16*z,1*z],[-16*z,1*z]],"#d76b61","#794b51");
 line(-20*z,3*z,18*z,3*z,"#dbe9e9",2*z);line(18*z,3*z,23*z,-3*z,"#dbe9e9",2*z);
 ctx.restore();
 // Color-coded speed dashes follow behind the sled, not in front of it.
 if(u>.08&&u<.95){for(let j=0;j<3;j++){const v=l.point(Math.max(0,u-.04-j*.025));line(v.x+8*z,v.y-7*z-j*3*z,v.x+16*z,v.y-9*z-j*3*z,"#b5e6db",1.3*z);}}
 drawCharacter(ctx,world,deps,name,x,y+12*z,{scale:z,pose:"toboggan",facing:-1,happy:true,nameOffsetY:-5});
}
function drawEvaTobogganScene(ctx,world,deps,e,size,shopY){
 const {line,poly,circle,text}=deps,{ground,W,t}=world,l=evaSlideLayout(W,ground);
 drawCharacter(ctx,world,deps,"Eva",e.x,ground-7,{scale:size,pose:e.pose,walk:e.walking?1.5:0,facing:e.facing,happy:e.stage==="rides",speaking:e.stage==="design",nameOffsetY:-9});
 if(e.stage==="design"){
   const w=Math.min(W-24,230),h=72,cx=W*.47,top=shopY-108;
   ctx.fillStyle="#102d47f5";ctx.fillRect(cx-w/2,top,w,h);ctx.strokeStyle="#95e1df";ctx.strokeRect(cx-w/2,top,w,h);
   text("EVA'S TOBOGGAN PLAN",cx,top+10,Math.min(10,w*.05),"#ffe6ad",850);
   for(let j=0;j<24;j++){
     const x=u=>cx+w*(.36-.72*u),y=u=>top+24+32*(.5-.5*Math.cos(Math.PI*u));
     line(x(j/24),y(j/24),x((j+1)/24),y((j+1)/24),"#95e1df",1.5);
   }
   for(const u of [0,.27,.54,.81]){const x=cx+w*(.36-.72*u),y=top+24+32*(.5-.5*Math.cos(Math.PI*u));line(x,y,x,top+62,"#779fb6",1);}
 }else if(e.stage==="construction"){
   const f=(t*2)%1,p=l.point(Math.min(.97,e.progress));
   for(let i=0;i<5;i++){const a=i*1.25+t;circle(p.x+Math.cos(a)*(4+17*f),p.y+Math.sin(a)*(4+17*f),1.5*(1-f),"#ffda8c");}
 }else if(e.stage==="rides"){
   const lines=e.s>=32?["Everyone had a turn!","Mathematics is fun!"]:["Whee!  Eva’s mathematical toboggan"];
   const w=Math.min(W-16,245),cx=W*.47,cy=shopY-100,fs=Math.min(11,w*.048),h=16+lines.length*14;
   ctx.fillStyle="#142740f5";ctx.fillRect(cx-w/2,cy-h/2,w,h);ctx.strokeStyle="#c5a872";ctx.strokeRect(cx-w/2,cy-h/2,w,h);
   lines.forEach((s,i)=>text(s,cx,cy+(i-(lines.length-1)/2)*14,fs,"#ffe7ac",750));
 }
}
function drawEvaScene(ctx,world,deps,e,size,shopW,shopY){
 const {line,poly,circle,text}=deps,{ground,W,t,workshopX}=world;
 const y=ground-7,gold="#f5d89d",ink="#95e1df",blue="#16354d",q=shopW/146,modern=e.style==="modern";
 if(e.stage==="design"){
   // Architectural elevation held on a illuminated drawing board, distinct
   // from the existing mathematicians' blackboard.
   const bw=Math.min(208,W*.52),bh=92,cx=Math.max(bw/2+5,Math.min(W-bw/2-5,workshopX-12)),top=shopY-151;
   ctx.fillStyle="#102d47f5";ctx.fillRect(cx-bw/2,top,bw,bh);ctx.strokeStyle=ink;ctx.strokeRect(cx-bw/2,top,bw,bh);
   for(let j=1;j<12;j++)line(cx-bw/2+j*bw/12,top+15,cx-bw/2+j*bw/12,top+bh-4,"#28516a",.55);
   for(let j=1;j<6;j++)line(cx-bw/2+3,top+15+j*11,cx+bw/2-3,top+15+j*11,"#28516a",.55);
   text(modern?"EVA'S MODERN DESIGN":"EVA'S PALACE PLAN",cx,top+8,Math.min(10,bw*.063),gold,800);
   const p=smooth((e.s-10)/3.2),z=Math.min(1,bw/160),base=top+86,sx=cx;
   ctx.save();ctx.globalAlpha=p;
   if(modern){
     const L=sx-58*z,R=sx+40*z,T=base-60*z,mid=sx+13*z;
     line(L,T+25*z,mid,T-6*z,ink,1.4);line(mid,T-6*z,R,T+8*z,ink,1.4);
     line(L,T+25*z,L,base,ink,1.2);line(R,T+8*z,R,base,ink,1.2);line(L,base,R,base,ink,1.2);
     line(L,T+36*z,R,T+36*z,ink,.9);
     for(let i=0;i<4;i++){
       const a=L+(R-L)*i/4,b=L+(R-L)*(i+1)/4;
       const h=u=>u<mid?T+25*z-31*z*(u-L)/(mid-L):T-6*z+14*z*(u-mid)/(R-mid);
       line(a,h(a),b,T+36*z,ink,1);line(a,T+36*z,b,h(b),ink,.65);
     }
     ctx.strokeStyle=ink;ctx.strokeRect(sx-6*z,base-29*z,33*z,29*z);ctx.strokeRect(L+4*z,base-29*z,38*z,26*z);
   }else{
   ctx.strokeStyle=ink;ctx.strokeRect(sx-44*z,base-39,88*z,39);
   line(sx-49*z,base-39,sx,base-65,ink,1.3);line(sx,base-65,sx+49*z,base-39,ink,1.3);
   ctx.strokeRect(sx-18*z,base-31,36*z,31);
   for(const d of [-1,1]){
      const xx=sx+d*37*z;ctx.strokeRect(xx-6*z,base-58,12*z,58);
      line(xx-7*z,base-58,xx,base-71,ink,1);line(xx,base-71,xx+7*z,base-58,ink,1);
   }
   const rr=7*z,pts=Array.from({length:5},(_,i)=>[sx+rr*Math.cos(i*Math.PI*2/5-Math.PI/2),base-45+rr*Math.sin(i*Math.PI*2/5-Math.PI/2)]);
   for(let i=0;i<5;i++)line(...pts[i],...pts[(i+2)%5],ink,.85);
   }
   ctx.restore();
 }
 if(e.stage==="inspection"){
   ctx.save();ctx.strokeStyle=gold;ctx.setLineDash([4,3]);ctx.strokeRect(workshopX-shopW/2-4,shopY-14,shopW+8,151+14);ctx.restore();
   const xx=workshopX-shopW/2-12;
   line(xx,shopY-14,xx,ground,gold,1);line(xx-4,shopY-14,xx+4,shopY-14,gold,1);line(xx-4,ground,xx+4,ground,gold,1);
 }
 if(e.stage==="construction"){
   // A scaffold moves with the growing façade, disappearing before the reveal.
   const alpha=smooth((e.s-15)/1)*smooth((27-e.s)/1.2),l=workshopX-shopW/2-8,r=workshopX+shopW/2+8;
   const top=ground-(151+(modern?87:75)*q)*Math.max(.24,e.progress);
   ctx.save();ctx.globalAlpha=.83*alpha;
   for(const xx of [l,r])line(xx,top,xx,ground,"#bc9463",2.4);
   for(let yy=ground-22;yy>=top;yy-=28){
      line(l,yy,r,yy,"#c6a575",2.5);
      line(l,yy,r,Math.min(ground,yy+28),"#a78d72",.85);
   }
   const yy=top-8,x=workshopX+Math.sin(t*2)*shopW*.30;
   line(x,yy-20,x,yy,"#b8c5c6",1);
   ctx.fillStyle=modern?"#8bc2cd":"#dcc6a0";ctx.fillRect(x-9,yy,18,8);ctx.strokeStyle=modern?"#c5dfdf":"#b59b73";ctx.strokeRect(x-9,yy,18,8);
   for(let k=0;k<6;k++){let f=(t*1.8+k/6)%1;ctx.globalAlpha=alpha*(1-f)*.5;circle(workshopX+Math.sin(k*2+t)*shopW*.46,top+f*35,1.5+f*2,"#f9d59a");}
   ctx.restore();
 }
 drawCharacter(ctx,world,{line,circle,text},"Eva",e.x,y,{scale:size,pose:e.pose,walk:e.walking?1.5:0,facing:e.facing,happy:e.stage==="reveal"||e.stage==="departure",speaking:e.stage==="inspection"||e.stage==="design"||e.stage==="reveal",nameOffsetY:-9});
 if(e.stage==="reveal"){
   const fade=smooth((e.s-27)/.5)*smooth((32-e.s)/.5);
   ctx.save();ctx.globalAlpha=fade;
   for(let k=0;k<8;k++){
      const a=k*Math.PI/4+t*.12,xx=workshopX+Math.cos(a)*(shopW*.55+8),yy=shopY-42*q+Math.sin(a)*31*q;
      const r=2+2*Math.abs(Math.sin(t*3+k));line(xx-r,yy,xx+r,yy,gold,1.2);line(xx,yy-r,xx,yy+r,gold,1.2);
   }
   ctx.restore();
 }
 if(e.stage!=="arrival"&&e.stage!=="departure"&&e.stage!=="design"){
   const lines=e.stage==="inspection"?["Excellent mathematics!","But this workshop needs","architectural improvement."]:e.stage==="construction"?(modern?["Glass, steel and geometry!","Let there be light."]:["A little geometry…","and a lot of architecture!"]):(modern?["Modern architecture.","Open mathematics."] : ["Now THAT is a","mathematical rocket palace!"]);
   const w=Math.min(W-16,235),cy=shopY-145*q-35,cx=Math.min(W-w/2-5,Math.max(w/2+5,W*.52)),fs=Math.min(12,w*.056),h=lines.length*(fs+5)+14;
   ctx.fillStyle="#142740f5";ctx.fillRect(cx-w/2,cy-h/2,w,h);ctx.strokeStyle="#c5a872";ctx.strokeRect(cx-w/2,cy-h/2,w,h);
   lines.forEach((s,i)=>text(s,cx,cy+(i-(lines.length-1)/2)*(fs+5),fs,"#ffe7ac",750));
 }
}

// Real ground scene, not a second overlay. No asset downloads or video.
export function drawResearchCampus(ctx,world,{line,poly,circle,text,roman,graphTemplate,drawRocket,sceneryOnly=false,captureCrew=null}){
 const {W,H,ground,workshopX,pad,phase,age,t}=world;
 const size=Math.max(.73,Math.min(1.03,W/600)),y=ground-12,boardX=W*.18,deskX=W*.39;
 const bw=Math.min(114,W*.23),bh=54,by=ground-112;
 const gold="#f4d99b",blue="#b5cee9",green="#9fe5c5",next=world.nextLabel??"EPPA "+roman(world.volume+1);
 const building=["assembly","ready","revision"].includes(phase);
 const progress=building?clamp((age-world.assemblyStart)/(world.readyAt-world.assemblyStart)):0;
 const offsets=[-49,-26,29,53,77].map(x=>x*size);
 const bound=x=>Math.max(18,Math.min(W-20,x));
 const crewAt=(x,i)=>bound(x+offsets[i]);
 const board=world.board??{design:"C₅",newDesign:"C₅",erase:0,write:1,event:null};
 const guests=campusGuests(world);
 const banana=phase==="research"?bananaStage(world.research,age,W):null;
 const pirate=phase==="research"?pirateSceneAt(world.research,age,W):null;
 const eva=phase==="research"?evaSceneAt(world.research,age,W):null;
 const opera=phase==="research"?pinskerOperaAt(world.research,age):null;
 const penguins=phase==="research"?penguinSceneAt(world.research,age):null;
 const palace=world.palaceProgress??0,modern=world.palaceStyle==="modern",snow=world.snow;
 // A little blackboard, a writing desk and the permanent rocket workshop.
 ctx.save();
 {
   ctx.fillStyle="#202d42";ctx.fillRect(boardX-bw/2-3,by-3,bw+6,bh+6);
   ctx.strokeStyle="#8d785c";ctx.strokeRect(boardX-bw/2-3,by-3,bw+6,bh+6);
   ctx.fillStyle="#244742";ctx.fillRect(boardX-bw/2,by,bw,bh);
   line(boardX-bw*.37,by+bh+3,boardX-bw*.43,ground-5,"#8b775d",3);
   line(boardX+bw*.37,by+bh+3,boardX+bw*.43,ground-5,"#8b775d",3);
   function chalkDesign(design,f=1){
     if(f<=0)return;
     const theorem=[...BANANA_THEOREMS,STEINER_CHALK].find(t=>t.id===design);
     if(theorem){
       const rows=[theorem.title,...theorem.lines];
       for(let j=0;j<rows.length;j++){
         const shown=clamp(f*rows.length-j),msg=rows[j];
         if(shown<=0)continue;
         const fs=Math.min(j===0?8:7,bw/Math.max(1,msg.length)*1.58);
         text(msg.slice(0,Math.ceil(msg.length*shown)),boardX,by+9+j*12,fs,j===0?gold:"#d9f3da",750);
       }
       return;
     }
     if(design==="pushout"){drawPushoutSquare(ctx,{line,circle,text,poly},boardX,by+20,bw*.58,23,f);return;}
      if(design==="category"){drawCategoryBoard(ctx,{line,circle,text,poly},boardX,by,bw,bh,f);return;}
     text("EPPA institute",boardX,by+8,8,gold,750);
     const g=graphTemplate(design), max=Math.max(1,...g.points.map(p=>Math.hypot(...p))),r=Math.min(17,bw*.25);
     const pts=g.points.map(([x,y])=>[boardX+x*r/max,by+31+y*r/max]);
     for(const p of pts.slice(0,Math.ceil(f*pts.length)))circle(p[0],p[1],1.4,gold);
     const e=f<.35?0:Math.ceil((f-.35)/.65*g.edges.length);
     for(const [a,b] of g.edges.slice(0,e))line(...pts[a],...pts[b],green,.8);
   }
   chalkDesign(board.design);
   if(board.event&&board.erase>0){
     ctx.fillStyle="#244742";ctx.fillRect(boardX-bw/2,by,bw*board.erase,bh);
     if(board.erase>=1)chalkDesign(board.newDesign,board.write);
   }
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
 const open=phase==="night"?smooth((age-((world.gatherStart??world.rolloutStart)-2.6))/2.6)
    :["gather","rollout","recovery","revision"].includes(phase)?1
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
 if(palace>0&&modern)drawModernResearchWing(ctx,{line,poly,text},instituteL,instituteR,shopY,ground,palace);
 else if(palace>0){
   const ww=instituteR-instituteL,cx=(instituteR+instituteL)/2;
   ctx.save();const top=ground-(ground-shopY+16)*palace;
   ctx.beginPath();ctx.rect(instituteL-4,top,ww+8,ground-top+1);ctx.clip();
   ctx.fillStyle="#ded0b5";ctx.fillRect(instituteL,shopY+16,ww,ground-shopY-16);
   poly([[instituteL-4,shopY+16],[instituteL+10,shopY-6],[instituteR-10,shopY-6],[instituteR+4,shopY+16]],"#327783","#c6ab78");
   line(instituteL+10,shopY-6,instituteR-10,shopY-6,"#f0d7a1",1.3);
   for(const d of [-1,1]){
     const wx=cx+d*ww*.24,h=shopY+33,r=Math.max(4,ww*.17);
     ctx.fillStyle="#27546a";ctx.beginPath();ctx.arc(wx,h+r,r,Math.PI,0);ctx.lineTo(wx+r,h+45);ctx.lineTo(wx-r,h+45);ctx.closePath();ctx.fill();
     ctx.strokeStyle="#b09464";ctx.lineWidth=2;ctx.stroke();
     ctx.fillStyle="#efcb83";ctx.fillRect(wx-r+2,h+r,Math.max(1,2*r-4),Math.max(1,43-r));
     line(wx,h+2,wx,h+45,"#547d86",1.3);line(wx-r,h+27,wx+r,h+27,"#547d86",1.3);
     line(wx,h+r,wx-r*.68,h+r*.28,"#94d4c9",1);line(wx,h+r,wx+r*.68,h+r*.28,"#94d4c9",1);
   }
   for(const xx of [instituteL+3,instituteR-3]){ctx.fillStyle="#ad9877";ctx.fillRect(xx-2,shopY+19,4,ground-shopY-20);}
   ctx.fillStyle="#27546a";ctx.fillRect(instituteL+5,shopY+82,ww-10,18);
   text("RESEARCH",cx,shopY+91,Math.min(9,ww*.13),"#ffe6ad",800);
   ctx.restore();
 }
 ctx.fillStyle="#374a60";ctx.fillRect(left,shopY,shopW,151);
 poly([[left-5,shopY],[left+9,shopY-14],[right-9,shopY-14],[right+5,shopY]],"#465b70","#8998a8");
 for(let y0=shopY+6;y0<ground;y0+=11)line(left+2,y0,right-2,y0,"#42556b",.7);
 (modern?drawModernRocketHall:drawMathPalace)(ctx,{line,poly,circle,text},workshopX,ground,shopW,shopY,doorLeft,doorW,doorTop,palace);
 ctx.fillStyle=palace>.7?(modern?"#c3d4d4":"#a58a61"):"#25334a";ctx.fillRect(doorLeft-4,doorTop-4,doorW+8,doorH+5);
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
   const revision=world.report?.outcome==="revise";
   const built=progress>=.999;
   text(built?"READY ✓":Math.round(progress*100)+(revision?"% revised":"% assembled"),workshopX,shopY+23,8.5,built?green:gold,750);
   if(progress>.22&&progress<.57){
     const z=smooth((progress-.25)/.28),tipY=pad-54-38*(1-z);
     line(workshopX,shopY+28,workshopX,tipY,"#b9c9dd",1.2);
   }
   if(progress>.47&&progress<.75){
     line(left+6,ground-24,workshopX-21,ground-24,"#b9c9dd",1.3);
     line(right-6,ground-24,workshopX+21,ground-24,"#b9c9dd",1.3);
   }
   if(progress>.01||revision){
     ctx.fillStyle="#65798c";ctx.fillRect(workshopX-26,ground-14,52,5);
     for(const dx of [-17,17]){circle(workshopX+dx,ground-6,5,"#16273c");circle(workshopX+dx,ground-6,1.7,"#bdcadc");}
     drawRocket(workshopX,pad,revision&&progress<.75?world.label:next,revision?1:progress,false);
     if(revision&&progress<.75){
       const f=Math.sin(Math.PI*clamp(progress/.75)),dx=18*f;
       ctx.fillStyle="#101b2d";ctx.fillRect(workshopX+13,pad+15,12,24);
       poly([[workshopX+13+dx,pad+16],[workshopX+24+dx,pad+37],[workshopX+13+dx,pad+32]],"#f2ae60","#8f4c49");
       line(workshopX+24+dx,pad+23,workshopX+32,pad+7,"#b9d2df",1.5);
       ctx.fillStyle="#fff0cc";ctx.fillRect(workshopX-33,pad-12,15,19);
       text("Δ",workshopX-25,pad-3,10,"#435675",800);
     }
   }
 }
 // Draw the sliding shutter over the interior, from top to bottom.
 const closedH=doorH*(1-open);
 if(closedH>0.01){
   ctx.fillStyle=palace>.7?(modern?"#315a6c":"#3a6571"):"#54667a";ctx.fillRect(doorLeft,doorTop,doorW,closedH);
   if(modern&&palace>.7){
     for(let k=1;k<5;k++)line(doorLeft+doorW*k/5,doorTop,doorLeft+doorW*k/5,doorTop+closedH,"#92b9c3",.9);
     for(let sy=doorTop+23;sy<doorTop+closedH;sy+=23)line(doorLeft+1,sy,doorLeft+doorW-1,sy,"#7499a8",.7);
   }else for(let sy=doorTop+5;sy<doorTop+closedH;sy+=7)line(doorLeft+1,sy,doorLeft+doorW-1,sy,"#7c8b9a",.8);
   line(doorLeft,doorTop+closedH,doorLeft+doorW,doorTop+closedH,"#c5aa75",2);
   if(closedH>28)text("EPPA",workshopX,doorTop+closedH*.60,Math.min(10,doorW*.23),blue,850);
 }
 ctx.fillStyle="#25364a";ctx.fillRect(left+3,shopY+4,shopW-6,15);
 if(palace<.88)text("ROCKET WORKSHOP",workshopX,shopY+11,Math.min(8.5,shopW*.10),blue,800);
 else {
   ctx.fillStyle=modern?"#dce7e4":"#204a5d";ctx.fillRect(left+3,shopY+4,shopW-6,19);
   ctx.strokeStyle=modern?"#9bbcbf":"#d6b879";ctx.strokeRect(left+3,shopY+4,shopW-6,19);
   text("MATHEMATICAL",workshopX,shopY+9,Math.min(9,shopW*.073),modern?"#244958":"#ffe6ad",850);
   text(modern?"ROCKET INSTITUTE":"ROCKET PALACE",workshopX,shopY+17,Math.min(9,shopW*.073),modern?"#244958":"#ffe6ad",850);
 }
 circle(left+8,doorTop-6,2.5,open>.95?"#9ae2ad":"#f2c277");
 drawMathToboggan(ctx,world,{line,poly,circle,text},world.slideProgress??0);
 if(["gather","rollout","recovery"].includes(phase)){
   const x=world.rocket.x;
   ctx.fillStyle="#65798c";ctx.fillRect(x-26,ground-14,52,5);
   for(const dx of [-17,17]){circle(x+dx,ground-6,5,"#16273c");circle(x+dx,ground-6,1.7,"#bdcadc");}
 }
 // Christmas uses the exact same campus geometry without duplicate researchers.
 if(sceneryOnly){ctx.restore();return;}
 // Each researcher takes a route between genuine stations, with smooth stops
 // for conversations. All paths end in the same workshop formation.
 const safe=world.research.safe;
 const plan=world.research;
 const castPositions=[];
 const sport=guests.adam?.kind==="sport"?guests.adam:null;
 let deferredSofia=null;
 if(sport){
   // A narrow oval on the foreground pavement, fading in and out.
   ctx.save();ctx.globalAlpha=.48*sport.blend;ctx.strokeStyle="#99d7db";ctx.lineWidth=1.3;
   ctx.setLineDash([6,8]);ctx.beginPath();ctx.ellipse(W*.5,ground-1,sport.rx+sport.gap*.5,12*size,0,0,2*Math.PI);ctx.stroke();ctx.restore();
 }
 const gag=phase==="research"?plan.anticAt(age):null;
 for(let i=0;i<NAMES.length;i++){
   const name=NAMES[i];let x,pose="stand",walk=0,facing=1;
   if(phase==="night"){
     x=crewAt(workshopX,i);pose="stand";facing=i<2?-1:1;
   }else if(phase==="gather"||phase==="rollout"){
     x=crewAt(world.rocket.x,i);pose="push";walk=phase==="rollout"?2:0;facing=i<2?-1:1;
   }else if(phase==="countdown"){
     const u=smooth((age-world.rolloutEnd)/Math.max(1,world.countdown-3));
     x=bound(crewAt(W*.5,i)+(safe[i]*W-crewAt(W*.5,i))*u);walk=u>.02&&u<.98?1.5:0;pose="stand";
   }else if(phase==="celebration"){
     x=bound(safe[i]*W);pose=age<world.ignition+10?"cheer":"stand";
   }else if(phase==="research"){
     const q=clamp((age-world.researchStart)/((world.reviewStart??world.assemblyStart)-world.researchStart));
     const p=plan.position(i,age);x=p.x;facing=p.facing;walk=p.walking?1.6:0;pose=p.walking?"read":plan.idle[i][Math.min(5,Math.floor(q*6))];
     const idea=age-plan.lastBreakthrough>=0&&age-plan.lastBreakthrough<2.2;
     if(idea&&i===plan.lastAuthor){
       pose="cheer";circle(x,y-83*size,7*size,"#ffe08c");
       line(x,y-92*size,x,y-96*size,gold,1.3);
       text("!",x,y-83*size,10,"#38415a",900);
     }
   }else if(["delivery","report","party","landing","recovery"].includes(phase)){
     const gathering=smooth((age-REVIEW_START)/5);
     const rowX=W*.5+(i-2)*Math.min(48,W*.115);
     x=bound(crewAt(workshopX,i)+(rowX-crewAt(workshopX,i))*gathering);
     if(phase==="report"){pose=i===world.report.reader?"read":"stand";facing=i<world.report.reader?1:-1;}
     else if(phase==="party"){const f=smooth((age-(PARTY_END-3))/3);x=bound(x+(crewAt(workshopX,i)-x)*f);pose=f<.01?"cheer":"stand";walk=f>0&&f<1?1.6:0;}
     else if(phase==="landing"){const safeX=bound((i<2?.10+i*.11:.73+(i-2)*.09)*W),f=smooth((age-READING_END)/2.5);x=bound(x+(safeX-x)*f);pose=f<1?"run":"stars";walk=f<1?2:0;}
     else if(phase==="recovery"){
       const f=smooth((age-LAND_END)/(TOW_START-LAND_END));
       const safeX=bound((i<2?.10+i*.11:.73+(i-2)*.09)*W);
       x=safeX+(crewAt(world.rocket.x,i)-safeX)*f;pose="push";walk=age<TOW_END?1.7:0;facing=i<2?-1:1;
     }else{pose="stand";walk=gathering<1?1.5:0;}
   }else{
     x=crewAt(workshopX,i);pose=phase==="ready"?"push":"work";facing=phase==="ready"?(i<2?-1:1):(i<2?1:-1);
   }
   let jump=0,happy=false;
   const event=phase==="research"&&!gag&&!eva&&!opera&&!penguins?plan.reactionAt(i,age):null;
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
   if(world.volume===3&&(world.version??1)===1&&["night","gather","rollout"].includes(phase)){
     const entrance=openingCrewAt(world,i);
     if(entrance.running){x=entrance.x;pose="run";walk=2.6;facing=-1;happy=true;jump=3*Math.abs(Math.sin(t*13+i));}
   }
   if(phase==="research"&&!board.event?.banana&&!board.event?.pirates&&board.event?.author===i){
     const target=boardX+bw*.55,f=board.f;
     x=bound(x+(target-x)*board.travel);walk=f<.25||f>.82?1.8:0;pose=f<.25||f>.82?"stand":f<.46?"lecture":"work";facing=-1;jump=0;
   }
   if(phase==="party"){happy=true;jump=Math.abs(Math.sin(t*5+i))*7;}
    if(guests.adam?.kind==="solo"&&i<2&&guests.adam.excel&&event?.reaction!=="refuse"){
      const a=guests.adam;pose=a.rejoice?"cheer":"think";happy=true;walk=0;
      if(a.rejoice)jump=9*Math.abs(Math.sin((age-a.begin)*7+i*1.6));
    }
   const runningSofia=sport&&i===0;
   if(runningSofia){
     pose=sport.sofia.pose;facing=sport.sofia.facing;
     walk=pose==="run"?2.4:0;happy=true;
     jump=sport.running?2.4*Math.abs(Math.sin(t*13+1.3)):pose==="cheer"?7*Math.abs(Math.sin(t*7)):0;
   }
   const act=banana?.kind==="bananas"?banana.actors[i]:null;
   if(act){pose=act.pose;walk=act.walking?1.5:0;facing=act.facing;jump=act.lift;happy=banana.s>18.3&&i===banana.victim;}
   if(pirate&&i<2&&pirate.blend>.1){
     if(pirate.refuse){pose="stand";walk=0;facing=i===0?-1:1;jump=0;happy=false;}
     else if(pirate.solve){
       if(pirate.cheer){pose="cheer";walk=0;happy=true;jump=10*Math.abs(Math.sin(t*7+i));}
       else if(pirate.proof||pirate.wait){pose=pirate.proof?"work":"think";walk=0;facing=i===0?1:-1;happy=false;jump=0;}
     }
   }
   if(penguins&&penguins.blend>.55){pose=penguins.stage==="proof"?"cheer":"stand";walk=0;facing=x<W/2?1:-1;happy=penguins.stage==="proof";jump=0;}
   if(opera&&opera.blend>.55){pose=opera.stage==="bows"?"cheer":"stand";walk=0;facing=1;happy=opera.stage==="bows";jump=0;}
   if(eva&&eva.blend>.55){pose=eva.stage==="reveal"?"cheer":"stand";walk=0;facing=1;happy=eva.stage==="reveal";jump=0;}
   const manual=world.manualRider,slideActor=manual?.person===i?manual:evaSlideActor(eva,i,W,ground);
   if(slideActor){
     const resume=manual?.person===i?0:smooth((eva.s-34)/4);
     x=slideActor.x+(x-slideActor.x)*resume;pose=resume>.4?"run":slideActor.pose;walk=resume>.4?1.6:slideActor.walk;facing=slideActor.facing;happy=true;jump=0;
   }
   let ay=slideActor?.y??(y-(i%2)*3-jump+(runningSofia?(sport.sofia.lane+4)*sport.blend:0));
   if(penguins){
     const z=Math.min(1.45,W/430),watchX=W*[.08,.22,.38,.77,.91][i];
     x=bound(x+(watchX-x)*penguins.blend);ay-=((i%2?39:28)*z)*penguins.blend;
     if(penguins.blend<.99){walk=1.5;pose="stand";}
   }
   if(snow){
     const actor=snow.actors[i];x=x+(actor.x-x)*snow.blend;ay=ay+(actor.y-ay)*snow.blend;
     pose=actor.pose;walk=actor.walk;facing=actor.facing;happy=actor.happy;
   }else if(world.applauding&&!slideActor&&phase==="research"&&!eva&&!opera&&!banana&&!pirate&&!penguins){pose="cheer";happy=true;}

   castPositions.push({x,y:ay,event,pose,impact:act?.impact});
   ctx.save();
   if(jump>1){ctx.globalAlpha=.30;circle(x,y+1,5+2*jump/18,"#172338");ctx.globalAlpha=1;}
   const options={scale:slideActor&&W<500?size*.83:size,walk,pose,facing,happy,headShake:!!(pirate?.refuse&&i<2),tilt:act?.tilt,nameOffsetX:act?.tilt?Math.sin(act.tilt)*45*size:0,nameOffsetY:slideActor&&W<500&&i%2?-8:act?.tilt?Math.abs(Math.sin(act.tilt))*34*size:0,speaking:phase==="report"&&i===world.report.reader,axe:gag?.kind==="proofreading"&&gag.chase&&gag.blend>.1&&i===0,athlete:!!runningSofia,stridePhase:t*13+1.3};
   if(captureCrew)captureCrew.push({name,x,y:ay,...options});
   if(slideActor?.riding)drawTobogganRider(ctx,world,{line,poly,circle,text},name,slideActor,size);
   else if(runningSofia&&sport.blend>.05)deferredSofia={name,x,ay,options};
   else drawCharacter(ctx,world,{line,circle,text},name,x,ay,options);
   ctx.restore();
   if(phase==="research"&&!board.event?.pirates&&board.event?.author===i&&(board.event.banana||board.f>=.25&&board.f<.81)){
     const erasing=board.event.banana?board.erase<1:board.f<.46;
     const ex=boardX-bw/2+bw*(erasing?board.erase:board.write);
     line(x-13*size,ay-40*size,ex,by+bh*.55,"#e5ecd7",1.6);
     ctx.fillStyle="#e0ccaa";ctx.fillRect(ex-3,by+bh*.55-2,6,4);
   }
 }
 if(deferredSofia){const d=deferredSofia;drawCharacter(ctx,world,{line,circle,text},d.name,d.x,d.ay,d.options);}
 if(snow){
   ctx.save();ctx.globalAlpha=snow.blend;
   for(const b of snow.balls){
     if(b.u<=1){circle(b.x,b.y,4.2*size,"#fcfdff");circle(b.x-2,b.y-1,1.4*size,"#d3e6f4");}
     else for(let j=0;j<8;j++){const a=j*Math.PI/4,d=(b.u-1)*65;circle(b.x+Math.cos(a)*d,b.y+Math.sin(a)*d,Math.max(.5,2.2*(1-(b.u-1)*3)),"#f4fbff");}
   }
   if(snow.officer){
     const o=snow.officer,z=size;drawCharacter(ctx,world,{line,circle,text},"Officer",o.x,o.y,{scale:z,shirt:"#294c75",pose:o.pose,walk:o.walk,facing:o.facing});
     // A recognisable peaked police cap and cartoon badge, no weapon.
     ctx.fillStyle="#213954";ctx.fillRect(o.x-10*z,o.y-54*z,20*z,6*z);
     ctx.fillRect(o.x-15*z,o.y-49*z,28*z,3*z);circle(o.x,o.y-51*z,2*z,"#e9c66d");
     circle(o.x+4*z,o.y-28*z,2.2*z,"#e9c66d");
   }
   if(snow.stage==="arrest"){
     const a=snow.actors[0],o=snow.officer;
     line(a.x+12*size,a.y-25*size,o.x-12*size,o.y-25*size,"#d2dee6",2.5);
     circle(a.x+12*size,a.y-25*size,3.2*size,"#becfdf");circle(o.x-12*size,o.y-25*size,3.2*size,"#becfdf");
   }
   const speaker=snow.officer&&snow.stage!=="escort"?snow.officer:snow.actors[0];
   bananaBubble(ctx,{poly,text},world,speaker.x,ground-183,snow.message,Math.max(120,speaker.y-65*size));
   text("FICTIONAL WINTER COMEDY",W/2,ground-226,Math.min(10,W*.026),"#dbe9f5",750);
   ctx.restore();
 }
 if(guests.max){
   const m=guests.max;
   drawCharacter(ctx,world,{line,circle,text},"Max",m.x,m.y,{scale:size,pose:m.pose,walk:m.walk,facing:m.facing,happy:true,danceBeat:m.danceBeat});
   if(m.erase>0&&m.erase<1){
     const ex=boardX-bw/2+bw*m.erase;line(m.x-12*size,m.y-43*size,ex,by+bh*.55,"#d3d8d7",1.6);
     ctx.fillStyle="#d7ba8b";ctx.fillRect(ex-5,by+bh*.55-3,10,6);
   }
   if(m.write>0&&m.write<1)line(m.x-13*size,m.y-42*size,boardX+bw*.40,by+bh*.55,"#e8f0d5",1.2);
   if(m.triumph)text("Q.E.D.!",m.x,Math.max(by-15,m.y-78*size),10,gold,850);
 }
 if(guests.adam){
    const a=guests.adam,m=a.adam,sporting=a.kind==="sport",ay=ground-8+(sporting?m.lane+5*a.blend-(a.running?2.4*Math.abs(Math.sin(t*13)):0):0);
    if(sporting&&m.walking){
      // Breezy motion streaks, not extra characters or props.
      ctx.save();ctx.globalAlpha=.55*a.blend;
      for(let j=0;j<3;j++){const xx=m.x-m.facing*(16+j*5)*size,yy=ay-(9+7*j)*size;line(xx,yy,xx-m.facing*(9+j*2)*size,yy,"#a4e1e2",1.2);}
      ctx.restore();
    }
    drawCharacter(ctx,world,{line,circle,text},"Adam",m.x,ay,{scale:size,pose:m.pose??(a.excel?"lecture":"stand"),walk:m.walking?2:0,facing:m.facing,happy:true,danceBeat:a.beat,sport:sporting,athlete:sporting,stridePhase:t*13});
    if(a.excel){
      const x=m.x,y=ay-34*size,sw=24*size,sh=17*size;
      ctx.fillStyle="#e5f4e3";ctx.fillRect(x-sw/2,y-sh/2,sw,sh);
      ctx.strokeStyle="#3b9866";ctx.strokeRect(x-sw/2,y-sh/2,sw,sh);
      for(let j=1;j<3;j++){line(x-sw/2+j*sw/3,y-sh/2,x-sw/2+j*sw/3,y+sh/2,"#5ba37d",.6);line(x-sw/2,y-sh/2+j*sh/3,x+sw/2,y-sh/2+j*sh/3,"#5ba37d",.6);}
    }
  }
  if(guests.maria&&!guests.maria.riding){
   const m=guests.maria;
   drawCharacter(ctx,world,{line,circle,text},"Mariaclara",m.x,m.y,{scale:size,pose:m.pose,walk:m.walk,facing:m.facing,happy:true});
   if(m.pose==="stars"){
     const x=m.x+m.facing*24*size,y=m.y-73*size;
     for(let k=0;k<3;k++){const xx=x+k*m.facing*8,yy=y-k*8;line(xx-3,yy,xx+3,yy,gold,1);line(xx,yy-3,xx,yy+3,gold,1);}
     text("★",x+m.facing*25,y-25,12,gold,850);
   }
 }
 if(phase==="research"&&!snow){
   if(pirate?.proof){
     const x=(castPositions[0].x+castPositions[1].x)/2,yy=ground-43;
     ctx.fillStyle="#b79b72";ctx.fillRect(x-18*size,yy,36*size,4*size);
     line(x-13*size,yy+4,x-15*size,ground-6,"#826c52",2.4);
     line(x+13*size,yy+4,x+15*size,ground-6,"#826c52",2.4);
     poly([[x-12*size,yy],[x-8*size,yy-9*size],[x+12*size,yy-9*size],[x+15*size,yy]],"#f9e6bd");
     text("X ∪ Y",x+1,yy-5*size,6.5*size,"#45536a",800);
   }
   if(eva?.kind==="slide")drawEvaTobogganScene(ctx,world,{line,poly,circle,text},eva,size,shopY);
   else if(eva)drawEvaScene(ctx,world,{line,poly,circle,text},eva,size,shopW,shopY);
   else if(banana)drawBananaCampus(ctx,world,{line,poly,circle,text},banana,castPositions,size);
   else if(gag)drawResearchAntic(ctx,world,{line,poly,circle,text,graphTemplate},castPositions,gag);
   else if(!opera&&!penguins){
     if(!pirate||pirate.f>.76)drawCollaborations(ctx,world,{line,poly,circle,text,graphTemplate},castPositions);
     drawRefreshments(ctx,world,{line,poly,circle,text,graphTemplate},castPositions);
   }
   const visitor=plan.visitorAt(age);
   if(visitor&&!banana&&!opera&&!penguins&&t>=60){
     const vy=ground-8;
     drawCharacter(ctx,world,{line,circle,text},visitor.name,visitor.x,vy,{scale:size,walk:visitor.walking?1.7:0,pose:"stand",facing:visitor.facing});
     if(visitor.speak||visitor.stare){
       const msg=visitor.speak?visitor.remark:"…";
       bananaBubble(ctx,{line,poly,circle,text},world,visitor.x,ground-110,msg,vy-65*size);
     }
   }
 }
 if(penguins)drawPenguinShow(ctx,world,{line,poly,circle,text},penguins.s,penguins.cast);
 ctx.restore();
}

export function drawRocketGuest(ctx,world,{line,circle,text}){
 const m=campusGuests(world).maria;
 if(!m?.riding)return;
 const size=Math.max(.73,Math.min(1.03,world.W/600));
 drawCharacter(ctx,world,{line,circle,text},"Mariaclara",m.x,m.y,{scale:size,pose:"ride",happy:true});
 if(world.age<world.ignition+1.5)text("To the stars!",Math.min(world.W-44,m.x+32),m.y-82*size,10,"#ffe39c",800);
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
 }else if(i===8){
   box(170,42,158,22,"Minimal counterexample H",gold);
   const f=smooth((u-.08)/.44);
   arrow(170,54,lerp(170,80,f),lerp(54,71,f));arrow(170,54,lerp(170,259,f),lerp(54,71,f));
   if(u>.32){box(80,80,132,22,"Imprimitive cases",blue);box(259,80,132,22,"Primitive rank 3",blue);}
   if(u>.52){arrow(259,92,259,104);box(259,111,144,20,"Smaller Hᵢ → induction",green);text("classification ✓",80,109,10,green,850);}
   gag("The smallest counterexample runs out of hiding places.");
 }else if(i===9){
   // Two copies of 2K2, with four inter-pair perfect matchings.
   // Twisting just the last matching gives the Wagner graph.
   const base=[[0,1],[2,3],[4,5],[6,7]];
   const connect=twisted=>{
     const e=base.slice();
     for(let i=0;i<2;i++)for(let j=0;j<2;j++)for(let k=0;k<2;k++)
       e.push([2*i+k,4+2*j+(twisted&&i===1&&j===1?1-k:k)]);
     return e;
   };
   const p=ring(65,82,8,27),q=ring(272,82,8,27);
   graph(p,connect(false),[]);graph(q,connect(true),u>.55?[0,1,2,3]:[],[[2,7],[3,6]]);
   text("Cube Q₃",65,40,10,hot,800);text("Wagner",272,40,10,green,800);
   const labels=["M","M","M",u>.28?"M̄":"M"];
   for(let k=0;k<4;k++)box(155+(k%2)*29,68+Math.floor(k/2)*25,27,22,labels[k],k===3&&u>.28?green:blue);
   text("connection matrix",170,42,9,blue,800);
   if(u>.58){text("×",65,112,14,hot,900);text("✓",272,112,13,green,900);}
   gag("The cube applied. Wagner brought the Hadamard passport.");
 }else if(i===10){
   // Only a schematic growth comparison, not numerical bounds for a
   // particular classical family or a claim about the small cases.
   text("schematic · as parameters grow",170,37,9,blue,800);
   line(57,110,286,110,muted,1.3);
   const f=smooth((u-.05)/.75),bp=14+21*f,fp=10+47*f*f;
   ctx.fillStyle="#6599c6";ctx.fillRect(76,110-bp,72,bp);ctx.fillStyle="#d2b160";ctx.fillRect(193,110-fp,72,fp);
   text("q^O(n²)",112,110-bp-8,10,blue,850);text("s!",229,110-fp-8,12,gold,850);
   text("classical group",112,115,8,blue,800);text("clique permutations",229,115,8,gold,800);
   if(u>.65)text("small cases: separate checks",112,50,8,green,800);
   gag("Even ΓL asks factorials to stop showing off.");
 }else if(i===11){
   const p=ring(65,82,6,31),e=[];
   for(let a=0;a<6;a++)for(let b=a+1;b<6;b++)if(b-a!==3)e.push([a,b]);
   graph(p,e,u>.40?[0,1,3,5]:[0,1,2,3],[]);
   if(u>.40)arrow(p[2][0],p[2][1],p[5][0],p[5][1],green);
   text("T(4), |Aut| = 48",65,37,9,blue,850);text("opposite pair swapped",65,115,8,green,800);
   // Two disjoint 5-cliques in the Schläfli model in eppa-launch.mjs:
   // E0..E4 and Q0,Q1,Q2,Q5,L34 (zero-based index 24). Six cross edges.
   const a=ring(187,79,5,18),b=ring(279,79,5,18),xs=[...a,...b],edges=[];
   for(let j=0;j<5;j++)for(let k=j+1;k<5;k++)edges.push([j,k],[j+5,k+5]);
   for(const [j,k] of [[0,0],[0,4],[1,1],[1,4],[2,2],[2,4]])edges.push([j,k+5]);
   graph(xs,edges,Array.from({length:10},(_,k)=>k));
   if(u>.4){const v=[187,46];for(const p of a)line(...v,...p,green,.8);circle(...v,4.4,green);text("+1",187,37,8,green,850);text("×",279,44,15,hot,900);}
   text("extendable",187,107,8,green,800);text("maximal",279,107,8,hot,800);
   gag("Same K₅. Very different extension paperwork.");
 }else if(i>=12&&i<=14){
   // Actual induced Schläfli graph selections in the cubic-surface model.
   // Vertices E_0...E_5,Q_0...Q_5,L_01...L_45 are indexed 0...26.
   const G=graphTemplate("Schläfli"),N=[1,2,3,4,5,6,17,18,19,20,21,22,23,24,25,26],
     B=[7,8,9,10,11,12,13,14,15,16];
   const A=i===14?[7]:[],D=i===14?[1,6]:[];
   const moved=smooth((u-.12)/.58);
   const q=new Map(N.map((v,k)=>[v,[39+(k%4)*24,48+Math.floor(k/4)*21]]));
   B.forEach((v,k)=>q.set(v,[221+(k%5)*23,58+Math.floor(k/5)*36]));
   q.set(0,[166,78]);
   if(i===12){
     text("N(v) · 16 vertices",75,36,9,green,800);text("anti-N(v) · 10 vertices",265,36,9,blue,800);
     for(const [a,b] of G.edges)if(N.includes(a)&&N.includes(b)||B.includes(a)&&B.includes(b))line(...q.get(a),...q.get(b),"#859bb7",.52);
     circle(...q.get(0),7,gold);text("v",166,78,8,ink,850);
     for(const v of N)circle(...q.get(v),3.2,green);for(const v of B)circle(...q.get(v),3.5,blue);
     if(u>.45){text("80 edges",75,117,9,green,800);text("40 edges",265,117,9,blue,800);}
     gag("Two offices, one fixed vertex: no departmental transfers.");
   }else if(i===13){
     text("Double six · 12 lines",89,36,9,gold,800);text("15 remaining lines Lij",253,36,9,green,800);
     const ds=Array.from({length:12},(_,k)=>[32+(k%6)*22,59+Math.floor(k/6)*36]);
     const remaining=Array.from({length:15},(_,k)=>[215+(k%5)*20,55+Math.floor(k/5)*25]);
     // Two K6s plus a matching in the disjointness graph.
     ctx.save();ctx.globalAlpha=1-moved*.87;
     for(const [a,b] of G.edges)if(a<12&&b<12)line(...ds[a],...ds[b],blue,.65);
     for(let k=0;k<12;k++)circle(ds[k][0],ds[k][1]+moved*22,3.3,hot);
     ctx.restore();
     text("E",15,59,9,blue,800);text("Q",15,95,9,blue,800);
     for(const [a,b] of G.edges)if(a>=12&&b>=12)line(...remaining[a-12],...remaining[b-12],moved>.7?green:"#728ca9",.55);
     for(const p of remaining)circle(...p,3,green);
     if(u>.42)text("T(6): 15 vertices, 60 edges",250,114,8.8,green,800);
     gag("The double six has left the chat.");
   }else{
     const S=N.filter(v=>!D.includes(v)).concat(A);
     text("16-neighbour pole",75,36,9,green,800);text("add 1 · remove 2",253,36,10,gold,800);
     for(const [a,b] of G.edges)if(N.includes(a)&&N.includes(b)){
       if(!D.includes(a)&&!D.includes(b)||moved<.5)line(...q.get(a),...q.get(b),"#7990ab",.55);
     }
     for(const v of N){const [x,y]=q.get(v);if(D.includes(v)){
       circle(x,y+28*moved,Math.max(.1,3.5*(1-moved)),hot);
     }else circle(x,y,3.4,green);}
     for(const v of B){const [x,y]=q.get(v);const k=A.indexOf(v);
       if(k<0)circle(x,y,3,muted);
       else{const r=[x+(154-x)*moved,y+(49+k*14-y)*moved];q.set(v,r);circle(...r,4,gold);}
     }
     if(moved>.9)for(const [a,b] of G.edges)if(S.includes(a)&&S.includes(b)&&(A.includes(a)||A.includes(b)))line(...q.get(a),...q.get(b),gold,.6);
     text("No. 08 · 15 vertices · 66 edges",236,115,8.5,green,800);
     gag("One arrived. Two left. The witness survived.");
   }
 }else if(i===15){
   // The two subconstituents of T(6) at {1,2}. The adjacent pairs
   // {1,i},{2,i} form two K4s with a matching; the others form T(4).
   const p=Array.from({length:8},(_,k)=>[34+(k%4)*31,55+Math.floor(k/4)*48]);
   const e=[];for(let a=0;a<8;a++)for(let b=a+1;b<8;b++)if((a<4)===(b<4)||b-a===4)e.push([a,b]);
   graph(p,e,Array.from({length:8},(_,i)=>i));text("N(12) · two matched K₄s",81,36,9,green,800);
   const r=ring(255,82,6,34),s=[];for(let a=0;a<6;a++)for(let b=a+1;b<6;b++)if(b-a!==3)s.push([a,b]);
   graph(r,s,[]);text("outside N(12): T(4)",255,36,9,blue,800);
   if(u>.35){box(170,74,42,26,"12",gold);arrow(148,74,132,74);arrow(192,74,212,74);}
   gag("The triangular graph has two smaller departments."); 
 }else{
   throw new RangeError("Unknown proof scene "+i);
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



// Fictional editorial theatre, separate from scientific proof sketches.
export function drawEditorialScene(ctx,world,{line,poly,circle,text,roman}){
 const {phase,W,H,ground,t,age}=world;
 if(!["delivery","report","party","landing","recovery","revision"].includes(phase))return;
 const r=world.report,gold="#ffe1a0",ink="#263650",paper="#f8ebce",green="#a7e8bd";
 const size=Math.max(.73,Math.min(1.03,W/600));
 const center=W*.5,spacing=Math.min(48,W*.115),rx=center+(r.reader-2)*spacing;
 const y=ground-12;
 function envelope(x,y,z=1,seal=true){
   ctx.save();ctx.translate(x,y);ctx.scale(z,z);
   ctx.fillStyle=paper;ctx.fillRect(-24,-15,48,30);ctx.strokeStyle="#a58e61";ctx.strokeRect(-24,-15,48,30);
   line(-24,-15,0,4,"#af956b",1);line(24,-15,0,4,"#af956b",1);
   line(-24,15,-5,-1,"#ba9b71",.8);line(24,15,5,-1,"#ba9b71",.8);
   if(seal){circle(0,3,5.5,"#a3423e");text("R",0,3,6,paper,850);}
   ctx.restore();
 }
 function wrap(s,width,fs){
   ctx.font="650 "+fs+"px system-ui";const lines=[];let row="";
   for(const word of s.split(" ")){
     const q=row?row+" "+word:word;
     if(row&&ctx.measureText(q).width>width){lines.push(row);row=word;}else row=q;
   }if(row)lines.push(row);return lines;
 }
 ctx.save();
 if(phase==="delivery"){
   const f=smooth((age-REVIEW_START)/5),cx=-50+(rx-38+50)*f;
   // Official parade: top hat, gold seal, lectern, trumpets and red carpet.
   ctx.fillStyle="#a44348";ctx.fillRect(Math.max(0,cx-35),ground-5,Math.min(W,rx+38)-Math.max(0,cx-35),5);
   drawCharacter(ctx,world,{line,circle,text},"Editorial courier",cx,y,{scale:size,walk:f<.99?1.7:0,pose:"stand",shirt:"#23344e"});
   ctx.fillStyle="#182238";ctx.fillRect(cx-11*size,y-59*size,22*size,3*size);ctx.fillRect(cx-7*size,y-75*size,14*size,17*size);
   line(cx-7*size,y-61*size,cx+7*size,y-61*size,gold,2);
   envelope(cx+23*size,y-37*size,.72);
   const w=Math.min(W-20,330),bx=(W-w)/2,by=Math.max(180,H*.32);
   ctx.fillStyle="#17283eec";ctx.fillRect(bx,by,w,75);ctx.strokeStyle=gold;ctx.strokeRect(bx,by,w,75);
   text("OFFICIAL EDITORIAL CORRESPONDENCE",center,by+15,Math.min(12,w*.037),gold,850);
   for(const [i,l] of wrap(r.editor,w-20,12).entries())text(l,center,by+36+i*14,12,paper,700);
   text("To the crew of "+world.label,center,by+65,10,green,700);
   for(const d of [-1,1]){const x=center+d*Math.min(125,W*.32),ty=by+87;line(x,ty,x-d*22,ty-7,gold,2);poly([[x-d*22,ty-11],[x-d*31,ty-15],[x-d*31,ty-3],[x-d*22,ty-3]],gold);for(let k=0;k<3;k++)line(x-d*(35+k*5),ty-12-k*3,x-d*(38+k*5),ty-15-k*3,gold,.9);}
 }
 if(phase==="report"){
   const f=age-DELIVERY_END,section=f<10?0:1,w=Math.min(W-20,480),bx=(W-w)/2,by=Math.max(155,H*.27);
   envelope(rx+17*size,y-30*size,.55,false);
   const reader=NAMES[r.reader],label=reader+" reads aloud",lx=Math.max(65,Math.min(W-65,rx)),ly=ground-106;
   ctx.fillStyle="#163349";ctx.fillRect(lx-63,ly-10,126,20);poly([[lx-5,ly+10],[lx+5,ly+10],[rx,ly+19]],"#163349");
   text(label,lx,ly,10,gold,800);
   ctx.fillStyle="#533c32";ctx.fillRect(bx-3,by-3,w+6,204);ctx.fillStyle=paper;ctx.fillRect(bx,by,w,198);
   ctx.strokeStyle="#b79b65";ctx.strokeRect(bx+5,by+5,w-10,188);
   text("FICTIONAL REFEREE REPORT",center,by+19,13,ink,850);
   let fs=Math.min(15,Math.max(12,w*.04));const jl=wrap(r.editor,w-30,11);
   jl.forEach((l,i)=>text(l,center,by+36+i*13,11,"#705b4b",700));
   line(bx+12,by+58,bx+w-12,by+58,"#c5ac83",1);
   let rows=wrap(r.lines[section],w-30,fs);while(rows.length*fs*1.2>97&&fs>10){fs-=.5;rows=wrap(r.lines[section],w-30,fs);}const spacing=fs*1.2;
   rows.forEach((l,i)=>text(l,center,by+73+i*spacing,fs,ink,650));
   const stamp=section===1?(r.outcome==="accept"?"ACCEPTED":"REVISION REQUESTED"):"REPORT · 1 OF 2";
   text(stamp,center,by+181,Math.min(14,w*.041),section===0?"#695c52":r.outcome==="accept"?"#337855":"#a44348",900);
 }
 if(phase==="party"){
   const u=age-READING_END;
   // Smiling hand-drawn celestial cut-outs, in the spirit of a silent
   // trick film. Their faces and the star's arms dance with the crew.
   for(let i=0;i<5;i++){
     const cx=W*(.12+i*.19),cy=H*.32+Math.sin(t*2+i)*14+(i%2)*48,rad=Math.min(29,W*.055),z=Math.sin(t*4+i);
     ctx.save();ctx.translate(cx,cy);ctx.rotate(.12*z);
     if(i%2===0){const pts=Array.from({length:10},(_,j)=>{const a=j*Math.PI/5-Math.PI/2,r0=j%2?rad*.46:rad;return [Math.cos(a)*r0,Math.sin(a)*r0];});poly(pts,["#f6dc8e","#f7d9ae","#c7dfec"][i/2],"#efd3a0");}
     else{circle(0,0,rad,i===1?"#d5b1e2":"#b6d3e5");if(i===3){ctx.beginPath();ctx.ellipse(0,0,rad*1.5,rad*.34,-.25,0,2*Math.PI);ctx.strokeStyle="#e6ce9a";ctx.lineWidth=2;ctx.stroke();}}
     circle(-rad*.18,-rad*.08,2,ink);circle(rad*.18,-rad*.08,2,ink);
     ctx.beginPath();ctx.arc(0,rad*.07,rad*.23,0,Math.PI);ctx.strokeStyle=ink;ctx.lineWidth=1.6;ctx.stroke();
     for(const d of [-1,1]){line(d*rad*.7,rad*.3,d*rad*1.12,rad*.05+z*5,gold,2);circle(d*rad*1.12,rad*.05+z*5,2.3,paper);}
     ctx.restore();
   }
   const bannerY=H*.46+Math.sin(t*2)*3;
   ctx.fillStyle="#284c48";ctx.fillRect(center-Math.min(154,W*.43),bannerY-17,Math.min(308,W*.86),34);
   text("ACCEPTED · CELEBRATION!",center,bannerY,Math.min(17,W*.043),gold,900);
   for(let i=0;i<5&&age<PARTY_END-3;i++){
     const x=center+(i-2)*spacing,y0=y-30-Math.abs(Math.sin(t*5+i))*7,coffee=i===0||i===3||i===4;
     ctx.fillStyle=coffee?"#eee5d0":"#ebd7aa";ctx.fillRect(x+13*size,y0-9,11*size,13);
     ctx.fillStyle=coffee?"#b98b5b":"#e0af48";ctx.fillRect(x+14*size,y0-6,9*size,9);
     circle(x+18*size,y0-8,5*size,"#fff4d8");
     ctx.strokeStyle="#eee5d0";ctx.beginPath();ctx.arc(x+25*size,y0-1,4*size,-Math.PI/2,Math.PI/2);ctx.stroke();
   }
   if(u<9)text("Cappuccino for Sofia · cheers to the whole crew!",center,ground-113,Math.min(13,W*.033),paper,800);
 }
 if(phase==="landing"){
   const u=(age-READING_END)/(LAND_END-READING_END);
   text(u<.46?"RETURN TO LAUNCH SITE":u<.8?"RETRO BURN · DESCENT BRAKING":"LANDING LEGS LOCKED",center,Math.max(150,H*.28),Math.min(15,W*.04),gold,850);
   const x=center,yy=ground-2;
   for(const d of [-1,1])line(x+d*37,yy-8,x+d*48,yy-8,"#f0c971",3);
 }
 if(phase==="recovery")text(age<TOW_START?"TOUCHDOWN! NO LEMMAS LOST.":"BACK TO THE WORKSHOP",center,ground-122,Math.min(13,W*.035),green,850);
 if(phase==="revision"){
   const f=clamp((age-TOW_END)/(world.readyAt-TOW_END)),cx=center,cy=H*.43,w=Math.min(300,W-20);
   ctx.fillStyle="#152c43ed";ctx.fillRect(cx-w/2,cy-25,w,62);ctx.strokeStyle="#7896a5";ctx.strokeRect(cx-w/2,cy-25,w,62);
   text("RESPONSE TO THE REFEREE",cx,cy-13,Math.min(13,W*.035),gold,850);
   const lines=["Replace the faulty lemma","Rewrite the proof","Check every extension"];
   for(let i=0;i<3;i++)text((f>=(i+1)/4?"✓ ":"□ ")+lines[i],cx,cy+1+i*12,10,f>=(i+1)/4?green:paper,700);
 }
 ctx.restore();
}


// The Steiner pirates are a fictional shadow play on the horizon. All
// motions and effects are functions of scene age (no frame-dependent RNG).
function pirateShip(ctx,{line,poly,circle},x,y,k,d,scene,t){
 const ink="#060a13",rig="#0b101b",rim="#263950";
 ctx.save();ctx.translate(x,y);ctx.rotate(d*(scene.solve?.20*scene.sink:0)+.022*Math.sin(t*2+d)+(scene.battle?.025*Math.sin(t*18+d):0));ctx.scale(d*k,k);
 // Tall three-masted galleon: tapered hull, high stern castle, bowsprit,
 // curved square sails, rigging, crow's nest and a little Jolly Roger.
 poly([[-112,-37],[-115,-66],[-99,-66],[-99,-53],[-80,-53],[-80,-32],[66,-32],[91,-42],[105,-46],[113,-55],[120,-49],[103,-20],[78,-5],[-80,-4],[-107,-20]],ink);
 line(88,-40,137,-75,ink,5);
 line(-102,-26,87,-26,rim,1.3);
 for(const [mx,h,w] of [[-67,127,45],[-7,217,66],[55,158,51]]){
   line(mx,-28,mx,-h,ink,5);
   line(mx-4,-h+12,-97,-38,rig,1);
   line(mx+4,-h+14,95,-38,rig,1);
   for(const vv of [0,1]){
     const top=-h+24+vv*(h*.30),bottom=top+h*.29,left=mx-w*.52,right=mx+w*.52;
     line(left-5,top,right+5,top,ink,4);
     ctx.fillStyle=ink;ctx.beginPath();ctx.moveTo(left,top+2);ctx.quadraticCurveTo(mx+5,top+10,right,top+2);
     ctx.quadraticCurveTo(right+12,(top+bottom)/2,right-1,bottom);
     ctx.quadraticCurveTo(mx,bottom-13,left,bottom);ctx.quadraticCurveTo(left+13,(top+bottom)/2,left,top+2);ctx.closePath();ctx.fill();
   }
   if(mx===-7){
     poly([[mx-8,-h+17],[mx+8,-h+17],[mx+5,-h+25],[mx-5,-h+25]],ink);
     const flutter=Math.sin(t*4+d)*5;
     poly([[mx,-h],[mx+35,-h+4+flutter],[mx+30,-h+24+flutter],[mx,-h+19]],ink);
     circle(mx+15,-h+11+flutter*.40,4,"#9cabb4");
     line(mx+9,-h+17+flutter*.40,mx+21,-h+18+flutter*.40,"#9cabb4",1.3);
     line(mx+10,-h+20+flutter*.40,mx+20,-h+15+flutter*.40,"#9cabb4",1.3);
   }
 }
 // Dark gun ports and projecting toy cannon barrels. The single captain
 // stands on the foredeck, in a tricorn hat, cheering with both bent arms.
 for(let j=0;j<5;j++){const xx=-68+j*30;
   ctx.fillStyle="#1d2c3b";ctx.fillRect(xx-6,-24,12,10);circle(xx,-19,3,ink);
 }
 line(82,-39,103,-42,ink,7);circle(82,-35,7,ink);
 poly([[85,-53],[105,-53],[105,-59],[85,-59]],ink);
 ctx.save();ctx.translate(96,-59);ctx.scale(1.13,1.13);
 const joy=scene.discovery&&!scene.sink;
 if(joy)ctx.translate(0,-4*Math.abs(Math.sin(t*8+d)));
 circle(0,-23,6,ink);poly([[-11,-28],[-5,-35],[0,-31],[5,-35],[11,-28],[0,-26]],ink);line(-10,-28,10,-28,"#475467",1.3);
 poly([[-5,-18],[5,-18],[8,-4],[-8,-4]],ink);
 line(-3,-5,-5,0,ink,3);line(3,-5,5,0,ink,3);
 for(const side of [-1,1]){
   const w=joy?Math.sin(t*10+side)*2:0;
   line(side*5,-17,side*10,-13,ink,3.8);
   line(side*10,-13,side*(joy?13:12),joy?-25+w:-10,ink,3.8);
 }
 ctx.restore();ctx.restore();
}

export function drawPirateBackground(ctx,world,deps){
 const {W,H,ground,age,t}=world,p=pirateSceneAt(world.research,age,W);
 if(world.phase!=="research"||!p)return;
 const {line,poly,circle}=deps;
 const k=Math.min(W*.43/250,H*.40/226),y=ground-112;
 const left=-160*k+(W*.245+160*k)*p.arrival*(1-p.leave),right=W-left;
 const waterAlpha=smooth(p.f/.10)*(1-smooth((p.f-.92)/.08));
 // A misty sea behind the workshop, revealing the ships' silhouettes.
 ctx.save();ctx.globalAlpha=.68*waterAlpha;
 const grad=ctx.createLinearGradient(0,y-18,0,y+40);grad.addColorStop(0,"#253d5200");grad.addColorStop(.33,"#38536c");grad.addColorStop(1,"#20354700");
 ctx.fillStyle=grad;ctx.fillRect(0,y-16,W,57);ctx.restore();
 ctx.save();ctx.beginPath();ctx.rect(0,0,W,y+1);ctx.clip();
 const bob=2.5*Math.sin(t*1.6),dive=p.sink*(245*k+14);
 pirateShip(ctx,deps,left,y+bob+dive,k,1,p,t);
 pirateShip(ctx,deps,right,y-bob+dive,k,-1,p,t);
 ctx.restore();
 // Discrete volleys, travelling arcs, luminous impacts and rolling smoke.
 if(p.solve){
   for(let j=0;j<12;j++){
     const fire=.675+j*.0135,side=j%2? -1:1,life=(p.f-fire)*(p.end-p.begin);
     if(life<0||life>5.3)continue;
     const a=side===1?left:right,b=side===1?right:left;
     const sx=a+side*104*k,sy=y-42*k,tx=b-side*61*k,ty=y-28*k;
     const flight=.56+((j%3)*.10);
     if(life<.20){
       const r=(.20-life)/.20;
       ctx.save();ctx.globalAlpha=r;circle(sx,sy,(12+3*j%4)*k,"#ffd077");circle(sx,sy,6*k,"#fff4c2");ctx.restore();
     }
     if(life<flight){
       const f=clamp(life/flight),x=sx+(tx-sx)*f,yy=sy+(ty-sy)*f-44*k*Math.sin(Math.PI*f);
       line(x-side*9*k,yy-2*k,x,yy,"#ef9868",2*k);circle(x,yy,3.9*k,"#111823");
     }else{
       const d=life-flight,fade=1-clamp(d/4.5);
       if(d<.25){ctx.save();ctx.globalAlpha=1-d/.25;circle(tx,ty,16*k*(1+d), "#e8ac63");circle(tx,ty,8*k,"#fff0ab");for(let q=0;q<7;q++){const a=q*2*Math.PI/7+j;line(tx+10*k*Math.cos(a),ty+10*k*Math.sin(a),tx+(22+d*30)*k*Math.cos(a),ty+(22+d*30)*k*Math.sin(a),"#ffc46d",1.3*k);}ctx.restore();}
       ctx.save();
       for(let i=0;i<6;i++){
         const q=Math.max(0,d-i*.18);if(q===0)continue;
         ctx.globalAlpha=.66*fade;circle(tx+side*(i*3+Math.sin(j*3+i)*8)*k,ty-(q*18+i*5)*k,(5+q*7+i*2)*k,i%2?"#293440":"#111a27");
       }
       ctx.restore();
     }
   }
 }
 ctx.save();ctx.globalAlpha=.72*waterAlpha;
 for(let row=0;row<3;row++)for(let j=0;j<Math.ceil(W/43);j++){
   const x=j*43+(row%2)*17+8*Math.sin(t*1.3+j),yy=y+row*7+Math.sin(j*1.4+t)*2;
   line(x,yy,x+19,yy,"#7794a7",row===0?1.5:.7);
 }
 ctx.restore();
 // Non-graphic slapstick: the captains pop up in little lifeboats while
 // their ships go down; the sea itself returns to the ordinary background.
 if(p.solve&&p.sink>.45){
   ctx.save();ctx.globalAlpha=smooth((p.sink-.45)/.15)*(1-smooth((p.f-.96)/.04));
   for(const [x,d] of [[left,1],[right,-1]]){
     const u=x+d*(p.sink-.45)*45*k,yy=y-2+Math.sin(t*3+d)*2;
     poly([[u-13*k,yy],[u+13*k,yy],[u+7*k,yy+6*k],[u-7*k,yy+6*k]],"#070d17");
     circle(u,yy-9*k,4*k,"#070d17");poly([[u-7*k,yy-12*k],[u,yy-17*k],[u+7*k,yy-12*k]],"#070d17");
     line(u-8*k,yy-2*k,u+10*k,yy-10*k,"#070d17",2*k);
   }
   ctx.restore();
 }
}

// This replaces the ordinary inset cabaret for the duration of a pirate
// visit, keeping the large background ships visible rather than hiding them.
export function drawPirateDialogue(ctx,world,{line,poly,circle,text}){
 const {W,H,ground,age}=world,p=pirateSceneAt(world.research,age,W);
 if(world.phase!=="research"||!p)return;
 const gold="#ffe2a1",green="#a4ebc9",blue="#d9e8f5",water=ground-112;
 const k=Math.min(W*.43/250,H*.40/226),top=Math.max((world.fireworkCeiling??H*.23)+20,water-222*k-30);
 const bubble=(cx,cy,rows,maxW)=>{
   const w=Math.min(maxW,Math.max(108,...rows.map(v=>v.length*6.6+20))),fs=Math.min(13,(w-12)/Math.max(...rows.map(v=>v.length)) * 1.65),h=rows.length*15+10;
   ctx.fillStyle="#122237f2";ctx.fillRect(cx-w/2,cy-h/2,w,h);ctx.strokeStyle="#b69d6e";ctx.strokeRect(cx-w/2,cy-h/2,w,h);
   poly([[cx-7,cy+h/2-1],[cx+6,cy+h/2-1],[cx,cy+h/2+8]],"#122237");
   for(let i=0;i<rows.length;i++)text(rows[i],cx,cy-h/2+12+i*15,fs,i===0?gold:blue,750);
 };
 if(p.ask){
   bubble(W*.25,top,["HONZA, SOFIA!","Steiners solved yet?"],W*.47);
   bubble(W*.75,top,["Ahoy, mathematicians!","Any Steiner news?"],W*.47);
 }
 if(p.refuse)bubble(W*.47,ground-154,["Honza & Sofia","Not yet, captains!"],Math.min(W-16,252));
 if(p.wait)bubble(W*.47,ground-154,["Honza & Sofia","Wait a moment…"],Math.min(W-16,252));
 if(p.proof){
   // The proof sketch follows steiner-parity.tex: complement incidence,
   // exact pair closure, the three pair-union condition, and coherent
   // extensions induced by ordinary hypergraph EPPA.
   const w=Math.min(460,W-20),x=W/2,y=Math.max((world.fireworkCeiling??H*.23)+8,water-222*k-139),h=124;
   ctx.fillStyle="#152d37f7";ctx.fillRect(x-w/2,y,w,h);ctx.strokeStyle="#c8b07c";ctx.strokeRect(x-w/2,y,w,h);
   const fit=(v,fs)=>Math.min(fs,(w-18)/(v.length*.57));
   text("Sofia + Honza · Steiner EPPA",x,y+13,fit("Sofia + Honza · Steiner EPPA",14),gold,850);
   const rows=[
     "Pad closed sets C_i: equal containment counts by size.",
     "X(x) = {i : x ∉ C_i}",
     "X(y) ⊆ X(a) ∪ X(b)  ⇔  y ∈ cl({a,b})",
     "B[X∪Y] = B[Y∪Z] = B[Z∪X] = {X,Y,Z}",
     "Match traces; apply coherent hypergraph EPPA."
   ];
   for(let j=0;j<rows.length;j++){
     const shown=clamp(p.proofWrite*rows.length-j);if(shown<=0)continue;
     text(rows[j].slice(0,Math.ceil(rows[j].length*shown)),x,y+32+j*16,fit(rows[j],12),j===2?green:blue,j===2?850:650);
   }
   if(p.discovery)text("Q.E.D.!",x,y+h-10,13,green,900);
 }
 if(p.cheer&&!p.proof){
   bubble(W*.25,top,["A ONE-PARAGRAPH PROOF!","Huzzah!"],W*.47);
   bubble(W*.75,top,["THE STEINERS ARE SOLVED!","Huzzah!"],W*.47);
 }
 if(p.battle&&p.f>=.72&&p.f<.84)bubble(W*.5,top,["A CANNON SALUTE!","For coherent EPPA!"],Math.min(W-24,235));
 if(p.solve&&p.sink>.45&&p.f<.97)bubble(W*.5,top,["The proof floats.","The ships do not."],Math.min(W-24,220));
}

