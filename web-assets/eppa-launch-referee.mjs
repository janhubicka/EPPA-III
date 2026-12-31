// Entirely fictional editorial correspondence. No real journal or referee is
// implied; outcomes belong to the animation, not the actual EPPA papers.
export const REPORTS={
  accept:[
    {editor:"Journal of Extremely Extendable Things",reader:0,lines:["The referee checked every partial automorphism. Even the referee's objections extended to compliments.","The paper is accepted. Please do not extend the bibliography to infinity."]},
    {editor:"Proceedings of the Royal Society of Graphs",reader:2,lines:["The proof is surprisingly correct. I had prepared a magnificent counterexample, but it turned out to be a vertex.","Accepted. The counterexample has been offered a visiting position."]},
    {editor:"Annals of Improbable Mathematics",reader:3,lines:["I asked the authors for a shorter proof. They sent a longer paper containing the short proof, its complement, and a sauna.","All objections have evaporated. Accepted with steam."]},
    {editor:"The International Journal of Reviewer Two",reader:1,lines:["I tried to reject the manuscript, but every objection was isomorphic to one already answered.","The last objection has no orbit of its own. Accept."]},
    {editor:"Transactions on Finite Infinity",reader:0,lines:["The authors promised a finite witness. The referee found it, although the appendix required a small telescope.","Accepted. The telescope may remain in the acknowledgements."]},
    {editor:"Journal of Mathematical Espresso",reader:2,lines:["After four cappuccinos, Lemma 7 finally commuted with my brain. Even the foam satisfies EPPA.","Accepted. Please include the coffee machine in the funding statement."]},
    {editor:"Royal Archive of Beautiful Counterexamples",reader:3,lines:["The graphs are vertex-transitive, the argument is compelling, and the references are only moderately sentient.","Unanimously accepted, including by the graph in Figure 9."]}
  ],
  revise:[
    {editor:"Journal of Extremely Extendable Things",reader:2,lines:["Reviewer Two has found a serious gap: the proof of the lemma is on page 72, while the lemma is on page 4.","Please bring them within walking distance. Major revision; return the rocket."]},
    {editor:"Annals of Improbable Mathematics",reader:0,lines:["The referee's calculator refuses to recognise the letter c. When pressed, it starts another million graphs.","Please replace c by an honest explanation. Revision requested."]},
    {editor:"Transactions on Finite Infinity",reader:1,lines:["Your argument is finite, but my list of comments is not. In particular, the word obvious is doing an alarming amount of work.","Finite revision requested: give obvious a proper proof."]},
    {editor:"The International Journal of Reviewer Two",reader:3,lines:["The manuscript is almost perfect. Unfortunately, the referee has discovered that the second diagonal of the square is also a diagonal.","Please revise the geometry of Figure 3. The launch vehicle must return."]},
    {editor:"Journal of Mathematical Espresso",reader:0,lines:["The paper contains a coffee-stained diagram which appears to prove a stronger theorem than the text.","Please reproduce the coffee stain in LaTeX, or prove the theorem. Minor revision."]},
    {editor:"Royal Archive of Beautiful Counterexamples",reader:2,lines:["The counterexample on page 19 has escaped its orbit and is currently in our editorial office.","Please tame it, check the stabiliser, and resubmit. Major revision."]},
    {editor:"Proceedings of the Royal Society of Graphs",reader:3,lines:["The Schläfli graph has issued twenty-seven separate referee reports. Sixteen are neighbours of the main objection.","Please consolidate these into one response and improve the proof."]}
  ]
};
export const REVIEW_START=150, DELIVERY_END=157, READING_END=177, PARTY_END=195,
  LAND_END=189,TOW_START=192,TOW_END=198,READY_AT=214,CYCLE_DURATION=220;
export const clamp=x=>Math.max(0,Math.min(1,x));
export const smooth=x=>{x=clamp(x);return x*x*(3-2*x);};
export function createRefereeDirector(seed){
  let state=(seed^0x5723f3f9)>>>0;
  const random=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state/4294967296;};
  const decks={accept:[],revise:[]};
  const last={accept:-1,revise:-1};
  return (volume,version)=>{
    // The real initial launch and every report remain distinct. The first
    // fictional response guarantees a return flight; at most two revisions
    // per paper guarantee eventual progress to later sequels.
    const outcome=version>=3?"accept":volume===3&&version===1?"revise":random()<(version===1?.56:.78)?"accept":"revise";
    if(!decks[outcome].length){
      const a=REPORTS[outcome].map((_,i)=>i);
      for(let i=a.length-1;i>0;i--){const j=Math.floor(random()*(i+1));[a[i],a[j]]=[a[j],a[i]];}
      if(a[0]===last[outcome])[a[0],a[1]]=[a[1],a[0]];
      decks[outcome]=a;
    }
    const index=decks[outcome].shift();last[outcome]=index;
    return {...REPORTS[outcome][index],outcome,index,volume,version};
  };
}
export function reviewPhase(age,report){
  if(age<REVIEW_START)return null;
  if(age<DELIVERY_END)return "delivery";
  if(age<READING_END)return "report";
  if(report.outcome==="accept")return age<PARTY_END?"party":age<READY_AT?"assembly":"ready";
  return age<LAND_END?"landing":age<TOW_END?"recovery":age<READY_AT?"revision":"ready";
}
export function returnedRocket(age,W,pad,workshopX){
  const center=W*.5;
  if(age<READING_END)return null;
  if(age<LAND_END){
    const u=clamp((age-READING_END)/(LAND_END-READING_END));
    // Starts above the visible sky, dives fast, brakes sharply and
    // finishes at zero descent speed. Lateral speed also goes to zero.
    return {x:center+W*.11*(1-smooth(u/.78)),y:pad-(pad+100)*(1-u)**2.4,
      landingLegs:smooth((u-.56)/.26),flame:u>.46,landed:false};
  }
  const u=smooth((age-TOW_START)/(TOW_END-TOW_START));
  return {x:center+(workshopX-center)*u,y:pad,landingLegs:1-u,flame:false,landed:true};
}
export function boardEvents(start,end,volume,version,guestSeed,plan){
  // Authors have actual journeys to the board. Reserve quiet gaps between
  // the existing sketches/visitor so neither actor is in two places at once.
  const busy=[...plan.antics,...(plan.visitor.name?[plan.visitor]:[]),...(plan.banana?[plan.banana]:[]),...(plan.eva?[plan.eva]:[]),...(plan.snow?[plan.snow]:[]),...(plan.penguins?[plan.penguins]:[]),...(plan.balko?[plan.balko]:[])].map(e=>[e.begin-1,e.end+1]);
  const choice=(guestSeed??0)%6;
  const result=[];
  // The slapstick discovery is an actual authored board event. It survives
  // subsequent launches exactly like the other mathematical chalk drawings.
  if(plan.banana?.kind==="bananas"){
    const b=plan.banana;result.push({begin:b.begin+20.3,end:b.begin+25.5,author:b.victim,design:b.theorem.id,banana:true});
  }
  const reserve=(target,span,author,design,extra={})=>{
    for(let shift=0;shift<=Math.floor(end-start);shift++){
      const begin=target+shift;
      if(begin<start+1||begin+span>end-2||busy.some(([a,b])=>begin<b&&begin+span>a)||plan.deliveries.some(e=>(e.person===author||extra.solo&&!extra.allowDrinks&&(extra.sport?e.person===0:e.person<2))&&begin<e.arrival+8&&begin+span>e.begin))continue;
      const e={begin,end:begin+span,author,design,...extra};
      if(!extra.solo)result.push(e);
      busy.push([e.begin-1,e.end+1]);return e;
    }
  };
  // Reserve the entire guest performance before ordinary board visits.
  // Max can never be simultaneously drawing somewhere else.
  plan.adam=null;
  if(plan.adamPreference){
    const party=plan.adamPreference==="party",sport=plan.adamPreference==="sport",span=party||sport?18:12;
    const target=start+(end-start)*(.19+((guestSeed>>>8)%9)/100);
    const extra=party?{adamParty:true}:{solo:true,sport};
    let event=reserve(target,span,party?"Max":"Adam",party?"pushout":null,extra)
      ||reserve(start+1,span,party?"Max":"Adam",party?"pushout":null,extra);
    if(!event&&sport){
      // Try a shorter visit before rearranging refreshments. Sofia cannot
      // run and refuse a beer / receive a cappuccino in the same moment.
      for(const seconds of [15,12]){event=reserve(start+1,seconds,"Adam",null,extra);if(event)break;}
      if(!event){
        event=reserve(start+1,12,"Adam",null,{solo:true,sport:true,allowDrinks:true});
        if(event){
          const overlaps=d=>event.begin<d.arrival+8&&event.end>d.begin;
          const conflicts=plan.deliveries.filter(d=>d.person===0&&overlaps(d));
          const free=plan.deliveries.filter(d=>d.person!==0&&!overlaps(d));
          if(free.length<conflicts.length){busy.pop();event=null;}
          else{
            for(let i=0;i<conflicts.length;i++)for(const key of ["begin","arrival","end"]){
              [conflicts[i][key],free[i][key]]=[free[i][key],conflicts[i][key]];
            }
            plan.deliveries.sort((a,b)=>a.begin-b.begin);
          }
        }
      }
    }else if(!event&&!party)event=reserve(start+1,span,"Adam",null,{solo:true,allowDrinks:true});
    if(event)plan.adam={kind:plan.adamPreference,begin:event.begin,end:event.end,side:guestSeed%2?1:-1};
  }
  // Keep the entire pirate sketch clear of Adam, the other guests and
  // the existing slapstick. Avoid Sofia/Honza refreshments during their reply.
  plan.pirates=null;
  if(plan.piratePreference&&!plan.adam){
    const solve=plan.piratePreference==="solve";
    let candidates=[];
    // Prefer a spacious scene and naturally clear drinks. If necessary
    // exchange delivery slots (not their recipients or drinks), as the
    // sports cameo already does, preserving all five deliveries.
    for(const span of solve?[29,26,24]:[16,14]){
      for(let b=start+1;b+span<=end-2;b+=.75){
        if(busy.some(([a,z])=>b<z&&b+span>a))continue;
        const reply=b+span*.23,finish=b+span*(solve?.76:.61);
        const overlaps=d=>reply<d.arrival+8&&finish>d.begin;
        const conflicts=plan.deliveries.filter(d=>d.person<2&&overlaps(d));
        const free=plan.deliveries.filter(d=>d.person>=2&&!overlaps(d));
        if(conflicts.length<=free.length)candidates.push({b,span,conflicts,free,score:conflicts.length*4+(solve?29-span:16-span)});
      }
      if(candidates.some(c=>!c.conflicts.length))break;
    }
    if(candidates.length){
      const best=Math.min(...candidates.map(c=>c.score));candidates=candidates.filter(c=>c.score===best);
      const {b:begin,span,conflicts,free}=candidates[(guestSeed>>>12)%candidates.length];
      for(let i=0;i<conflicts.length;i++)for(const key of ["begin","arrival","end"]){
        [conflicts[i][key],free[i][key]]=[free[i][key],conflicts[i][key]];
      }
      plan.deliveries.sort((a,b)=>a.begin-b.begin);
      plan.pirates={outcome:plan.piratePreference,begin,end:begin+span,discovered:false};
      busy.push([begin-1,begin+span+1]);
      if(solve)result.push({begin:begin+span*.40,end:begin+span*.62,author:0,design:"steiner-closure",pirates:true});
    }
  }
  const {authors,designs,times}=plan.boardChoices;
  const duration=end-start;
  reserve(start+duration*times[0],11,authors[0],designs[0]);
  if(plan.adam?.kind!=="party"&&(choice%2===0||choice===5))reserve(start+duration*times[1],12,"Max","category");
  reserve(start+duration*times[2],11,authors[1],designs[1]);
  return result.sort((a,b)=>a.begin-b.begin);
}
export function boardAt(age,base,events){
  let design=base;
  for(const event of events){
    if(age<event.begin)break;
    const f=clamp((age-event.begin)/(event.end-event.begin));
    if(f>=1){design=event.design;continue;}
    if(event.adamParty)return {design,erase:smooth((f-.18)/.12),write:clamp((f-.30)/.18),
      newDesign:event.design,event,f,travel:smooth(f/.18)*(1-smooth((f-.84)/.16))};
    const erase=event.banana?smooth(f/.24):smooth((f-.25)/.21),write=event.banana?clamp((f-.24)/.76):clamp((f-.46)/.35);
    return {design,erase,write,newDesign:event.design,event,f,
      travel:smooth(f/.25)*(1-smooth((f-.82)/.18))};
  }
  return {design,erase:0,write:1,newDesign:design,event:null,f:0,travel:0};
}


