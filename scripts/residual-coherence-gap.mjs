// Resolve hereditary coherence directly from the permutation action.
// No graph reconstruction, orbit census, or obstacle computation is needed.
// A partial result is sound: every yes/no is exact; timeouts remain unknown.
import {spawnSync} from 'node:child_process';
import assert from 'node:assert/strict';
import {fromMask,count} from '../webapp/core.mjs';

export function gapDecide(n,gs,marks,seeds=new Map(),timeout=90000){
  const ordered=[...new Set(marks)].sort((a,b)=>count(a)-count(b)||(a<b?-1:a>b?1:0));
  const lists=xs=>JSON.stringify(xs.map(S=>fromMask(S,n).map(v=>v+1)));
  const warm=[...seeds].filter(([S,v])=>S&&['yes','no'].includes(v));
  const input=`
G:=Group(List(${JSON.stringify(gs.map(g=>g.map(v=>v+1)))},PermList));;
cache:=rec();; reps:=List([0..${n}],i->[]);;
EppaKey:=D->Concatenation("m",String(Sum(D,x->2^(x-1))));;
EppaGet:=function(D)
 local k;
 k:=EppaKey(D); if IsBound(cache.(k)) then return cache.(k); fi;
 return fail;
end;;
EppaPut:=function(D,s)
 local k,t;
 k:=EppaKey(D); t:=EppaGet(D);
 if t<>fail and t<>"unknown" and s<>"unknown" and t<>s then Error("inconsistent hereditary status"); fi;
 if t=fail or t="unknown" then cache.(k):=s; fi;
end;;
seedSets:=${lists(warm.map(x=>x[0]))};;
seedStatus:=${JSON.stringify(warm.map(x=>x[1]))};;
for i in [1..Length(seedSets)] do EppaPut(seedSets[i],seedStatus[i]); od;
# Exact splitting of the setwise restriction, not only existence of lifts.
EppaSplitRestriction:=function(K,D)
 local f,N,Q,qsize,nsize,L,q,g,h,gs0,tryG,p,rest,C;
 f:=ActionHomomorphism(K,D,OnPoints); N:=Kernel(f); Q:=Image(f);
 qsize:=Size(Q); nsize:=Size(N);
 if qsize=1 or nsize=1 or Gcd(qsize,nsize)=1 then return "yes"; fi;
 rest:=Difference([1..${n}],D);
 L:=Stabilizer(K,rest,OnTuples);
 if Size(L)=qsize and Size(Intersection(L,N))=1 then return "yes"; fi;
 # A cyclic quotient splits if a lift generates a cyclic section. An
 # appropriate power exists whenever the extra factor is coprime.
 if qsize<=1000 and IsCyclic(Q) then
   q:=First(Elements(Q),x->Order(x)=qsize);
   g:=PreImagesRepresentative(f,q); gs0:=GeneratorsOfGroup(N);
   tryG:=Concatenation([g],List(gs0,h->g*h),List(gs0,h->g*h^-1));
   for h in tryG do
     if Gcd(Order(h)/qsize,qsize)=1 then return "yes"; fi;
   od;
 fi;
 # Try a partial point stabilizer of the complementary set, always
 # preserving surjectivity. It is a certificate only if its kernel vanishes.
 L:=K;
 for p in rest do
   g:=Stabilizer(L,p);
   if Size(g)<Size(L) and Size(g)=qsize*Size(Intersection(g,N)) then L:=g; fi;
   if Size(L)=qsize and Size(Intersection(L,N))=1 then return "yes"; fi;
 od;
 # GAP's exact complement-class algorithm in its solvable-kernel/quotient
 # domain. Unsupported or interrupted calculations remain unknown.
 if IsSolvableGroup(N) or IsSolvableGroup(Q) then
   C:=ComplementClassesRepresentatives(K,N);
   if IsList(C) then
     if Length(C)=0 then return "no"; fi;
     if ForAny(C,L->IsSubgroup(K,L) and Size(L)=qsize and Size(Intersection(L,N))=1) then return "yes"; fi;
   fi;
 fi;
 return "unknown";
end;;
# The deletion orbits under the set stabilizer are enough: every proper
# subset lies in a one-point deletion, and coherence is hereditary.
EppaDecide:=function(D)
 local known,K,own,s,O,c,R,T,r,small,j;
 if Length(D)<=1 then return "yes"; fi;
 known:=EppaGet(D); if known<>fail then return known; fi;
 # Previously decided representatives are compared by exact set transport.
 # Restrict this optional lookup to short lists; failure only costs time.
 if Length(reps[Length(D)+1])<=100 then
   for r in reps[Length(D)+1] do
     if RepresentativeAction(G,D,r[1],OnSets)<>fail then
       EppaPut(D,r[2]); return r[2];
     fi;
   od;
 fi;
 # A cached bad pair/triple/quad inside D already proves noncoherence.
 if Length(D)>=5 then
   for j in [2..4] do
     if ForAny(Combinations(D,j),T->EppaGet(T)="no") then EppaPut(D,"no"); return "no"; fi;
   od;
 fi;
 K:=Stabilizer(G,D,OnSets);
 own:=EppaSplitRestriction(K,D); s:=own;
 if s<>"no" then
   for O in Orbits(K,D,OnPoints) do
     c:=EppaDecide(Difference(D,[O[1]]));
     if c="no" then s:="no"; break; fi;
     if c="unknown" then s:="unknown"; fi;
   od;
 fi;
 EppaPut(D,s);
 if s<>"unknown" then
   Add(reps[Length(D)+1],[D,s]);
   # Small orbit expansion makes repeated tests across profiles especially
   # cheap. It is bounded; its absence never changes any result.
   if Length(D)<=3 or (Length(D)<=4 and Size(G)/Size(K)<=8000) then
     for T in Orbit(G,D,OnSets) do EppaPut(T,s); od;
   fi;
 fi;
 return s;
end;;
sets:=${lists(ordered)};;
for i in [1..Length(sets)] do
 s:=EppaDecide(sets[i]);;
 Print("EPPA_RESULT ",i," ",s,"\\n");
od;
QUIT;
`;
  if(!ordered.length)return {results:new Map(),timeout:false,diagnostic:''};
  const p=spawnSync('gap',['-q','-b','-T'],{input,encoding:'utf8',timeout,maxBuffer:16*1024*1024});
  if(p.error&&p.error.code!=='ETIMEDOUT')throw p.error;
  const results=new Map();
  for(const line of (p.stdout??'').split('\n')){
    const m=line.match(/^EPPA_RESULT ([0-9]+) (yes|no|unknown)$/);
    if(!m)continue;
    const S=ordered[Number(m[1])-1];assert(S!==undefined&&!results.has(S));
    results.set(S,m[2]);
  }
  // Preserve results preceding a timeout or an unsupported GAP operation.
  const diagnostic=(p.stderr??'').slice(-4000);
  return {results,timeout:p.error?.code==='ETIMEDOUT',diagnostic,exit:p.status};
}
