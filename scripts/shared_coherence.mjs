// Shared restriction-splitting checks. GAP is a bounded exact backend,
// not a heuristic negative test. Unsupported or timed-out cases are unknown.
import {spawnSync} from 'node:child_process';
import {fromMask,mask,imageMask,count,budget,Limit,splits,familyCoherence,fullGroup} from '../webapp/core.mjs';
const require=(ok,msg)=>{if(!ok)throw Error(msg);};
function cluster(A,comp=false){
  const edge=(i,j)=>i!==j&&A[i][j]!==comp;
  for(let v=0;v<A.length;v++)for(let i=0;i<A.length;i++)if(edge(v,i))
    for(let j=i+1;j<A.length;j++)if(edge(v,j)&&!edge(i,j))return false;
  return true;
}
export function gapRestrictions(a,ss,timeout=12000){
  if(!ss.length)return new Map();
  const gen=JSON.stringify(a.gs.map(g=>g.map(v=>v+1)));
  const sets=JSON.stringify(ss.map(S=>fromMask(S,a.n).map(v=>v+1)));
  const input=`
G:=Group(List(${gen},PermList));;
sets:=${sets};;
for i in [1..Length(sets)] do
 D:=sets[i];;
 K:=Stabilizer(G,D,OnSets);;
 f:=ActionHomomorphism(K,D,OnPoints);;
 N:=Kernel(f);; Q:=Image(f);;
 status:="unknown";;
 if Size(N)=1 or Size(Q)=1 then
   status:="yes";
 else
   L:=Stabilizer(K,Difference([1..${a.n}],D),OnTuples);;
   if Size(L)=Size(Q) and Size(Intersection(L,N))=1 then
     status:="yes";
   elif IsSolvableGroup(N) or IsSolvableGroup(Q) then
     C:=ComplementClassesRepresentatives(K,N);;
     if IsList(C) then
       if Length(C)=0 then status:="no";
       else
         L:=C[1];;
         if IsSubgroup(K,L) and Size(L)=Size(Q) and Size(Intersection(L,N))=1 then
           status:="yes";
         fi;
       fi;
     fi;
   fi;
 fi;
 Print("RESULT ",i," ",status,"\\n");
od;
QUIT;
`;
  const p=spawnSync('gap',['-q','-b','-T'],{input,encoding:'utf8',timeout,maxBuffer:2*1024*1024});
  if(p.error&&p.error.code!=='ETIMEDOUT')throw p.error;
  const out=new Map();
  for(const line of (p.stdout||'').split('\n')){
    const m=line.match(/^RESULT ([0-9]+) (yes|no|unknown)$/);
    if(!m)continue;
    const i=Number(m[1])-1;require(i>=0&&i<ss.length&&!out.has(ss[i]),'Invalid GAP restriction result');
    out.set(ss[i],m[2]);
  }
  return out;
}
export function sharedCoherence(a,A,profile,cache,{gap=true,gapTimeout=12000,maxGapSets=256}={}){
  const ps=profile.positive,parents=profile.deletionParents;
  require(ps.length===parents.length,'Missing orbit deletion DAG');
  const cert=cluster(A)||cluster(A,true);
  const result=Array(ps.length).fill('unknown'),methods=Array(ps.length).fill('unknown');
  const pending=[];
  // Full groups of small actions are already explicitly closed. For
  // larger actions, ask GAP for stabilizer restrictions without enumerating
  // the ambient permutation group.
  for(const S of ps){
    if(cache.has(S))continue;
    if(count(S)<=1||S===(1n<<BigInt(a.n))-1n){cache.set(S,{status:'yes',method:'trivial-restriction'});continue;}
    if(a.mode===0){require(count(S)<=2,'Regular action contains a large positive set');cache.set(S,{status:'yes',method:'regular-involution'});continue;}
    if(cert||familyCoherence(A,fromMask(S,a.n))){
      // A family certificate for the entire selection implies its own
      // restriction splits. The action and marked set determine splitting.
      cache.set(S,{status:'yes',method:'structural-section'});continue;
    }
    if(a.all){
      const D=fromMask(S,a.n),K=a.all.filter(g=>imageMask(S,g)===S);
      try{const x=splits(K,D,a.n,budget(150,2000000));cache.set(S,{status:x.yes?'yes':'no',method:'exact-small-group'});continue;}
      catch(e){if(!(e instanceof Limit))throw e;}
    }
    pending.push(S);
  }
  if(gap&&pending.length){
    for(let i=0;i<Math.min(pending.length,maxGapSets);i+=64){
      const batch=pending.slice(i,Math.min(i+64,maxGapSets)),out=gapRestrictions(a,batch,gapTimeout);
      for(const S of batch){const status=out.get(S);if(status&&status!=='unknown')cache.set(S,{status,method:'exact-GAP-complement'});}
    }
  }
  for(const [i,S] of ps.entries()){
    require(parents[i].every(j=>j<i),'Deletion DAG not in increasing size order');
    const r=cache.get(S),p=parents[i].map(j=>result[j]);
    if(r?.status==='no'||p.includes('no')){result[i]='no';methods[i]=r?.status==='no'?r.method:'hereditary-nonsplitting';}
    else if(r?.status==='yes'&&p.every(x=>x==='yes')){result[i]='yes';methods[i]=r.method;}
    else if(cert||familyCoherence(A,fromMask(S,a.n))){result[i]='yes';methods[i]='structural-section';}
  }
  return {status:result,method:methods,pending:pending.length};
}
