import assert from 'node:assert/strict';
import {matchInduced} from './auxiliary-query.mjs';
import {budget,Limit,encode} from './core.mjs';
// Exhaustive check against independent subset enumeration on every graph
// of order at most five, for all clique/independent-set query sizes.
let checks=0;
for(let n=1;n<=5;n++){
  const pairs=[];for(let j=1;j<n;j++)for(let i=0;i<j;i++)pairs.push([i,j]);
  for(let m=0;m<2**pairs.length;m++){
    const A=Array.from({length:n},()=>Array(n).fill(false));
    pairs.forEach(([i,j],t)=>A[i][j]=A[j][i]=!!(m&(1<<t)));
    for(const edge of [false,true])for(let k=1;k<=n+1;k++){
      const Q=Array.from({length:k},(_,i)=>Array.from({length:k},(_,j)=>i!==j&&edge));
      let yes=false;
      for(let S=1;S<(1<<n);S++){
        const v=Array.from({length:n},(_,i)=>i).filter(i=>S&(1<<i));
        if(v.length===k&&v.every(i=>v.every(j=>i===j||A[i][j]===edge))){yes=true;break;}
      }
      const p=matchInduced(Q,A,budget(1000,1000000));
      assert.equal(!!p,yes,JSON.stringify({n,m,k,edge}));
      if(p){assert.equal(new Set(p).size,k);assert(p.every(i=>i>=0&&i<n));assert(p.every(i=>p.every(j=>i===j||A[i][j]===edge)));}
      checks++;
    }
  }
}
const A=Array.from({length:42},(_,i)=>Array.from({length:42},(_,j)=>i!==j&&Math.floor(i/3)!==Math.floor(j/3)));
const Q=Array.from({length:21},(_,i)=>Array.from({length:21},(_,j)=>i!==j));
assert.equal(matchInduced(Q,A,budget(1000,100000)),null,'14-partite graph cannot contain a 21-clique');
assert.throws(()=>matchInduced(Q,A,budget(1000,0)),Limit);
console.log('HOMOGENEOUS_REVERSE_QUERY_EXHAUSTIVE_VERIFIED',checks);
