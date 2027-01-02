// Complement-group record layout for orbital archives.  Version 1 archives
// had exactly two records per group; odd orders may also contain a single
// self-complementary canonical record.  Keep this mapping independent of the
// recipe codec so both the builder and browser reader can share it.
export function encodeGroupKinds(sizes){
  if(!Array.isArray(sizes)||!sizes.length||sizes.some(n=>n!==1&&n!==2))throw Error('Invalid complement-group sizes');
  const out=new Uint8Array(Math.ceil(sizes.length/8));
  sizes.forEach((n,i)=>{if(n===1)out[i>>3]|=1<<(i&7);});
  return out;
}

export function decodeGroupLayout(bytes,groups,records){
  if(!(bytes instanceof Uint8Array)||!Number.isSafeInteger(groups)||groups<1||
     !Number.isSafeInteger(records)||records<groups||records>2*groups||
     bytes.length!==Math.ceil(groups/8))throw Error('Invalid complement-group layout');
  if(groups%8&&bytes.at(-1)>>(groups%8))throw Error('Nonzero complement-group padding');
  const first=new Uint32Array(groups+1);let singletons=0;
  for(let i=0;i<groups;i++){
    const singleton=Boolean(bytes[i>>3]&(1<<(i&7)));singletons+=Number(singleton);
    first[i+1]=first[i]+(singleton?1:2);
  }
  if(first[groups]!==records||singletons!==2*groups-records)throw Error('Complement-group record count mismatch');
  const size=group=>{if(!Number.isInteger(group)||group<0||group>=groups)throw Error('Invalid complement group');return first[group+1]-first[group];};
  const recordId=(group,complement=false)=>{
    const n=size(group);if(typeof complement!=='boolean')throw Error('Invalid complement orientation');
    return n===1?(complement?null:first[group]):first[group]+Number(complement);
  };
  const locate=id=>{
    if(!Number.isInteger(id)||id<0||id>=records)throw Error('Invalid orbital record');
    let lo=0,hi=groups;
    while(lo<hi){const m=(lo+hi)>>>1;if(first[m+1]<=id)lo=m+1;else hi=m;}
    return {group:lo,orientation:id-first[lo],singleton:first[lo+1]-first[lo]===1};
  };
  return {groups,records,singletons,first,size,recordId,locate};
}

