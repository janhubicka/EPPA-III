// Node adapter for the same nauty programs used by the archive builder.
import {spawnSync} from 'node:child_process';
function call(binary,input){
  const r=spawnSync(binary,[],{input:input+'\n',encoding:'utf8',timeout:30000,maxBuffer:2**20});
  if(r.error)throw r.error;
  if(r.status!==0)throw Error(r.stderr||'Native graph index failed');
  return JSON.parse(r.stdout);
}
export function nativeBackend(graphIndex,actionIndex){
  return {generators:code=>call(graphIndex,code).generators,
    canonicalize:(n,r,key)=>call(actionIndex,`${n} ${r} ${key}`)};
}
