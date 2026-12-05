// Load a locally built Emscripten module from the experimental site.
// The archive builder and this backend must use compatible nauty builds;
// full-order browser lookup tests verify the shared canonical coordinates.
import {decode} from './core.mjs';
export async function wasmBackend(createModule){
  const mod=await createModule();
  function call(name,types,args){
    const address=mod.ccall(name,'number',types,args);
    if(!address)throw Error('WebAssembly nauty calculation failed');
    return JSON.parse(mod.UTF8ToString(address));
  }
  return {
    generators(code){const A=decode(code),n=A.length;let bits='';for(let j=1;j<n;j++)for(let i=0;i<j;i++)bits+=Number(A[i][j]);
      return call('eppa_orbital_generators',['number','string'],[n,bits]);},
    canonicalize(n,r,key){return call('eppa_orbital_canonicalize',['number','number','string'],[n,r,key]);}
  };
}
