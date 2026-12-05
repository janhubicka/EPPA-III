import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import path from 'node:path';
const [site,converted,old,pages]=process.argv.slice(2);
assert(/^[0-9a-f]{40}$/.test(pages));
const root=path.join(site,'compact-catalogue'),read=async p=>JSON.parse(await fs.readFile(p,'utf8')),write=(p,x)=>fs.writeFile(p,JSON.stringify(x,null,2)+'\n');
const registry=await read(path.join(root,'index.json')),report=await read(path.join(root,'report.json'));
const meta=await read(path.join(site,'site-meta.json')),previous=await read(path.join(site,'orbital-migration-report.json'));
const changes=[];
async function bytes(p){const s=await fs.stat(p);if(s.isFile())return s.size;return (await Promise.all((await fs.readdir(p)).map(f=>bytes(path.join(p,f))))).reduce((a,b)=>a+b,0);}
await fs.mkdir(old,{recursive:true});
for(const [k,s] of Object.entries(registry.orders)){
  if(s.format==='orbital-v1'||s.format==='orbital-labelled-v2')continue;
  const n=Number(k),folder='order'+k.padStart(2,'0'),src=path.join(converted,folder),m=await read(path.join(src,'manifest.json')),dst=path.join(root,folder);
  const oldManifest=await read(path.join(dst,'manifest.json'));assert.equal(oldManifest.source_sha256,s.source_sha256);
  assert.equal(m.source_sha256,s.source_sha256);assert.equal(m.records,s.records);assert.equal(m.order,n);
  const semantic=m.schema==='eppa-orbital-recipes-v1';
  let audit;
  if(semantic){
    audit=await read(path.join(converted,'audit'+n+'.json'));
    assert(audit.order===n&&audit.graphs===s.records&&audit.source===s.source_sha256&&audit.allFiveIndexBytesEqual&&audit.allSourceOrdinalsUnique&&audit.verifiedBothOrientations);
    assert(m.source_commit===s.source_commit&&m.scope==='complete-semantic'&&s.scope==='ordinary-eppa-complete');
  }else{
    audit=await read(path.join(src,'labelled-report.json'));
    assert(audit.order===n&&audit.graphs===s.records&&audit.source_sha256===s.source_sha256&&audit.exactRows&&audit.exactAnnotations&&audit.allFiveIndexBytesEqual);
    assert(m.orbitalLabels?.schema==='eppa-labelled-orbits-v1'&&m.schema===oldManifest.schema);
  }
  const before=await bytes(dst),after=await bytes(src);
  if(semantic)assert(after<before/5,'Semantic archive failed size gate');
  await fs.rename(dst,path.join(old,folder));await fs.cp(src,dst,{recursive:true,errorOnExist:true,force:false});
  if(semantic){
    const {packedManifest,...rest}=s;registry.orders[n]={...rest,format:'orbital-v1',legacyPages:pages,...(packedManifest?{legacyPackedManifest:packedManifest}:{})};
    meta.orbital_orders=[...new Set([...meta.orbital_orders,n])].sort((a,b)=>a-b);
  }else registry.orders[n]={...s,format:'orbital-labelled-v2'};
  const ix=report.orders.findIndex(x=>x.order===n);assert(ix>=0);
  report.orders[ix]={...report.orders[ix],format:registry.orders[n].format,archiveBytes:after,previousArchiveBytes:before};
  changes.push({order:n,format:registry.orders[n].format,before,after,graphs:m.records,audit});
}
assert(Object.values(registry.orders).every(s=>['orbital-v1','orbital-labelled-v2'].includes(s.format)));
meta.whole_orbital_commit=process.env.GITHUB_SHA;meta.orbital_labelled_orders=Object.values(registry.orders).filter(s=>s.format==='orbital-labelled-v2').map(s=>s.order);
await write(path.join(root,'index.json'),registry);await write(path.join(root,'report.json'),report);await write(path.join(site,'site-meta.json'),meta);
// The preceding site already contains the verified semantic decoder. Only
// introduce the labelled decoder and register that format, keeping UI intact.
await fs.copyFile('webapp/orbital-labelled.mjs',path.join(site,'orbital-labelled.mjs'));
let reader=await fs.readFile('webapp/compact-catalogue-reader.mjs','utf8');
reader=reader.replace("./compact-pairs.mjs'","./compact-pairs.mjs?v=mixed-2'").replace("./orbital-labelled.mjs'","./orbital-labelled.mjs?v=whole-1'");
await fs.writeFile(path.join(site,'compact-catalogue-reader.mjs'),reader);
const browse=path.join(site,'compact-browse.mjs');
let b=await fs.readFile(browse,'utf8');
assert(b.includes("(!s.format||(s.format==='orbital-v1'"));
b=b.replace("(!s.format||(s.format==='orbital-v1'","(!s.format||s.format==='orbital-labelled-v2'||(s.format==='orbital-v1'").replace(/compact-catalogue-reader\.mjs(?:\?v=[^'"]+)?/g,'compact-catalogue-reader.mjs?v=whole-1');
await fs.writeFile(browse,b);
for(const name of ['index.html','app.mjs','worker.mjs']){
  const p=path.join(site,name),s=await fs.readFile(p,'utf8');await fs.writeFile(p,s.replace(/orbital-mixed-2|orbital-archive-1/g,'orbital-whole-1'));
}
const total=await bytes(site),summary={schema:'eppa-whole-orbital-publication-v1',previousPages:pages,records:Object.values(registry.orders).reduce((t,s)=>t+s.records,0),orders:Object.keys(registry.orders).length,oldArchiveBytes:changes.reduce((t,x)=>t+x.before,0),newArchiveBytes:changes.reduce((t,x)=>t+x.after,0),changes,siteBytes:total};
assert(total<800_000_000);
await write(path.join(site,'whole-orbital-report.json'),summary);console.log('WHOLE_ORBITAL_STAGED',JSON.stringify({records:summary.records,orders:summary.orders,oldArchiveBytes:summary.oldArchiveBytes,newArchiveBytes:summary.newArchiveBytes,siteBytes:total}));
