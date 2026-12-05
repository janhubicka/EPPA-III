// Stage on a disposable copy of gh-pages. Original blobs remain in the
// immutable predecessor commit and in the paired-data branch.
import fs from 'node:fs/promises';
import assert from 'node:assert/strict';
import path from 'node:path';
const [site,result,audits,old,pages]=process.argv.slice(2),orders=[32,34,36,38,39];
assert(/^[0-9a-f]{40}$/.test(pages));
const read=async p=>JSON.parse(await fs.readFile(p,'utf8')),write=(p,x)=>fs.writeFile(p,JSON.stringify(x,null,2)+'\n');
const root=path.join(site,'compact-catalogue'),registry=await read(path.join(root,'index.json')),report=await read(path.join(root,'report.json')),ext=await read(path.join(site,'large-ordinary.json'));
async function bytes(p){const s=await fs.stat(p);if(s.isFile())return s.size;return (await Promise.all((await fs.readdir(p)).map(f=>bytes(path.join(p,f))))).reduce((a,b)=>a+b,0);}
let before=0,after=0,graphs=0;const all=[];
await fs.mkdir(old,{recursive:true});
for(const n of orders){const a=await read(path.join(audits,'audit'+n+'.json')),folder='order'+n,src=path.join(result,'full'+n),m=await read(path.join(src,'manifest.json')),o=registry.orders[n],e=ext.orders.find(x=>x.order===n);
  assert(o&&e&&a.order===n&&a.graphs===o.records&&a.graphs===m.records&&a.graphs===e.hosts&&a.source===o.source_sha256&&a.source===m.source_sha256&&a.source===e.sha256&&a.allFiveIndexBytesEqual&&a.allSourceOrdinalsUnique&&a.verifiedBothOrientations);
  assert(m.scope==='complete-semantic'&&m.source_commit===o.source_commit&&o.scope==='ordinary-eppa-complete');
  const dst=path.join(root,folder),oldBytes=await bytes(dst),newBytes=await bytes(src);assert(newBytes<oldBytes/5,'Archive is not a useful size reduction');
  before+=oldBytes;after+=newBytes;graphs+=m.records;
  await fs.rename(dst,path.join(old,folder));await fs.cp(src,dst,{recursive:true,errorOnExist:true,force:false});
  const {packedManifest,...rest}=o;registry.orders[n]={...rest,format:'orbital-v1',legacyPages:pages,...(packedManifest?{legacyPackedManifest:packedManifest}:{})};
  const ix=report.orders.findIndex(x=>x.order===n);assert(ix>=0);
  report.orders[ix]={...report.orders[ix],format:'orbital-v1',graphs:m.records,archiveBytes:newBytes,previousArchiveBytes:oldBytes};
  all.push({...a,previousArchiveBytes:oldBytes,archiveBytes:newBytes});
}
await write(path.join(root,'index.json'),registry);await write(path.join(root,'report.json'),report);
const modules=['compact-browse.mjs','worker.mjs','orbital-compact-adapter.mjs','orbital-reader.mjs','orbital-recipes.mjs','orbital-lookup.mjs','orbital-wasm-backend.mjs'];
for(const f of modules)await fs.copyFile(path.join('webapp',f),path.join(site,f));
for(const f of ['orbital-nauty.mjs','orbital-nauty.wasm'])await fs.copyFile(path.join('wasm',f),path.join(site,f));
// Version only the two entrypoints; presentation and rendering stay unchanged.
const index=path.join(site,'index.html'),app=path.join(site,'app.mjs'),worker=path.join(site,'worker.mjs');
let html=await fs.readFile(index,'utf8');assert(/app\.mjs\?v=[^"']+/.test(html));await fs.writeFile(index,html.replace(/app\.mjs\?v=[^"']+/, 'app.mjs?v=orbital-archive-1'));
let source=await fs.readFile(app,'utf8');source=source.replace("'./compact-browse.mjs'","'./compact-browse.mjs?v=orbital-archive-1'").replace(/worker\.mjs\?v=[^']+/, 'worker.mjs?v=orbital-archive-1');await fs.writeFile(app,source);
source=await fs.readFile(worker,'utf8');await fs.writeFile(worker,source.replace("'./compact-browse.mjs'","'./compact-browse.mjs?v=orbital-archive-1'"));
const meta=await read(path.join(site,'site-meta.json'));meta.orbital_commit=process.env.GITHUB_SHA;meta.orbital_previous_pages=pages;meta.orbital_orders=orders;await write(path.join(site,'site-meta.json'),meta);
const total=await bytes(site);assert(total<800_000_000,'Publication size gate');
const summary={schema:'eppa-orbital-publication-audit-v1',previousPages:pages,graphs,oldArchiveBytes:before,newArchiveBytes:after,siteBytes:total,orders:all};
await write(path.join(site,'orbital-migration-report.json'),summary);console.log('STAGED_ORBITAL_SITE',JSON.stringify(summary));
