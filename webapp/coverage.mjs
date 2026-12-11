import {coverageModel,fullCoverageModel,coverageCSV,isDigest,isRevision} from './coverage-model.mjs?v=full-range-1';
import {loadOrdinaryExtension,loadCompactRegistry} from './compact-browse.mjs?v=auxiliary-1';
import {renderAuxiliaryCoverage} from './coverage-auxiliary.mjs?v=full-range-1';
const $=id=>document.getElementById(id),fmt=n=>n.toLocaleString('en-US');
const repo='https://github.com/janhubicka/EPPA-III';
const orderHref=n=>'index.html?min='+n+'&max='+n+'#catalogueSearch';
function el(tag,text,cls){const e=document.createElement(tag);if(text!==undefined)e.textContent=text;if(cls)e.className=cls;return e;}
function link(text,href){const e=el('a',text);e.href=href;return e;}
async function json(path,optional=false){
  const response=await fetch(path,{cache:'no-cache'});
  if(optional&&response.status===404)return null;
  if(!response.ok)throw Error('Cannot read '+path+' ('+response.status+').');
  return response.json();
}
function definition(list,label,value){
  const dt=el('dt',label),dd=el('dd');
  dd.append(value instanceof Node?value:document.createTextNode(value));
  list.append(dt,dd);return dd;
}
function revision(list,label,sha){
  if(!isRevision(sha)){definition(list,label,'Not recorded');return;}
  const a=link(sha,repo+'/commit/'+sha);a.className='coverage-hash';
  definition(list,label,a);
}
try{
  const [catalogue,analysis,meta,storage]=await Promise.all([
    json('catalogue/index.json'),json('analysis/index.json'),json('site-meta.json'),json('site-storage.json',true)
  ]);
  const legacy=coverageModel(catalogue,analysis);
  let model=fullCoverageModel(legacy,[],null),extra=[],registry=null,extensionError=null;
  try{
    const additional=await loadOrdinaryExtension(location.href,catalogue);
    const reg=await loadCompactRegistry(location.href,{...catalogue,orders:[...catalogue.orders,...additional]});
    model=fullCoverageModel(legacy,additional,reg);
    extra=additional;registry=reg;
  }catch(e){extensionError=e.message;}
  const t=model.totals;
  $('graphTotal').textContent=fmt(t.graphs);
  $('bothTotal').textContent=fmt(t.both);
  $('completePrefix').textContent=model.prefix?'1–'+model.prefix:'None';
  $('obstacleTotal').textContent=fmt(t.obstacles);
  $('strictTotal').textContent=fmt(t.strict);
  $('sensitiveTotal').textContent=fmt(t.sensitive);
  $('gapNote').textContent=(model.gaps.length?'Ordinary census not published within orders 1–'+model.largest+': '+model.gaps.join(', ')+'. ':'Every ordinary census order from 1 to '+model.largest+' is complete. ')+'Complete obstacle analysis is published for '+model.analysed.length+' of '+model.published.length+' published orders; missing obstacle counts are shown as —, not zero.';
  $('publishedSummary').textContent=model.published.length+' ordinary census orders · largest '+model.largest;
  $('orderTableTitle').textContent='Counts by order (analysis coverage)';
  $('obstacleScope').textContent='Complete obstacle analysis: '+model.analysed.length+' orders.';
  for(const r of model.rows){
    const complete=r.graphs!==undefined;
    const tile=complete?link(String(r.order),orderHref(r.order)):el('span',String(r.order),'unpublished');
    tile.className='coverage-order '+(complete?'published':'unpublished');
    tile.setAttribute('aria-label','Order '+r.order+': '+(complete?fmt(r.graphs)+' graphs, browse':'not published'));
    tile.title=complete?fmt(r.graphs)+' graphs H':'Not published';
    $('orderTiles').append(tile);
    const tr=el('tr');tr.dataset.order=String(r.order);tr.dataset.status=complete?r.status:'unpublished';
    const th=el('th');th.scope='row';
    th.append(complete?link(String(r.order),orderHref(r.order)):document.createTextNode(String(r.order)));
    tr.append(th,el('td',complete?(r.status==='complete'?'Complete':'Ordinary complete'):'Not published',complete?'coverage-good':'coverage-gap'));
    for(const k of ['graphs','both','obstacles','strict','sensitive'])tr.append(el('td',r[k]!==undefined?fmt(r[k]):'—','coverage-number'));
    $('coverageRows').append(tr);
  }
  const total=el('tr'),totalLabel=el('th','Published totals (available data)');totalLabel.colSpan=2;totalLabel.scope='row';
  total.append(totalLabel);
  for(const k of ['graphs','both','obstacles','strict','sensitive'])total.append(el('td',fmt(t[k]),'coverage-number'));
  $('coverageTotals').append(total);
  const revisions=$('revisionList');
  revision(revisions,'Original source revision (catalogue manifest)',catalogue.source_commit);
  revision(revisions,'Catalogue base revision (site metadata)',meta.catalogue_commit);
  revision(revisions,'Latest expansion input revision',catalogue.expansion_data_commit??meta.expansion_commit);
  revision(revisions,'Classifier / data-build revision',meta.classifier_commit);
  revision(revisions,'Presentation-only build revision',meta.presentation_commit);
  if(storage){
    if(storage.schema!=='eppa-site-gzip-v1'||storage.codec!=='gzip'||!isDigest(storage.checksums_sha256)||!Number.isSafeInteger(storage.payload_files)||storage.payload_files<1||!Number.isSafeInteger(storage.before_bytes)||!Number.isSafeInteger(storage.after_bytes)||storage.before_bytes<=0||storage.after_bytes<=0||storage.after_bytes>storage.before_bytes)throw Error('Invalid storage manifest.');
    definition(revisions,'Storage checksum index SHA-256',el('code',storage.checksums_sha256,'coverage-hash'));
    $('storageNote').textContent='Lossless gzip storage: '+fmt(storage.payload_files)+' checksummed payload files. At the recorded packing step the site occupied '+(storage.before_bytes/1e6).toFixed(1)+' MB before packing and '+(storage.after_bytes/1e6).toFixed(1)+' MB after packing (decimal MB). These are build-time sizes, not current transfer sizes. Large-order files can be reconstructed byte-for-byte.';
    $('storageLink').hidden=$('checksumsLink').hidden=false;
  }else $('storageNote').textContent='This snapshot has no gzip storage manifest. The per-order original catalogue hashes remain available.';
  for(const r of model.published){
    const dd=definition($('digestList'),'Order '+r.order,el('code',r.sha256,'coverage-hash'));
    if(r.expansion){dd.append(el('br'),el('span','Expansion input: ','small muted'),link(r.expansion,repo+'/commit/'+r.expansion));}
  }
  if(analysis.method==='dual-maxima')$('obstacleMethod').textContent='The published obstacle index uses the exact dual of the verified maximal EPPA selections: take their downward closure and identify the minimal excluded selections up to automorphisms of H. A strict obstacle has no isomorphic successful selection in H. The native obstacle search is an independent audit, not a requirement for every presentation-only update.';
  else if(typeof analysis.method==='string')$('obstacleMethod').textContent='Obstacle computation method recorded in the analysis manifest: '+analysis.method+'.';
  if(isDigest(analysis.solver_sha256))definition(revisions,'Obstacle solver SHA-256',el('code',analysis.solver_sha256,'coverage-hash'));
  $('downloadCoverage').onclick=()=>{
    const url=URL.createObjectURL(new Blob([coverageCSV(model)],{type:'text/csv;charset=utf-8'}));
    const a=link('',url);a.download='eppa-census-coverage.csv';document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(url),1000);
  };
  $('coverageData').hidden=false;
  if(extensionError){
    $('coverageStatus').textContent='Showing the validated legacy analysis only. Ordinary extension unavailable: '+extensionError;
  }else{
    renderAuxiliaryCoverage(catalogue,analysis,extra,registry);
    if(extra.length){
      $('ordinaryExtension').hidden=false;
      for(const o of extra){
        const li=el('li');li.append(link('Order '+o.order,orderHref(o.order)),document.createTextNode(' — '+fmt(o.hosts)+' complete graph records; '+fmt(o.both_connected)+' connected and co-connected. '),link('Verified source checkpoint',repo+'/commit/'+o.source_commit),document.createTextNode(' (original checkpoint '+o.source_commit.slice(0,12)+')'));$('ordinaryOrders').append(li);
      }
    }
    $('coverageStatus').textContent='Published manifests agree on order coverage and record counts.';
  }
}catch(e){
  $('coverageData').hidden=true;
  $('coverageStatus').className='coverage-gap';
  $('coverageStatus').textContent='Coverage summary unavailable: '+e.message+' Consult the original manifests below.';
}
