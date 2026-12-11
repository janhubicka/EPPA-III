// A separate matrix distinguishes ordinary data, reverse dictionaries,
// sparse theorem annotations, obstacle orbits and coherent EPPA checks.
export function renderAuxiliaryCoverage(catalogue,analysis,extra,registry){
  const root=document.getElementById('coverageData');
  if(!root)return;
  const make=(tag,txt,cls)=>{const e=document.createElement(tag);if(txt!==undefined)e.textContent=txt;if(cls)e.className=cls;return e;};
  const orders=new Map([...catalogue.orders,...extra].map(x=>[x.order,x]));
  const analysed=new Set(analysis.orders.map(x=>x.order));
  const section=make('section',undefined,'panel lesson-section');section.id='auxiliaryCoverage';
  section.append(make('h2','Full catalogue and auxiliary index coverage'),
    make('p','Ordinary EPPA, reverse search, Theorem 1.2, obstacle analysis and coherent EPPA are separate computations. “Not published” does not mean a negative mathematical result.'));
  const scroll=make('div',undefined,'coverage-table-scroll');scroll.tabIndex=0;scroll.setAttribute('role','region');scroll.setAttribute('aria-label','Full catalogue auxiliary index coverage');
  const table=make('table',undefined,'coverage-table');table.id='auxiliaryCoverageTable';
  const head=make('thead'),tr=make('tr');
  for(const k of ['Order','Host graphs','Ordinary','Reverse index','Theorem 1.2','Obstacles','Coherence']){const th=make('th',k);th.scope='col';tr.append(th);}
  head.append(tr);table.append(head);
  const tbody=make('tbody'),max=Math.max(...orders.keys());
  let reverse=0,classified=0,obstacles=0,coherentHosts=0,coherentY=0,coherentN=0,coherentU=0;
  const fmt=n=>n.toLocaleString('en-US');
  for(let n=1;n<=max;n++){
    const o=orders.get(n),aux=registry?.orders[n]?.auxiliary,old=analysed.has(n);
    const rev=!!(o&&aux?.records===o.hosts&&aux.source_sha256===o.sha256);
    const cls=!!(o&&(old||(rev&&aux.classification?.complete===true)));
    const shared=rev?(aux.shared_profiles??aux.coherence_certificate):null;
    const obstacleComplete=!!(o&&(old||(rev&&aux.shared_profiles?.obstaclesComplete===true&&aux.shared_profiles.obstacleHosts===o.hosts&&aux.shared_profiles.records===o.hosts&&aux.shared_profiles.source_sha256===o.sha256)));
    if(shared){coherentHosts+=shared.coherenceHosts;coherentY+=shared.maximalYes;coherentN+=shared.maximalNo;coherentU+=shared.maximalUnknown;}
    if(rev)reverse+=o.hosts;if(cls)classified+=o.hosts;if(obstacleComplete)obstacles+=o.hosts;
    const row=make('tr');row.dataset.order=String(n);
    const th=make('th');th.scope='row';
    if(o){const a=make('a',String(n));a.href='index.html?min='+n+'&max='+n+'#catalogueSearch';th.append(a);}else th.textContent=String(n);
    row.append(th,make('td',o?fmt(o.hosts):'—','coverage-number'));
    const state=(label,yes)=>make('td',label,yes?'coverage-good':o?'coverage-gap':'muted');
    row.append(state(o?'Complete':'Not published',!!o),state(rev?'Complete':o?'Not published':'—',rev),
      state(cls?'Published':o?'Not published':'—',cls),state(obstacleComplete?(old?'Published':'Published (profiles)'):o?'Not published':'—',obstacleComplete),
      make('td',shared?(shared.coherenceComplete?(aux.coherence_certificate?'Complete (action certificate)':'Complete'):fmt(shared.coherenceHosts)+' / '+fmt(o.hosts)+' hosts complete')+(shared.maximalUnknown?' · '+fmt(shared.maximalUnknown)+' unresolved maximal orbits':''):o?'On demand / certificates':'—','small'));
    tbody.append(row);
  }
  table.append(tbody);scroll.append(table);section.append(scroll);
  const summary=make('p','Reverse coverage: '+fmt(reverse)+' hosts · theorem annotations: '+fmt(classified)+' hosts · full obstacle analysis: '+fmt(obstacles)+' hosts · full coherence profiles: '+fmt(coherentHosts)+' hosts. Published maximal orbits: '+fmt(coherentY)+' coherent, '+fmt(coherentN)+' noncoherent, '+fmt(coherentU)+' unknown. Unpublished orders remain on-demand.','lesson-note');
  summary.id='auxiliaryCoverageTotals';section.append(summary);
  const p=make('p',undefined,'small muted');
  const a=make('a','Auxiliary index manifest (JSON)');a.href='auxiliary/index.json';p.append(a);section.append(p);
  const prior=document.getElementById('ordinaryExtension');root.insertBefore(section,prior||root.children[1]||null);
}
