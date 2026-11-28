// Presentation only: observe the application's existing loading/status elements.
const byId = id => document.getElementById(id);
const mascot = byId('rehorekSearchMascot');
if (mascot) {
  const nodes = ['coverage', 'searchProgressBox', 'stop', 'detail', 'hostFacts',
    'rankingStatus', 'ordinary', 'coherence', 'obstaclesPanel', 'obstaclesStatus'];
  const text = id => byId(id)?.textContent.trim() || '';
  const update = () => {
    const initial = text('coverage').startsWith('Loading coverage');
    const search = byId('searchProgressBox')?.getAttribute('aria-busy') === 'true' ||
      byId('stop')?.disabled === false;
    const detail = byId('detail');
    const inspecting = detail && !detail.hidden && (
      text('hostFacts').startsWith('Loading ') ||
      /^(Expanding ambient automorphism orbits|Ranking drawings)/.test(text('rankingStatus')) ||
      byId('ordinary')?.classList.contains('checking') ||
      byId('coherence')?.classList.contains('checking') ||
      (byId('obstaclesPanel')?.open && text('obstaclesStatus').startsWith('Loading ')));
    const working = String(Boolean(initial || search || inspecting));
    if (mascot.dataset.working !== working) mascot.dataset.working = working;
  };
  const observer = new MutationObserver(update);
  for (const id of nodes) {
    const node = byId(id);
    if (node) observer.observe(node, {attributes:true, attributeFilter:['aria-busy','hidden','class','disabled','open'], childList:true, characterData:true, subtree:id !== 'detail' && id !== 'obstaclesPanel'});
  }
  update();
}
