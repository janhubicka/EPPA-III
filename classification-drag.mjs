import {mountGraphDrag} from './graph-drag.mjs?v=1';
for(const figure of document.querySelectorAll('.gallery-figure')){
  const svg=figure.querySelector('.gallery-canvas svg'),reset=figure.querySelector('.graph-reset');
  if(!svg||!reset)continue;
  const drag=mountGraphDrag(svg);
  reset.hidden=false;
  reset.addEventListener('click',()=>drag.reset());
}
