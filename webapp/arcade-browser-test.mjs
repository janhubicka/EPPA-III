import assert from 'node:assert/strict';
import {chromium} from 'playwright';
import fs from 'node:fs/promises';
const root='http://127.0.0.1:8765/';
const browser=await chromium.launch({headless:true,args:['--autoplay-policy=no-user-gesture-required']});
const page=await browser.newPage({viewport:{width:1180,height:960}}),errors=[],requests=[];
page.on('pageerror',e=>errors.push(e.message));
page.on('request',r=>requests.push(new URL(r.url()).pathname));
try{
  // Exercise the secret entrance on the actual catalogue page without
  // initiating a large all-order search.
  await page.goto(root+'?min=6&max=6');
  const egg=page.locator('#arcadeEgg');assert.equal(await egg.getAttribute('href'),'arcade.html');
  requests.length=0;await egg.click();await page.waitForURL('**/arcade.html');
  await page.locator('#practice').waitFor();
  await page.evaluate(()=>localStorage.setItem('eppa-sofia-arcade-best-v1','1234'));
  await page.reload();await page.locator('#practice').waitFor();
  assert.equal(await page.locator('#best').innerText(),'001234');
  await page.locator('#practice').click();
  const canvas=page.locator('#game');
  await page.waitForFunction(()=>document.querySelector('#game').dataset.phase==='playing');
  assert.equal(await canvas.getAttribute('data-mode'),'practice');
  await page.waitForFunction(()=>document.querySelector('#sound').getAttribute('aria-pressed')==='true');
  await page.locator('#sound').click();assert.equal(await page.locator('#sound').getAttribute('aria-pressed'),'false');
  await canvas.focus();
  async function move(key,axis,test,timeout=5000){
    await page.keyboard.down(key);
    try{await page.waitForFunction(({axis,test})=>{
      const v=Number(document.querySelector('#game').dataset[axis]);return test[0]==='lt'?v<test[1]:v>test[1];
    },{axis,test},{timeout});}finally{await page.keyboard.up(key);}
  }
  await move('ArrowLeft','x',['lt',58]);
  await move('ArrowUp','y',['lt',65]);
  await page.keyboard.press('e');
  await page.waitForFunction(()=>document.querySelector('#dbwState').textContent.startsWith('awake'));
  assert(Number(await page.locator('#score').innerText())>=75);
  await move('ArrowRight','x',['gt',400],6000);
  await page.keyboard.down('Space');
  try{await page.waitForFunction(()=>document.querySelector('#rehState').textContent.startsWith('napping'),{},{timeout:5000});}finally{await page.keyboard.up('Space');}
  const playing=await canvas.evaluate(e=>e.toDataURL());assert(playing.length>10000);
  await page.keyboard.press('p');await page.waitForFunction(()=>document.querySelector('#game').dataset.phase==='paused');
  const position=await canvas.getAttribute('data-x');await page.keyboard.down('ArrowLeft');await page.waitForTimeout(200);await page.keyboard.up('ArrowLeft');
  assert.equal(await canvas.getAttribute('data-x'),position,'paused game moved');
  await page.keyboard.press('Escape');await page.waitForFunction(()=>document.querySelector('#game').dataset.phase==='playing');
  await page.keyboard.press('Shift');await page.waitForFunction(()=>document.querySelector('#dashState').textContent!=='ready');
  assert.equal(await page.locator('#hearts').getAttribute('aria-label'),'5 of 5 hearts');
  assert.equal(await page.evaluate(()=>localStorage.getItem('eppa-sofia-arcade-best-v1')),'1234','practice must not overwrite normal high score');
  // Captured game view shows the actual sprites, readable HUD and active scene.
  await fs.mkdir('arcade-test-output',{recursive:true});await page.screenshot({path:'arcade-test-output/desktop.png',fullPage:true});
  assert(!requests.some(p=>/\/(?:catalogue|analysis|compact-catalogue|cases|browser-catalogue)\//.test(p)), 'arcade downloaded census data');
  assert.deepEqual(errors,[]);
  // Responsive mobile and multi-pointer-compatible touch buttons.
  const mobile=await browser.newPage({viewport:{width:390,height:844},hasTouch:true,isMobile:true});
  const mobileErrors=[];mobile.on('pageerror',e=>mobileErrors.push(e.message));
  await mobile.goto(root+'arcade.html');await mobile.locator('#practice').tap();
  await mobile.waitForFunction(()=>document.querySelector('#game').dataset.phase==='playing');
  assert(await mobile.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth),'mobile horizontal overflow');
  const x0=Number(await mobile.locator('#game').getAttribute('data-x'));
  const button=mobile.locator('[data-hold="left"]');const box=await button.boundingBox();
  assert(box&&box.width>20);
  // Real pointer events rather than synthetic model calls.
  await mobile.mouse.move(box.x+box.width/2,box.y+box.height/2);await mobile.mouse.down();
  await mobile.waitForFunction(x=>Number(document.querySelector('#game').dataset.x)<x-12,x0,{timeout:3000});
  await mobile.mouse.up();
  await mobile.locator('#pause').tap();await mobile.waitForFunction(()=>document.querySelector('#game').dataset.phase==='paused');
  await mobile.screenshot({path:'arcade-test-output/mobile.png',fullPage:true});
  assert.deepEqual(mobileErrors,[]);
  await mobile.close();
  console.log('ARCADE_CHROMIUM: secret entrance, local best, actual canvas, synthesized audio toggle, keyboard wake/bonk/dash, pause, practice isolation, mobile controls, no census fetches passed');
}finally{await browser.close();}
