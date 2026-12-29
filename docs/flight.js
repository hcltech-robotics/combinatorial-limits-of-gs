// A short silent 3D approach, followed by the manipulable research figure.
// Failure to play always leaves all seven calibrated stills and their labels.
(()=>{
'use strict';
const $=id=>document.getElementById(id),root=document.documentElement;
const stage=document.querySelector('.flightStage'),panel=$('comparison'),film=$('flight');
const views=Array.from(stage.querySelectorAll('.plate'));
const wings=stage.querySelector('.wings');
const toggle=$('replay'),reset=$('specimenReset'),slider=$('specimenOpacity');
const motion=matchMedia('(prefers-reduced-motion:reduce)'),mobile=matchMedia('(max-width:740px)');
const mp4=film.canPlayType('video/mp4; codecs="avc1.64002a"');
let generation=0,watchdog,task,active=false,manual=false,entered=false;
function label(button,key,text){
 button.querySelector('use').setAttribute('href','#'+key);
 button.querySelector('span').textContent=text
}
function buttons(){
 const paused=active&&entered&&film.paused;
 label(toggle,active&&!paused?'pause':'play',active?(paused?'Resume flight':'Pause flight'):'Replay flight');
 label(reset,'again',active?'Show all six':'Reset views');
 panel.classList.toggle('stilled',paused);
 $('specimenHelp').textContent=active?'One volume and all six orders of its layers.':'Drag to rotate. Select an order to compare.'
}
function clearOpening(){
 clearTimeout(window.openingTimer);
 root.classList.remove('preflight')
}
function finish(){
 ++generation;active=false;entered=false;
 clearTimeout(watchdog);clearOpening();
 if(task&&film.cancelVideoFrameCallback)film.cancelVideoFrameCallback(task);
 cancelAnimationFrame(task);
 film.pause();film.hidden=true;
 wings.inert=false;
 panel.classList.remove('flying','inMotion','stilled','landed');
 panel.removeAttribute('data-phase');
 for(const view of views)view.removeAttribute('data-label');
 buttons()
}
function cue(t){
 if(!active)return;
 const phase=t<2.68?'one':t<5.69?'six':'compare';
 if(panel.dataset.phase!==phase)panel.dataset.phase=phase;
 for(let i=0;i<views.length;i++){
  const start=i?5.04+.151*Math.floor((i-1)/2):5.91;
  if(t>=start&&!views[i].hasAttribute('data-label'))views[i].setAttribute('data-label','');
 }
 if(t>6.23)panel.classList.add('landed')
}
function track(){
 if(!active)return;
 if(film.requestVideoFrameCallback)task=film.requestVideoFrameCallback((_,info)=>{cue(info.mediaTime);track()});
 else task=requestAnimationFrame(()=>{cue(film.currentTime);track()})
}
async function play(userInitiated){
 if(active)finish();
 const token=++generation;
 manual=userInitiated;
 if(manual){
  reset.click();
  const pos=stage.getBoundingClientRect();
  if(pos.top<0||pos.bottom>innerHeight)stage.scrollIntoView({block:'center',behavior:motion.matches?'instant':'smooth'})
 }
 active=true;entered=false;wings.inert=true;
 $('flightStatus').textContent='';
 panel.classList.add('flying');
 panel.dataset.phase='one';
 film.muted=true;
 const view=mobile.matches?'tall':'wide';
 const path='flight-'+view+(mp4?'.mp4':'.webm');
 if(film.getAttribute('src')!==path)film.setAttribute('src',path);
 else film.currentTime=0;
 film.poster='open-'+view+'.webp';
 film.hidden=false;
 buttons();clearOpening();
 watchdog=setTimeout(()=>{if(generation===token&&!entered)finish()},manual?12000:5200);
 try{
  await film.play();
  if(generation!==token)return;
  entered=true;clearTimeout(watchdog);
  panel.classList.add('inMotion');buttons();track()
 }catch(error){
  if(generation===token)finish()
 }
}
toggle.onclick=()=>{
 if(!active){play(true);return}
 if(film.paused)film.play().catch(finish);
 else film.pause();
 buttons()
};
film.addEventListener('ended',()=>{
 if(!active)return;
 finish();
 $('flightStatus').textContent='None of the six orders matches. Select one to compare, or watch the pictures come back together.';
 panel.dispatchEvent(new Event('ordersready'))
});
$('average').addEventListener('click',()=>{if(active)finish()},true);
film.addEventListener('error',()=>{if(active)finish()});
film.addEventListener('pause',buttons);
film.addEventListener('play',buttons);
film.addEventListener('timeupdate',()=>cue(film.currentTime));
reset.addEventListener('click',()=>{if(active)finish()},true);
slider.addEventListener('input',()=>{if(active)finish()},true);
mobile.addEventListener('change',()=>{if(active)finish()});
motion.addEventListener('change',()=>{if(active&&motion.matches)finish()});
document.addEventListener('visibilitychange',()=>{if(document.hidden&&active)film.pause()});
document.addEventListener('click',e=>{
 if(active&&e.target.closest('a'))finish()
},true);
window.addEventListener('beforeprint',finish);
window.addEventListener('hashchange',()=>{if(active)finish()});
if('IntersectionObserver' in window){
 new IntersectionObserver(entries=>{
  if(active&&entered&&!entries[0].isIntersecting)finish()
 }).observe(stage)
}
const auto=root.classList.contains('preflight')&&!motion.matches&&!document.hidden;
if(auto)play(false);else finish()
})();
