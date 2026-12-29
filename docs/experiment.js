(()=>{
'use strict';
const $=id=>document.getElementById(id);
const all=selector=>Array.from(document.querySelectorAll(selector));
const motion=matchMedia('(prefers-reduced-motion: reduce)');
// One camera ray. The isolated opacity is a, so q=1-a is its transmission.
// When red wraps blue, choose a front factor f so the blue gain f*a equals
// the volume gain (1-q²)/2. The rear factor q/f keeps red's optical depth.
const opacity=$('opacity');
let mode='red',from=[0,0],raf=0,targetPose=[0,0];
const lerp=(a,b,u)=>a+(b-a)*u;
const plate=$('picture');
let settleID,resizeID;
function resolution(moving){
 // Respect the viewport while the parts are travelling, then supersample
 // the settled illustration. Both framebuffers have exactly the same aspect.
 const ratio=moving?Math.min(devicePixelRatio,1.52):Math.max(1.85,devicePixelRatio);
 const width=Math.max(480,Math.min(moving?896:1536,16*Math.ceil(plate.clientWidth*ratio/16)));
 if(width!==plate.width){plate.width=width;plate.height=width*9/16}
}
function draw(ms=900,drag=false){
 clearTimeout(settleID);
 const start=performance.now(),a=+opacity.value/100;
 const first=from.slice();
 targetPose=[mode==='blue'?1:0,mode==='split'?1:0];
 cancelAnimationFrame(raf);
 function tick(now){
  const u=motion.matches||ms===0?1:Math.min(1,Math.max(0,(now-start)/ms));
  const f=u*u*(3-2*u);
  from=first.map((v,i)=>lerp(v,targetPose[i],f));
  resolution(u<1||drag);
  window.paintOptics(...from,a);
  if(u<1)raf=requestAnimationFrame(tick)
 }
 tick(start);
 if(drag)settleID=setTimeout(()=>draw(0),135)
}
window.addEventListener('resize',()=>{
  clearTimeout(resizeID);resizeID=setTimeout(()=>draw(0),140)
},{passive:true});
function cssRGB(r,b){
 const encode=x=>Math.round(255*(x<=.0031308?12.92*x:1.055*Math.pow(x,1/2.4)-.055));
 return 'rgb('+encode(r)+',0,'+encode(b)+')'
}
function report(move,drag=false){
 const slider=Number(opacity.value),a=slider/100,q=1-a,vol=(1-q*q)/2;
 const f=1-a/2,rear=q/f;
 let result,method,order,sentence;
 if(mode==='split'){
  let front=1-f,back=f*q*(1-rear);
  result=[front+back,f*a];
  method='Split red';order='Red  ·  Blue  ·  Red';
  sentence=slider===50?'Red takes 2/8 at the front and 1/8 at the back. Blue gets 3/8 between them.':
   'The front red passes '+parseFloat((100*f).toFixed(2))+'% and the back red passes '+parseFloat((100*rear).toFixed(2))+'%. Together they still pass '+(100-slider)+'%.'
 }else{
  result=mode==='red'?[a,a*q]:[a*q,a];
  method=mode==='red'?'Red first':'Blue first';order=mode==='red'?'Red  ·  Blue':'Blue  ·  Red';
  sentence=slider===50?'The nearer layer receives four eighths and the farther one receives two. The remaining two eighths pass through.':
    'Reversing the layers swaps the bias. Splitting red lets blue sit between its two pieces.'
 }
 const err=Math.max(Math.abs(result[0]-vol),Math.abs(result[1]-vol));
 const format=v=>slider===50?Math.round(v*8)+'/8':Number(v.toFixed(5)).toString();
 function pair(target,r,b){
  const bits=['R '+format(r),'B '+format(b)].map(s=>{const x=document.createElement('span');x.textContent=s;return x});
  $(target).replaceChildren(bits[0],document.createTextNode(' '),bits[1])
 }
 $('picture').setAttribute('aria-label','Layers from the camera outwards. '+order.replaceAll('·',','));
 $('order').textContent='From the camera   ·   '+order;
 $('alpha').value=slider+'%';opacity.setAttribute('aria-valuetext',slider+' per cent');opacity.style.setProperty('--f',((slider-1)*100/98)+'%');
 pair('reference',vol,vol);pair('result',...result);
 $('method').textContent=method;
 $('refColour').style.background=cssRGB(vol,vol);
 $('stackColour').style.background=cssRGB(...result);
 let mark=document.createElement('strong');
 mark.textContent=err<1e-12?'Exact colour match':'Largest channel error  '+format(err);
 $('report').replaceChildren(mark,document.createTextNode(sentence));
 draw(move?920:0,drag)
}
all('.modes input').forEach(r=>r.onchange=()=>{mode=r.value;report(true)});
opacity.oninput=()=>report(false,true);
$('reset').onclick=()=>{mode='red';document.querySelector('[name=mode][value=red]').checked=true;opacity.value=50;report(true)};
report(false);
})();
