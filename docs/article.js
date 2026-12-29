// Reading levels use ordinary, shareable fragment links. The overview is also
// readable as a single article, with static illustrations, without scripts.
(()=>{
'use strict';
const $=id=>document.getElementById(id), all=s=>Array.from(document.querySelectorAll(s));
const tabs=all('[role=tab]');
const names=tabs.map(tab=>tab.getAttribute('aria-controls'));
const level=()=>location.hash.slice(1);
const preferred=()=>names.includes(level())?level():'account';
const overview=$('overview');
function select(name){
 tabs.forEach((tab,i)=>{
  const active=names[i]===name;
  tab.setAttribute('aria-selected',String(active));
  tab.tabIndex=active?0:-1;
  $(names[i]).hidden=!active
 });
 document.documentElement.classList.add('tabsReady');
 fitMath()
}
function fitMath(){
 for(const eq of all('.equation math')){
  if(!eq.getClientRects().length)continue;
  eq.style.fontSize='';
  const limit=eq.parentElement.clientWidth;
  const width=eq.getBoundingClientRect().width;
  if(width>limit){
   const pixels=parseFloat(getComputedStyle(eq).fontSize)*limit/width;
   eq.style.fontSize=Math.max(13,pixels-.25)+'px'
  }
 }
}
function read(name,action){
 if(!names.includes(name))return;
 select(name);
 if(level()!==name&&action!=='restore')history.pushState(null,'','#'+name);
 if(action==='link'||action==='key')$('tab-'+name).focus({preventScroll:true});
 const y=overview.getBoundingClientRect().top;
 if(action==='restore'||action==='link'||y>innerHeight*.34||y< -75){
  overview.scrollIntoView({block:'start',behavior:action==='restore'?'instant':'auto'})
 }
}
all('a[href^="#"]').forEach(a=>{
 const name=a.hash.slice(1);
 if(names.includes(name))a.addEventListener('click',e=>{
  if(e.metaKey||e.ctrlKey||e.altKey||e.shiftKey||e.button!==0)return;
  e.preventDefault();
  read(name,a.getAttribute('role')==='tab'?'tab':'link')
 })
});
tabs.forEach((tab,i)=>tab.addEventListener('keydown',e=>{
 const j={ArrowLeft:(i+names.length-1)%names.length,ArrowRight:(i+1)%names.length,Home:0,End:names.length-1,' ':i}[e.key];
 if(j===undefined)return;
 e.preventDefault();read(names[j],'key')
}));
function restore(){
 if(names.includes(level()))read(level(),'restore');
 else if(level()===''||level()==='overview')select('account');
 else if($(level())?.matches('details'))$(level()).open=true
}
select(preferred());
window.addEventListener('hashchange',restore);
window.addEventListener('load',async()=>{
 await document.fonts.ready;
 fitMath();
 if(names.includes(level())||$(level())?.matches('details'))requestAnimationFrame(restore)
});
window.addEventListener('resize',fitMath,{passive:true});
document.addEventListener('toggle',e=>{if(e.target.open)fitMath()},true);
const ranges=all('main input[type=range]');
function fill(el){
 const v=(el.valueAsNumber-Number(el.min))/(Number(el.max)-Number(el.min));
 el.style.setProperty('--f',v*100+'%');
 if(el.id==='specimenOpacity')el.setAttribute('aria-valuetext',el.value+' per cent')
}
ranges.forEach(el=>{fill(el);el.addEventListener('input',()=>fill(el))});
$('specimenReset').addEventListener('click',()=>requestAnimationFrame(()=>fill($('specimenOpacity'))));
let timer;
$('copyCitation').onclick=async()=>{
 const code=$('citeText').querySelector('code');
 let result;
 try{
  await navigator.clipboard.writeText(code.textContent+'\n');result='Copied'
 }catch{
  const r=document.createRange();r.selectNodeContents(code);
  const sel=window.getSelection();sel.removeAllRanges();sel.addRange(r);
  result='Selected for copying';
  try{if(document.execCommand('copy'))result='Copied'}catch{}
 }
 $('copied').textContent=result;
 $('copyCitation').textContent=result;
 clearTimeout(timer);timer=setTimeout(()=>{$('copyCitation').textContent='Copy BibTeX';$('copied').textContent=''},2150)
};
let expanded=[];
addEventListener('beforeprint',()=>{
 expanded=all('section details:not([open])');
 expanded.forEach(d=>d.open=true);
 fitMath()
});
addEventListener('afterprint',()=>{expanded.forEach(d=>d.open=false);expanded=[];fitMath()});
})();
// Interactive paper figures. All labels and axes use CSS pixels so a narrow
// screen gets fewer ticks instead of proportionally smaller lettering.
(()=>{
'use strict';
const $=id=>document.getElementById(id);
const ink='#201d28',mute='#5f596e',rule='#dcd9e6',purple='#6026b0',red='#bc3453',blue='#3159b0',grey='#e5e3ed';
const svgNS='http://www.w3.org/2000/svg';
const gcd=(a,b)=>b?gcd(b,a%b):a;
const fraction=(n,d)=>{
 const k=gcd(Math.abs(n),d);
 return d===k?String(n/k):n/k+'/'+d/k
};
const numeric=s=>{const [a,b=1]=s.split('/');return Number(a)/Number(b)};
function chart(id,height){
 const svg=$(id),w=Math.max(278,Math.floor(svg.parentElement.getBoundingClientRect().width)),small=w<520;
 const font=small?13.2:15.6;
 const parts=document.createDocumentFragment();
 function draw(tag,attrs,content){
  const el=document.createElementNS(svgNS,tag);
  for(const [name,val] of Object.entries(attrs))el.setAttribute(name,val);
  if(content!==undefined)el.textContent=content;
  parts.append(el);return el
 }
 function label(x,y,str,anchor='middle',colour=ink,weight=500,size=font){
  return draw('text',{x,y,'text-anchor':anchor,'font-size':size,'font-weight':weight,fill:colour},str)
 }
 function line(x1,y1,x2,y2,stroke=rule,sw=1,dash='none'){
  draw('line',{x1,y1,x2,y2,stroke,'stroke-width':sw,'stroke-dasharray':dash})
 }
 function rect(x,y,width,h,fill,r=0){
  if(width>0)draw('rect',{x,y,width,height:h,fill,rx:r})
 }
 function dot(cx,cy,r,fill){
  draw('circle',{cx,cy,r,fill})
 }
 function path(d,stroke,width){
  draw('path',{d,stroke,'stroke-width':width,fill:'none'})
 }
 function finish(summary){
  svg.setAttribute('viewBox',[0,0,w,height].join(' '));
  svg.setAttribute('aria-label',summary);
  svg.replaceChildren(parts)
 }
 return {w,small,font,label,line,rect,dot,path,finish,draw}
}
function set(id,n){
 $(id).value=n;
 $(id).dispatchEvent(new Event('input',{bubbles:true}))
}
function output(id,name,text){
 $(name).value=text;
 $(id).setAttribute('aria-valuetext',text)
}
function say(id,text){
 if($(id).textContent!==text)$(id).textContent=text
}
// Every gain x on this ray occupies [x,2x]. Work in sixty-fourths.
function packing(){
 const {w,small,font,label,line,rect,finish}=chart('packing',238);
 const k=+$('tolerance').value,r=24+Math.min(8,k),b=48-r;
 const left=small?52:94,right=w-(small?54:96),middle=(right+left)/2;
 const X=s=>left+(64-s)*(right-left)/48;
 const f=n=>fraction(n,64);
 label(middle,20,'Remaining transmission','middle',ink,610);
 label(w-4,20,'Gain','end',ink,610);
 for(let j=0;j<=6;j++){
  const x=X(64-j*8);
  line(x,58,x,226,rule);
  if(!small||j%2===0)label(x,48,f(64-j*8),'middle',mute,455,font-.5)
 }
 // The shared transmission range disappears at the closed tolerance 1/8.
 const a=X(2*b),z=X(r);
 if(a<z){
  rect(a,58,z-a,101,'#efe7fc');
  line(a,58,a,159,purple,1.25,'3 3');line(z,58,z,159,purple,1.25,'3 3')
 }else line(a,58,a,224,purple,1.65,'3 3');
 function interval(s,e,y,colour,text){
  const l=X(s),end=X(e);
  rect(l,y-15,end-l,30,colour,1.5);
  label((l+end)/2,y+5,text,'middle','#fff',620,font-.45)
 }
 function row(y,title,value){
  label(3,y+5,title,'start',ink,560);
  label(w-4,y+5,f(value),'end',ink,550)
 }
 row(82,'Red',r);row(133,'Blue',b);
 interval(r*2,r,82,red,small?'R':'Red');
 interval(b*2,b,133,blue,small?'B':'Blue');
 line(4,173,w-4,173,'#c9c5d5');
 row(205,small?'Stack':'Red first',48);
 interval(64,32,205,red,small?'R':'Red · 1/2');
 interval(32,16,205,blue,small?'B':'Blue · 1/4');
 output('tolerance','eps',f(k));
 $('boundary').textContent=k===8?'Set to zero':'Set to ⅛';
 const verdict=k<8?'The intervals overlap by '+f(2*b-r)+'. Neither order meets the tolerance.':
  k===8?'At exactly 1/8 the two intervals meet. Both orders are now admissible.':
  'Both orders fit. The error of each is 1/8, below the allowed '+f(k)+'.';
 say('packingResult',verdict);
 finish('Red requires '+f(2*r)+' to '+f(r)+'. Blue requires '+f(2*b)+' to '+f(b)+'. '+verdict)
}
$('boundary').onclick=()=>set('tolerance',+$('tolerance').value===8?0:8);
// Red and blue gain errors are opposite. The numerator below is exact when
// p is an integer percentage. All three position weights use denominator 24.
const orders=['PRB','PBR','RPB','RBP','BPR','BRP'],weights=[12,6,3];
const error=(word,p)=>Math.abs(100*weights[word.indexOf('R')]+p*weights[word.indexOf('P')]-7*(100+p));
const candidate=p=>orders.map(word=>error(word,p));
const curveData=Array.from({length:101},(_,p)=>candidate(p));
function cancellation(){
 const {w,small,font,label,line,dot,path,finish}=chart('cancelPlot',288);
 const p=+$('pigment').value,all=curveData[p],best=Math.min(...all);
 const winners=orders.filter((_,i)=>all[i]===best);
 const x0=small?44:62,x1=w-(small?20:39);
 const X=n=>x0+n/100*(x1-x0),Y=e=>222-171*e/500;
 label(x0,21,'Maximum channel error','start',ink,610);
 const last=w-6;
 if(w>=400){
  line(last-130,16,last-104,16,purple,3.4);
  label(last,21,'Best of six','end',purple,580)
 }
 for(let k=0;k<=4;k++){
  line(x0,Y(k*120),x1,Y(k*120),k?rule:'#b1abbe');
  label(x0-9,Y(k*120)+4,k?(k/20).toFixed(2):'0','end',mute,440,font-.5)
 }
 for(const val of [0,20,40,60,80,100]){
  line(X(val),222,X(val),228,'#a49daf');
  label(X(val),246,val+'%','middle',mute,455,font-.7)
 }
 label((x1+x0)/2,277,'Red fraction of P','middle',ink,530);
 const d=fn=>curveData.map((c,v)=>(v?'L':'M')+X(v).toFixed(2)+' '+Y(fn(c)).toFixed(2)).join(' ');
 orders.forEach((_,i)=>path(d(c=>c[i]),'#aca5c3',1.55));
 path(d(c=>Math.min(...c)),purple,3.45);
 const at=X(p);
 line(at,41,at,222,purple,1.4,'4 5');
 for(const v of [20,80]){dot(X(v),222,4.4,purple);dot(X(v),222,2.5,'white')}
 dot(at,Y(best),8,'white');dot(at,Y(best),5.65,purple);
 const value=fraction(best,2400);
 const head='At '+p+'% red, ';
 const msg=best===0?head+winners.join(' and ')+' gives an exact match.':
  head+'the least error is '+value+', attained by '+winners.join(' and ')+'.';
 say('cancelResult',msg);
 output('pigment','pigmentN',p+'%');
 $('toMid').textContent=p===50?'Set to ⅕':'Set to ½';
 finish('Six order errors. The lower envelope reaches zero at 20% and 80% red. '+msg)
}
$('toMid').onclick=()=>set('pigment',+$('pigment').value===50?20:50);
// With u = n/100 the red gains, then blue gain, have denominator 200.
// Recombining the two red gains makes the 3/8 target especially clear.
function split(){
 const {w,small,font,label,rect,line,finish}=chart('splitPlot',240);
 const t=+$('front').value,f=200-2*t,h=t-50;
 const x=n=>10+(w-20)*n/200,bar=43;
 const frac=n=>t===75?n/25+'/8':fraction(n,200);
 function segment(start,size,y,name,code,fill){
  if(size===0)return;
  const a=x(start),b=x(start+size),available=b-a;
  rect(a,y,available,bar,fill);
  const amount=frac(size),full=name+'  '+amount;
  const text=available>full.length*font*.57+15?full:available>amount.length*font*.58+10?amount:code;
  if(available>18)label((a+b)*.5,y+bar*.5+5,text,'middle',fill===grey?ink:'white',610,font-.5)
 }
 label(10,22,'In viewing order','start',ink,600);
 label(w-10,22,'Front to back','end',mute,445,font-.5);
 segment(0,f,37,'Front red','R',red);
 segment(f,t,37,'Blue','B',blue);
 segment(f+t,h,37,'Back red','R',red);
 segment(150,50,37,'Through','T',grey);
 label(10,129,'By colour','start',ink,600);
 segment(0,150-t,144,'Red','R',red);
 segment(150-t,t,144,'Blue','B',blue);
 segment(150,50,144,'Through','T',grey);
 for(const y of [37,144]){
  for(let i=1;i<8;i++)line(x(i*25),y+bar-6,x(i*25),y+bar,i>6?'#a7a1b8':'white',1.3)
 }
 const target=x(75);
 line(target,137,target,201,ink,1.65);
 label(target,221,'Target 3/8','middle',purple,590,font-.55);
 output('front','frontN',fraction(t,100));
 const status=t===75?'Exact match. The two red pieces give 2/8 and 1/8. Blue receives 3/8.':
  'Red receives '+frac(f+h)+' and blue receives '+frac(t)+'. The channel error is '+fraction(Math.abs(t-75),200)+'.';
 const factors='The front red passes '+fraction(t,100)+' and the rear red passes '+fraction(50,t)+'.';
 say('splitResult',status+' '+factors);
 finish('From the camera, red gets '+frac(f)+', blue '+frac(t)+' and red '+frac(h)+'. The remaining 1/4 passes through. '+status+' '+factors)
}
$('solve').onclick=()=>set('front',75);
const colours={R:red,G:'#097056',B:blue,K:ink};
function budget(){
 const {w,small,font,label,line,dot,path,rect,finish}=chart('costPlot',266);
 const i=+$('budget').value;
 const stacking=document.querySelector('input[name=strategy]:checked').value==='stack';
 const rows=window.rayExamples[stacking?'stacks':'blends'];
 const left=small?80:112,right=w-(small?61:127);
 const x=v=>left+(right-left)*v/.25,y=j=>29+j*49;
 rect(0,y(i)-21,w,42,'#ece6fb',4);
 for(const j of small?[0,2,4]:[0,1,2,3,4,5]){
  const at=x(j/20);
  line(at,7,at,197,j?rule:'#aaa3bd');
  label(at,219,j?(j/20).toFixed(2):'0','middle',mute,440,font-.6)
 }
 label(w/2,253,small?'Least maximum RGB error':'Least maximum channel error in linear RGB','middle',ink,555);
 const arrangement=rows[i],words=stacking?[arrangement.sequence]:arrangement.orders;
 const name=j=>stacking?(j+4)+' pieces':(j+1)+(j?' orders':' order');
 rows.forEach((row,j)=>{
  const v=numeric(row.max_error),px=x(v),py=y(j),colour=i===j?purple:'#706887';
  if(!v){
   path('M'+px+' '+(py-6)+'l6 6 -6 6 -6 -6z',colour,3);
   label(px+17,py+5,'0  (exact)','start',colour,610)
  }else{
   line(left,py,px,py,colour,i===j?4:2.8);dot(px,py,i===j?6.6:5.1,colour);
   label(px+(small?10:17),py+5,v.toFixed(small?3:5),'start',i===j?purple:ink,i===j?615:490)
  }
  label(left-(small?11:21),py+5,name(j),'end',i===j?purple:ink,i===j?620:485)
 });
 const holder=$('words');
 const list=words.map(word=>{
  const group=document.createElement('span');group.setAttribute('aria-label',word.split('').join(' '));
  for(const label of word){
   const b=document.createElement('b');b.textContent=label;b.style.color=colours[label];group.append(b)
  }
  return group
 });
 holder.replaceChildren(...list);
 const err=arrangement.max_error;
 const before=stacking?'With '+name(i):i===0?'With one complete order':'With '+name(i)+' of weight '+arrangement.order_weight+' each';
 const result=before+', '+(err==='0'?'the match is exact.':'the least error is '+err+'.');
 say('optimum',result);
 $('unit').textContent='Number of '+(stacking?'pieces':'orders');
 output('budget','budgetN',String(i+(stacking?4:1)));
 $('budget').setAttribute('aria-valuetext',name(i));
 finish(rows.map((row,j)=>name(j)+' give '+row.max_error).join('. ')+'. '+result+' '+words.join(', '))
}
// Keep red and blue intact while distributing the green optical depth.
function manyLayers(){
 const n=$('nLayers').valueAsNumber,m=n-2;
 const before=Array.from({length:m+1},(_,i)=>.4**(i/m));
 const w0=Math.max(278,Math.floor($('gapPlot').parentElement.getBoundingClientRect().width));
 // One percentage point occupies the same distance on either axis.
 const ht=w0+(w0<365?35:28);
 const {w,font,line,rect,label,draw,dot,finish}=chart('gapPlot',ht);
 const x0=w<365?35:42,x1=w-15,y0=ht-49,y1=36;
 const X=v=>x0+(x1-x0)*v/.6,Y=v=>y0-(y0-y1)*v/.6;
 const g=39/125,lo=4*g/7,hi=10*g/7;
 label(x0,17,'Blue weight','start',ink,620,font+.5);
 label((x0+x1)/2,ht-3,'Red weight','middle',ink,620,font+.5);
 rect(x0,y1,x1-x0,y0-y1,'white');
 for(let i=0;i<=3;i++){
  const x=X(i/5),y=Y(i/5);
  line(x,y0,x,y1,rule);line(x0,y,x1,y,rule);
  label(x,y0+19,i*20+'%','middle',mute,470,font-1.5);
  label(x0-7,y+4,i*20+'%','end',mute,470,font-1.5)
 }
 rect(X(lo),Y(hi),X(hi)-X(lo),Y(lo)-Y(hi),'#eee6fb');
 draw('rect',{x:X(lo),y:Y(hi),width:X(hi)-X(lo),height:Y(lo)-Y(hi),stroke:'#a587d2','stroke-dasharray':'3 3',fill:'none'});
 line(x0,y0,X(.6),Y(.24),red,1.25,'4 3');line(x0,y0,X(.24),Y(.6),blue,1.25,'4 3');
 // Draw each class as a single path of round points, including both endpoints.
 const dots=[[],[]],dim=Math.min(x1-x0,y0-y1);
 for(let i=0;i<=m;i++){
  for(let j=i;j<=m;j++){
   const early=.6*before[i],late=.24*before[j];
   dots[0].push('M'+X(early).toFixed(3)+' '+Y(late).toFixed(3)+'h.001');
   dots[1].push('M'+X(late).toFixed(3)+' '+Y(early).toFixed(3)+'h.001')
  }
 }
 const sw=Math.max(1.4,Math.min(6.5,dim*.24/n+1.05));
 dots.forEach((a,j)=>draw('path',{d:a.join(''),fill:'none',stroke:j?blue:red,'stroke-width':sw,'stroke-linecap':'round',opacity:.85}));
 const fs=w<375?11.8:13.5;
 label(X(.055),Y(.515),'B before R','middle',blue,620,fs).setAttribute('transform','rotate(-90 '+X(.055)+' '+Y(.515)+')');
 label(X(.47),Y(.04),'R before B','middle',red,620,fs);
 const x=X(g),y=Y(g);
 draw('path',{d:'M'+x+' '+(y-7)+'l7 7 -7 7 -7 -7Z',fill:purple,stroke:'white','stroke-width':1.5});
 label(x,y-12,'Volume','middle',purple,630,fs);
 label(x,y+21,'31.2% each','middle',purple,520,fs-.5);
 const value=(n*(n-1)).toLocaleString('en-GB');
 say('greenCount',m+' green');
 output('nLayers','nLayersN',String(n));
 $('nLayers').setAttribute('aria-valuetext',n+' layers including '+m+' green');
 for(const button of document.querySelectorAll('#gap button'))button.setAttribute('aria-pressed',String(+button.dataset.count===n));
 const message='All '+value+' colour sequences miss the volume.';
 say('gapResult',message);
 finish(n+' layers. '+message+' The later of red and blue gets at most 40% of the earlier weight. Both need 31.2%.');
}
for(const button of document.querySelectorAll('#gap button'))button.onclick=()=>set('nLayers',button.dataset.count);
const plots={tolerance:packing,nLayers:manyLayers,pigment:cancellation,front:split,budget};
for(const [id,render] of Object.entries(plots)){
 $(id).addEventListener('input',render);render()
}
document.querySelectorAll('[name=strategy]').forEach(r=>r.addEventListener('change',budget));
function layout(){for(const render of Object.values(plots))render()}
let schedule=0;
const watch=new ResizeObserver(()=>{
 cancelAnimationFrame(schedule);schedule=requestAnimationFrame(layout)
});
document.querySelectorAll('.diagram').forEach(el=>watch.observe(el));
addEventListener('beforeprint',layout);
addEventListener('afterprint',layout);
})();
