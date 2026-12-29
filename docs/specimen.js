/* Ordered layers. One volume and all six orders from one geometry. */
(()=>{
"use strict";
const W=1920,H=1080,PI=Math.PI,TAU=PI*2,{cos,sin,abs,sqrt,exp,pow,hypot,max,min,floor,round}=Math;
const clamp=(v,a=0,b=1)=>min(b,max(a,v)),lerp=(a,b,t)=>a+(b-a)*t;
function seed32(k){return function(){k=(k+0x6D2B79F5)|0;let a=k;a=Math.imul(a^a>>>15,1|a);a^=a+Math.imul(a^a>>>7,61|a);return((a^a>>>14)>>>0)/4294967296}}
const sc=(t,a,b)=>clamp((t-a)/(b-a)), smooth=x=>x*x*(3-2*x),S=(t,a,b)=>smooth(sc(t,a,b));
const mix=(a,b,f)=>[lerp(a[0],b[0],f),lerp(a[1],b[1],f),lerp(a[2],b[2],f)];
function camera(yaw,pitch,roll,dist,focal=2090,ox=960,oy=452,tx=0,ty=0,tz=0){
 let c=cos(yaw),s=sin(yaw),m=cos(pitch),n=sin(pitch),u=cos(roll),v=sin(roll);
 let a=u*c-v*n*s,b=-v*m,d=u*s+v*n*c,e=v*c+u*n*s,f=u*m,g=v*s-u*n*c,h=-m*s,i=n,j=m*c;
 return {a,b,d,e,f,g,h,i,j,dist,focal,ox,oy,tx,ty,tz,project(x,y,z){
  x-=tx;y-=ty;z-=tz;let depth=h*x+i*y+j*z,k=focal/(dist-depth);
  return [ox+k*(a*x+b*y+d*z),oy+k*(e*x+f*y+g*z),k,depth]
 }}
}
 const rng=seed32(871),rand=()=>rng()-.5;
 const arc=[
  [[.105,-.245],[.44,-.621],[1.05,-.972],[1.54,-1.086],[1.88,-1.09],[2.014,-1.024],[2.045,-.904],[1.996,-.717],[1.924,-.462],[1.805,-.197],[1.669,.032],[1.49,.214],[1.292,.321],[1.06,.364],[.789,.332],[.44,.226],[.22,.056]],
  [[.112,-.02],[.71,-.16],[1.25,-.12],[1.504,.02],[1.56,.168],[1.493,.354],[1.33,.562],[1.157,.72],[.949,.823],[.85,.855],[.720,.824],[.535,.81],[.402,.747],[.313,.637],[.232,.478],[.158,.28],[.103,.18]]
 ];
 const spline=(list,p)=>{
  let u=clamp(p,0,.999999)*(list.length-1),i=floor(u),t=u-i;
  return [0,1].map(k=>{const a=list[max(0,i-1)][k],b=list[i][k],c=list[i+1][k],d=list[min(list.length-1,i+2)][k];
   return b+.5*t*(c-a+t*(2*a-5*b+4*c-d+t*(3*b-a-3*c+d)))})
 };
 const fore=[],hind=[],body=[],outliers=[];
 const palette=(low,v,r,x,y,j)=>{
  let spoke=v*(low?11:13),wave=spoke+.18*sin(4*r+spoke*.93)+.16*sin(3*v+4*r);
  let vein=abs(wave-round(wave)),cell=exp(-pow(vein/.032,2));
  let basal=exp(-pow((r-.46-.065*sin(v*9))/.018,2));
  let gleam=sin(71*r+v*3)*.028+.055*sin(v*13+2*r);
  let w=.5+.5*cos(TAU*wave);
  let sh=clamp(.66+.19*cos(11*v+4*r)+.17*sin(3.1*x+5*y)+gleam+rand()*.56);
  let q=clamp(1.2*r-.08);
  let root=[7,16,27],outer=[9,15,26];
  let colour=mix([18,65,136],[86,243,230],clamp(.1+.58*sh-.17*cos(6*v+3*r)+.09*sin(11*r)));
  colour=mix(colour,[35,80,247],clamp(.38+sin(13*v+3*r)*.16+sin(6*r+3*v)*.42));
  colour=mix(colour,[144,247,237],clamp((.17-abs(r-.657))/.17)*(.32+.34*sh));
  if(low)colour=mix([19,40,79],colour,clamp(.45+x*.36));
  let flame=low?
   S(r,.39+.11*w,.72)*S(1-r,.13,.225)*S(v,.19,.38)*S(1-v,.065,.18):
   S(.72-v,.12,.25)*S(v,.14,.212)*S(r,.6+.055*w,.664+.055*w)*S(1-r,.105,.204)*.97;
  let hot=mix([252,46,30],[255,178,79],clamp(.31+.41*sin(6*v+2*r)+sh*.6));
  colour=mix(colour,hot,clamp(flame*1.36));
  let band=low?.84:.82+.074*sin(12*v-3);
  colour=mix(colour,outer,S(r,band-.021-w*.026,band+.027-w*.018));
  colour=mix(root,colour,S(r,.04,.34));
  let g=low? .25:.18;
  if(v<g||v>.94)colour=mix(outer,colour,clamp(min(v/g,(1-v)/.06)));
  let dark=clamp(cell*.96+basal*.52+S(vein,.08,0)*.32);
  let ink=mix([8,15,29],[41,58,66],.6*sh);
  colour=mix(colour,ink,dark);
  if(!low&&v<.29)colour=mix(colour,outer,S(.29-v,.014,.093)*S(r,.53,.72));
  // Pale apical windows, crescents, dark median veins and a scalloped rim.
  let spots=pow((vein-.5)/.29,2)+pow((r-band-.046)/.035,2);
  if(spots<1.16&&r<.963)colour=mix(colour,low?[255,145,81]:[223,247,226],S(spots,1.16,.55)*(.75+.24*sh));
  if(r>.905&&r<.978){
   let mark=pow((vein-.5)/.24,2)+pow((r-.956-.009*w)/.011,2);
   colour=mix(colour,[235,232,191],S(mark,1.5,.26)*.98)
  }
  if(!low&&v>.2&&v<.64){
   let ap=pow((vein-.46)/.25,2)+pow((r-.79+.12*cos(8*v))/.032,2);
   colour=mix(colour,[250,248,213],S(ap,1,.3))
  }
  if(low){
   let a=hypot((x-.52)*.92,(y-.604)*1.08);
   if(a<.148)colour=mix(colour,a>.106?[252,153,59]:a>.07?[13,19,39]:a>.037?[81,211,232]:[7,13,27],S(a,.148,.132));
  }
  if(r>.983)colour=mix(colour,vein<.14?[35,45,55]:[172,209,208],S(r,.984,1)*.6);
  const light=clamp(.46+.73*sh+rand()*.35,.37,1.32);
  return colour.map(c=>c*light)
 };
 function build(low,n,m,array){
  const rootX=low?.012:.036,rootY=low?-.09:-.19;
  for(let i=0;i<n;i++){
   let v=(i+rng()*.8)/n,[bx,by]=spline(arc[+low],v);
   if(low){
    let tail=exp(-pow((v-.577)/.034,2));bx-=.16*tail;by+=.363*tail;
    by+=.023*sin(v*TAU*11)*S(v,.21,.45)*S(v,.89,.65)
   }else{bx+=.01*sin(v*TAU*13)*S(v,.31,.53);by+=.01*sin(v*TAU*13)*S(v,.25,.68)}
   let length=hypot(bx-rootX,by-rootY),nn=round(m*length);
   for(let j=0;j<nn;j++){
    let r=sqrt((j+rng())/nn),dv=rand()*.006;
    let x=lerp(rootX,bx,r)+dv,y=lerp(rootY,by,r)+rand()*.007;
    let z=(low?-.048:.022)+.062*sin(x*2.1+1.8*y)-.052*cos(5*y+1)*r+.039*sin(v*7)*r+rand()*.012;
    const colour=palette(low,v,r,x,y,j);
    let a=Math.atan2(y-rootY,x-rootX)+rand()*.43+.09*sin(v*46+r*5);
    let s=(.013+.014*rng())*(r>.972?.68:1),minor=(low?.0081:.0092)*(.71+.48*rng());
    const props=[x,y,z,cos(a)*s,sin(a)*s,minor/s,...colour,rng(),rng(),rng(),low?1:0];
    array.push(props);
    if(r>.72&&rng()<.041){
     let flight=pow(rng(),2);outliers.push([x+flight*rand(),y+flight*rand()*.85,z+rand()*1.4,.004+flight*.008,.002,.61,...colour,flight,rng(),rng(),2])
    }
   }
  }
 }
 build(false,332,68,fore);build(true,350,77,hind);
 // Anatomy. A segmented abdomen below a bristled thorax and paired compound eyes.
 function scaled(x,y,z,s,a,k,C){body.push([x,y,z,s*cos(a),s*sin(a),k,...C,rng(),rng(),rng(),-1])}
 for(let i=0;i<5100;i++){
  let v=rng(),y=-.36+v*1.01,ang=rng()*TAU;
  let seg=smooth(.5+.5*cos((y-.03)*69));
  let radius=(y<-.244?.071*sqrt(max(0,1-pow((y+.292)/.066,2))):y<.025?.081*sqrt(max(.35,1-pow((y+.113)/.162,2))):(.049+.006*seg)*sqrt(1-pow((v-.37)/.65,2)));
  let c=.48+.35*sin(ang)+rand()*.37;
  let col=mix([2,9,21],[50,118,126],clamp(.5*c+.17*seg+(abs(cos(ang))>.67&&seg>.64?.8:0)));
  if(y>.04&&abs(cos(ang))>.61&&seg>.63)col=mix(col,[250,175,88],.76);
  if(y<.03&&rng()<.12)col=[80,139,155];
  scaled(cos(ang)*radius,y,.07+radius*sin(ang),y<.02?.016:.01,PI/2+rand()*.87,.29+rand()*.16,col)
 }
 for(let side of [-1,1]){
  for(let j=0;j<540;j++){
   let a=rng()*TAU,r=.041*sqrt(rng()),u=r*cos(a),v=r*sin(a);
   scaled(side*.052+u,-.303+v,.148+sqrt(.041*.041-r*r),.009,0,1,mix([4,11,24],[127,228,231],.72*exp(-pow((u+.012)/.012,2)-pow((v+.019)/.01,2))+.12*r/.041))
  }
  for(let j=0;j<285;j++){
   let v=j/284;scaled(side*(.032+.158*v+.212*v*v),-.326-.484*v+.1*v*v,.136+.07*sin(v*PI),.009+.011*S(v,.88,.99),-.63*side,.34,mix([65,99,110],[250,201,133],.8*S(v,.9,.995)))
  }
 }
 body.sort((a,b)=>a[2]-b[2]);
// Project one common set of 3D scales. All seven results therefore have
// identical coverage, lighting, viewpoint and sampling on any particular ray.
const plates=Array.from(document.querySelectorAll('.plate canvas'));
const contexts=plates.map(x=>x.getContext('2d',{alpha:true}));
const input=document.getElementById('specimenOpacity');
const reset=document.getElementById('specimenReset');
const report=document.getElementById('specimenValue');
const textWeight=Array.from(document.querySelectorAll('.wingWeight'));
const section=document.querySelector('.specimen');
const face={yaw:-.205,pitch:.27,fold:.41,roll:-.07};
const origin={...face};
const pack=arr=>{
 const z=new Float32Array(arr.length*12);
 for(let i=0;i<arr.length;i++){
  let [x,y,d,dx,dy,m,r,g,b,v,h,j]=arr[i],p=i*12;
  z[p]=x;z[p+1]=y;z[p+2]=d;z[p+3]=dx;z[p+4]=dy;z[p+5]=m;
  z[p+6]=r/255;z[p+7]=g/255;z[p+8]=b/255;
  z[p+9]=sin(y*5+2.6*x+v*.41);z[p+10]=h;z[p+11]=j
 }
 return z
};
const upper=pack(fore),lower=pack(hind),trunk=pack(body);
fore.length=hind.length=outliers.length=body.length=0;
const kernel=Float32Array.from({length:320},(_,i)=>exp(-3.45*i/320)-.03175);
// A sample is a trio of co-located profiles, with one linear channel per
// source. The same display curve is applied to every result after weighting.
const studyOrders=['volume','RGB','RBG','GBR','GRB','BRG','BGR'];
function gains(word,a){
 // The slider steps by integer per cent. Compute the volume directly from
 // absorption, independently of the arithmetic mean used for the six views.
 const m=round(a*100),q=100-m,each=(1e6-q*q*q)/3e6;
 if(word==='volume')return [each,each,each];
 const drops=[m/100,m*q/1e4,m*q*q/1e6];
 return Array.from("RGB",c=>drops[word.indexOf(c)])
}
// A shared exposure with a soft shoulder keeps the scales bright without
// clipping the leading channel. All gains and comparisons precede this stage.
const exposure=3.2;
const gamma=Uint8ClampedArray.from({length:8193},(_,i)=>{
 const x=i*exposure/8192;
 const v=x<.72?x:1-.28*exp((.72-x)/.28);
 return round(255*(v<=.0031308?12.92*v:1.055*pow(v,1/2.4)-.055))
});
const linear=Float32Array.from({length:1025},(_,i)=>{
 const v=i/1024;return 8192*(v<=.04045?v/12.92:pow((v+.055)/1.055,2.4))
});
const channel=v=>linear[round(clamp(v)*1024)];
const display=(value,gain)=>gamma[(value*gain+.5)|0];
function tint(r,g,b){
 // Iridescent pale scales retain the fine black venation. Illumination and
 // the source colours are shared by all seven views.
 const v=max(r,g,b),light=.21*v;
 return [channel(.94*r+light),channel(.9*g+light),channel(.94*b+light)]
}

let w,h,red,green,blue,sums,indices,count,frames,vital;
function allocate(width){
 w=width;h=w*3/4;
 const size=w*h;
 red=new Float32Array(size);green=new Float32Array(size);blue=new Float32Array(size);
 sums=new Float32Array(size);indices=new Uint32Array(size);vital=new Float32Array(size*3);
 frames=contexts.map((ctx,i)=>{
  plates[i].width=w;plates[i].height=h;return ctx.createImageData(w,h)
 })
}
function scatter(z,side,fold,V){
 const {a,b,d,e,f,g,h:vh,i,j,dist,focal,ox,oy}=V;
 const c=cos(fold),s=sin(fold),skin=side!==0;
 const normal=(skin?abs(vh*(-side*s)+j*c):1);
 const lit=skin?.78+.23*normal+.19*cos(6.5*fold+face.yaw*side*3.5):1.15;
 const edgeX=skin?side*c:1,edgeZ=skin?s:0;
 for(let p=0;p<z.length;p+=12){
  const x=z[p],y=z[p+1],z0=z[p+2],
   rx=edgeX*x+(skin?-s*side*z0:0),rz=edgeZ*x+c*z0,
   rzD=dist-vh*rx-i*y-j*rz,ratio=focal/rzD;
  const xx=ox+(a*rx+b*y+d*rz)*ratio,yy=oy+(e*rx+f*y+g*rz)*ratio;
  const dx=z[p+3],dy=z[p+4];
  let u=((a*edgeX+d*edgeZ)*dx+b*dy)*ratio,v=((e*edgeX+g*edgeZ)*dx+f*dy)*ratio;
  const length=sqrt(u*u+v*v+.00001);
  u/=length;v/=length;
  const major=max(1.3,length*(skin?1.47:1.73)),minor=max(1.12,major*z[p+5]*(skin?(y>.644?1.94:1.38):1.46));
  const r1=1/(major*major),r2=1/(minor*minor);
  const x0=max(0,Math.ceil(xx-major)),x1=min(w-1,floor(xx+major));
  const y0=max(0,Math.ceil(yy-major)),y1=min(h-1,floor(yy+major));
  const shine=lit*(.96+z[p+9]*.12)+(z[p+10]>.966?.34:0);
  const sourceR=z[p+6]*shine,sourceG=z[p+7]*shine,sourceB=z[p+8]*shine;
  const cxx=(u*u*r1+v*v*r2)*319,cyy=(u*u*r2+v*v*r1)*319,cxy=2*u*v*(r1-r2)*319;
  for(let ty=y0;ty<=y1;ty++){
   const adjY=ty-yy,by=cyy*adjY*adjY,step=cxy*adjY;
   for(let tx=x0,k=ty*w+x0;tx<=x1;tx++,k++){
    const adjX=tx-xx;
    let value=(adjX*(cxx*adjX+step)+by)|0;
    if(value>=320)continue;
    const weight=kernel[value];
    if(sums[k]===0)indices[count++]=k;
    // Ordered coverage gives the foreground wing priority over its far edge.
    const back=1-.86*weight;
    sums[k]=weight+back*sums[k];
    red[k]=sourceR*weight+back*red[k];
    green[k]=sourceG*weight+back*green[k];
    blue[k]=sourceB*weight+back*blue[k]
   }
  }
 }
}
function frameObject(view){
 // Fit the silhouette, including the wing tips, before each free orbit.
 let left=Infinity,right=-Infinity,top=Infinity,bottom=-Infinity;
 for(const side of [-1,1]){
  for(const arr of [lower,upper]){
   const angle=arr===lower?face.fold*.8+.11:face.fold,c=cos(angle),s=sin(angle);
   for(let j=0;j<arr.length;j+=48){
    const x=arr[j],y=arr[j+1],z=arr[j+2];
    const [u,v]=view.project(side*(x*c-z*s),y,x*s+z*c);
    left=min(left,u);right=max(right,u);top=min(top,v);bottom=max(bottom,v)
   }
  }
 }
 let zoom=min(1.07,.903*w/(right-left),.889*h/(bottom-top));
 view.focal*=zoom;
 view.ox=w*.5+zoom*(view.ox-(left+right)/2);
 view.oy=h*.5+zoom*(view.oy-(top+bottom)/2)
}
function model(width){
 if(width!==w)allocate(width);
 sums.fill(0);red.fill(0);green.fill(0);blue.fill(0);count=0;
 frames.forEach(im=>im.data.fill(0));
 let view=camera(face.yaw,face.pitch,face.roll,7.36,w*1.655,w*.492,h*.513);
 frameObject(view);
 for(let sign of (face.yaw>0?[1,-1]:[-1,1])){
  scatter(lower,sign,face.fold*.8+.11,view);
  scatter(upper,sign,face.fold,view)
 }
 scatter(trunk,0,0,view);
 // The RGB triplet here is common. Each view receives its own gain vector.
 for(let m=0;m<count;m++){
  const k=indices[m],ins=1/sums[k],t=k*3;
  const [r,g,b]=tint(red[k]*ins,green[k]*ins,blue[k]*ins);
  vital[t]=r;vital[t+1]=g;vital[t+2]=b;
  const a=clamp(sums[k]*2.85),opacity=round(255*a*a*(3-2*a));
  for(const im of frames)im.data[k*4+3]=opacity
 }
 tone()
}
function tone(){
 const a=Number(input.value)/100,q=1-a;
 const percent=x=>Number((100*x).toFixed(3))+'%';
 report.value=percent(a);
 input.setAttribute('aria-valuetext',report.value);
 input.style.setProperty('--f',((a*100-5)*100/90)+'%');
 const drops=gains('RGB',a).map(percent);
 document.getElementById('shares').textContent=drops[0]+', '+drops[1]+' and '+drops[2];
 document.getElementById('equalShare').textContent=percent(gains('volume',a)[0]);
 document.getElementById('residual').textContent=percent(q*q*q);
 for(let p=0;p<plates.length;p++){
  const [r,g,b]=gains(studyOrders[p],a),data=frames[p].data;
  for(let m=0;m<count;m++){
   const k=indices[m],i=k*4,t=k*3;
   data[i]=display(vital[t],r);
   data[i+1]=display(vital[t+1],g);
   data[i+2]=display(vital[t+2],b)
  }
  contexts[p].putImageData(frames[p],0,0);
  const legend=textWeight[p];
  legend.style.setProperty('--r',percent(r));
  legend.style.setProperty('--g',percent(g));
  legend.style.setProperty('--b',percent(b));
  legend.parentElement.dataset.gains=[r,g,b].map(x=>x.toFixed(10)).join(',');
  plates[p].setAttribute('aria-description','Weights. Red '+percent(r)+', green '+percent(g)+', blue '+percent(b)+'.')
 }
 if(selected)updateCompare();
 section.classList.add('drawn');
 if(section.hasAttribute('data-blend'))section.dispatchEvent(new Event('gainschange'))
}

// All seven canvases have the same intrinsic size, so a labelled comparison
// can be made without resampling either half. Re-use the two actual buffers.
let selected=0;
const masterPlate=plates[0].parentElement;
const controls=[],primaryName=plates[0].getAttribute('aria-label');
const splitNames=document.createElement('div');
splitNames.className='splitNames';
splitNames.setAttribute('aria-hidden','true');
const keyA=document.createElement('span'),keyB=document.createElement('span');
keyA.textContent='Volume';
splitNames.append(keyA,keyB);
masterPlate.append(splitNames);
for(let p=1;p<plates.length;p++){
 const holder=plates[p].parentElement,original=holder.querySelector('.wingName');
 const button=document.createElement('button');
 button.type='button';button.className='wingName';
 button.setAttribute('aria-label','Compare '+studyOrders[p].split('').join(' then ')+' with the volume');
 button.setAttribute('aria-pressed','false');
 button.append(...original.childNodes);original.replaceWith(button);
 button.onclick=()=>choose(p);
 controls[p]=button
}
function choose(p){
 selected=selected===p?0:p;
 masterPlate.classList.toggle('comparing',selected!==0);
 for(let j=1;j<plates.length;j++){
  controls[j].setAttribute('aria-pressed',String(j===selected))
 }
 if(selected)keyB.replaceChildren(...Array.from(controls[selected].cloneNode(true).childNodes));
 plates[0].setAttribute('aria-label',selected?'Volume on the left. '+studyOrders[selected].split('').join(' then ')+' on the right.':primaryName);
 document.getElementById('flightStatus').textContent=selected?'Comparing the volume on the left with '+studyOrders[selected].split('').join(' then ')+' on the right.':'';
 updateCompare()
}
function updateCompare(){
 const c=contexts[0];
 c.putImageData(frames[0],0,0);
 if(!selected){
  plates[0].setAttribute('aria-description','Equal weights. '+document.getElementById('equalShare').textContent+' for red, green and blue.');
  return
 }
 const half=round(w/2);
 c.putImageData(frames[selected],0,0,half,0,half,h);
 c.save();
 c.globalCompositeOperation='source-atop';
 c.fillStyle='rgba(255,255,255,.94)';
 const thick=max(1.2,w*.0044);
 c.fillRect(half-thick/2,0,thick,h);
 c.restore();
 plates[0].setAttribute('aria-description','Left half shows equal weights. On the right, '+plates[selected].getAttribute('aria-description'));
}

let active=null,run=0,lastFrame=0,idle=0;
const size=fast=>fast?328:Math.max(540,Math.min(960,round(plates[0].parentElement.clientWidth*2.2/4)*4));
function redraw(){
 clearTimeout(idle);
 if(!run)run=requestAnimationFrame(()=>{run=0;model(size(active!==null))});
 idle=setTimeout(()=>{if(!active&&w!==size(false))model(size(false))},105)
}
function orbit(yaw,pitch){
 face.yaw=clamp(yaw,-1.19,1.19);face.pitch=clamp(pitch,-.79,.93);
 redraw()
}
for(const plate of plates){
 plate.addEventListener('pointerdown',e=>{
  if(active||e.button!==0)return;
  plate.setPointerCapture(e.pointerId);
  active={x:e.clientX,y:e.clientY,who:e.pointerId,start:{...face},moved:false};
  plate.classList.add('held');
 });
 plate.addEventListener('pointermove',e=>{
  if(!active||active.who!==e.pointerId)return;
  if(!active.moved&&hypot(e.clientX-active.x,e.clientY-active.y)<4)return;
  active.moved=true;
  const dx=(e.clientX-active.x)/max(138,plate.clientWidth),dy=(e.clientY-active.y)/max(138,plate.clientWidth);
  orbit(active.start.yaw+dx*2.66,active.start.pitch-dy*2.28)
 });
 const release=e=>{
  if(!active||active.who!==e.pointerId)return;
  const tap=!active.moved&&e.type==='pointerup';
  plate.classList.remove('held');active=null;
  if(tap)choose(plates.indexOf(plate));
  else redraw()
 };
 for(const type of ['pointerup','pointercancel','lostpointercapture'])plate.addEventListener(type,release);
 plate.onkeydown=e=>{
  const k=e.key;
  if(k==='Enter'||k===' '){e.preventDefault();choose(plates.indexOf(plate));return}
  if(k==='Home'){e.preventDefault();reset.click();return}
  if(!['ArrowUp','ArrowDown','ArrowLeft','ArrowRight'].includes(k))return;
  e.preventDefault();orbit(face.yaw+(k==='ArrowLeft'?-.14:k==='ArrowRight'?.14:0),face.pitch+(k==='ArrowUp'?.14:k==='ArrowDown'?-.14:0))
 }
}
reset.onclick=()=>{choose(0);Object.assign(face,origin);input.value=input.defaultValue;model(size(false))};
input.oninput=tone;
window.addEventListener('resize',()=>{clearTimeout(lastFrame);lastFrame=setTimeout(()=>model(size(false)),145)});
model(size(false));

// The second half of the figure. Order averaging is linear in the gains.
// Preserve the seven independent buffers, including the reference, for
// inspection before or after the animation. Never blend screen colours.
(()=>{
 const $=id=>document.getElementById(id);
 const stage=section.querySelector('.flightStage'),holders=plates.map(c=>c.parentElement);
 const title=masterPlate.querySelector('.wingName'),original=title.textContent;
 const help=$('specimenHelp'),status=$('flightStatus'),action=$('average');
 const facts=$('blendFacts'),key=$('readingKey'),cue=$('blendCue');
 const particles=$('scaleFlight'),layer=particles.getContext('2d');
 const motion=matchMedia('(prefers-reduced-motion:reduce)'),mobile=matchMedia('(max-width:740px)');
 const meanBar=textWeight[0];
 let phase='',pending=0,frame=0,time=0,stamp=0,focusCount=0,work,flight;
 const pct=x=>Number((x*100).toFixed(3))+'%';
 const stride=1.03,duration=1.28,finishAt=5*stride+duration+.14;
 const wideRoute=[1,2,3,4,5,6],tallRoute=[1,3,5,2,4,6];
 let route=wideRoute;
 // Convert the integer percentages to millionths. Summing these numerators
 // makes the recovered image exactly comparable with the separately computed
 // integral, even on a gamma-table boundary.
 function mean(amount){
  const a=+input.value/100,vector=[0,0,0];
  for(let j=0;j<6;j++){
   const weight=clamp(amount-j);
   if(!weight)break;
   const v=gains(studyOrders[route[j]],a);
   for(let c=0;c<3;c++)vector[c]+=round(v[c]*1e6)*weight
  }
  if(amount<1){
   const ref=gains('volume',a);
   return vector.map((v,c)=>v/1e6+ref[c]*(1-amount))
  }
  return vector.map(v=>v/(amount*1e6))
 }
 function bar(el,values){
  el.style.setProperty('--r',pct(values[0]));
  el.style.setProperty('--g',pct(values[1]));
  el.style.setProperty('--b',pct(values[2]))
 }
 function label(message,icon){
  action.querySelector('span').textContent=message;
  action.querySelector('use').setAttribute('href','#'+icon)
 }
 function mode(next){
  phase=next;
  if(phase)section.dataset.blend=phase;
  else delete section.dataset.blend;
  const suspended=phase==='paused',complete=phase==='result';
  if(complete)label('Show six orders','spread');
  else if(suspended)label('Resume average','play');
  else if(phase)label('Pause average','pause');
  else label('Average all six','gather');
  // Keep the comparison in the grid for stable caption height.
  key.setAttribute('aria-hidden',String(!!phase));
  cue.hidden=!phase;
  particles.hidden=!phase||complete;
  if(phase&& !complete)help.textContent='Combining the light at each pixel.';
  else help.textContent=complete?'Drag to rotate. Select a row to compare.':'Drag to rotate. Select an order to compare.';
 }
 function addBar(parent,name,order){
  const row=document.createElement(order?'button':'div'),tag=document.createElement('span'),b=document.createElement('div');
  row.className='weightRow';b.className='resultBar';
  if(order){
   row.type='button';
   row.setAttribute('aria-label','Compare '+name.split('').join(' then ')+' with the volume');
   row.onclick=()=>{
    const k=studyOrders.indexOf(name);
    restore();choose(k);controls[k].focus({preventScroll:true})
   };
   for(const letter of name){
    const el=document.createElement('b');el.className='pigment'+letter;el.textContent=letter;
    tag.append(el)
   }
  }else tag.textContent=name;
  for(let j=0;j<3;j++)b.append(document.createElement('i'));
  row.append(tag,b);parent.append(row);return b
 }
 const smallBars=studyOrders.slice(1).map(word=>addBar($('orderList'),word,true));
 const recovered=addBar($('pairBars'),'Average of six',false);
 const target=addBar($('pairBars'),'Volume',false);
 function paintMean(amount){
  if(!work||work.width!==w)work=contexts[0].createImageData(w,h);
  const values=mean(amount),[r,g,b]=values,pixels=work.data,base=frames[0].data;
  for(let m=0;m<count;m++){
   const k=indices[m],i=k*4,t=k*3;
   pixels[i]=display(vital[t],r);
   pixels[i+1]=display(vital[t+1],g);
   pixels[i+2]=display(vital[t+2],b);
   pixels[i+3]=base[i+3]
  }
  contexts[0].putImageData(work,0,0);
  bar(meanBar,values);
  bar($('meanTrack'),values);
  masterPlate.dataset.mean=values.join(',');
  masterPlate.dataset.count=amount.toFixed(5);
  return values
 }
 function result(){
  cancelAnimationFrame(frame);frame=0;
  flight=null;
  for(const side of holders.slice(1)){side.inert=true;side.style.visibility='hidden'}
  masterPlate.inert=false;
  particles.width=particles.height=1;
  mode('result');title.textContent='Average of six orders';
  plates[0].setAttribute('aria-label','Full-colour butterfly from six equally weighted pictures. Drag or use the arrow keys to rotate.');
  $('meanTitle').textContent='All six orders miss. Their average matches the volume.';
  help.textContent='Drag to rotate. Select a row to compare.';
  updateResult();
  facts.hidden=false;
  status.textContent=$('meanTitle').textContent+' '+$('meanLine').textContent;
 }
 function updateResult(){
  work=null;
  const avg=paintMean(6),a=+input.value/100;
  const ref=gains('volume',a);
  smallBars.forEach((b,i)=>bar(b,gains(studyOrders[i+1],a)));
  bar(recovered,avg);bar(target,ref);
  const share=pct(avg[0]);
  $('meanLine').textContent='Each colour comes first, second and last twice, giving it '+share+' of the weight.';
  plates[0].setAttribute('aria-description','The average and volume both give '+share+' to each colour.');
 }
 function unschedule(){clearTimeout(pending);pending=0}
 function restore(){
  unschedule();
  if(!phase)return;
  cancelAnimationFrame(frame);frame=0;
  flight=null;work=null;particles.width=particles.height=1;
  mode('');facts.hidden=true;
  delete masterPlate.dataset.mean;delete masterPlate.dataset.count;
  title.textContent=original;plates[0].setAttribute('aria-label',primaryName);
  for(let i=0;i<holders.length;i++){
   const el=holders[i];
   el.inert=false;el.style.removeProperty('visibility');el.style.removeProperty('--vanish');
   if(i)contexts[i].putImageData(frames[i],0,0)
  }
  bar(meanBar,gains('volume',+input.value/100));
  updateCompare();
  status.textContent='The volume and six individual orders are visible.'
 }
 // Reproject a sample of the actual forewing, hindwing, body and antenna
 // scales at the current viewing angle. Each grain retains its depth and
 // takes its colour from that order's own projected sample.
 function makeFlight(){
  const tall=mobile.matches,rand=seed32(871269);
  const V=camera(face.yaw,face.pitch,face.roll,7.36,w*1.655,w*.492,h*.513);
  frameObject(V);
  const dims=stage.getBoundingClientRect(),width=round(min(tall?920:1920,dims.width*2));
  const height=round(width*dims.height/dims.width);
  particles.width=width;particles.height=height;
  const cells=plates.map(plate=>{
   const v=plate.getBoundingClientRect();
   return {x:width*(v.left+v.width/2-dims.x)/dims.width,y:height*(v.top+v.height/2-dims.y)/dims.height,
           span:width*v.width/dims.width}
  });
  const marks=[],target=tall?4050:5700;
  const nu=upper.length/12,nl=lower.length/12;
  for(let n=0;n<target;n++){
   let index=floor(rand()*(2*nu+2*nl+trunk.length/12));
   const side=index>=2*(nu+nl)?0:index>=nu+nl?1:-1;
   if(side>0)index-=nu+nl;
   const data=!side?trunk:index<nu?upper:lower;
   const p=12*(!side?index-2*(nu+nl):data===upper?index:index-nu);
   const angle=!side?0:data===upper?face.fold:face.fold*.8+.11;
   const x=data[p],y=data[p+1],z=data[p+2];
   const [u,v,,depth]=V.project(side?side*(x*cos(angle)-z*sin(angle)):x,y,x*sin(angle)+z*cos(angle));
   const k=round(v)*w+round(u);
   if(k<=0||k>=w*h||!sums[k])continue;
   const U=u/w-.5,B=(v-.5*h)/w,edge=clamp(hypot(U,B)*2.16);
   const f=rand(),l=rand(),r=rand(),noise=rand()-.5;
   // Outside scales lift first. Their neighbours share one of four curls.
   marks.push({u:U,v:B,z:depth,p:k*4,delay:.24*(1-edge)+.15*f,
     duration:.725+.16*r,curl:floor(l*4)*1.42+r*.59,noise,alpha:.39+.59*f,
     size:.66+.95*r+.92*pow(l,7)})
  }
  const peel=new Float32Array(w*h);
  for(let j=0;j<count;j++){
   const k=indices[j],edge=clamp(hypot(k%w/w-.5,(floor(k/w)-.5*h)/w)*2.16);
   peel[k]=.24*(1-edge)+.15*rand()
  }
  const matter=layer.createImageData(width,height);
  const sides=contexts[1].createImageData(w,h);
  return {cells,tall,width,height,marks,peel,matter,sides}
 }
 // Pixel coverage for soft moving scales. The white page remains transparent
 // where no mark lands. This coloured trail has no role in averaging.
 function dab(im,x,y,radius,alpha,R,G,B){
  const {width,height}=im,buf=im.data;
  const ri=1/(radius*radius);
  const xa=max(0,Math.ceil(x-radius)),xb=min(width-1,floor(x+radius));
  const ya=max(0,Math.ceil(y-radius)),yb=min(height-1,floor(y+radius));
  for(let v=ya;v<=yb;v++){
   const vv=(y-v)*(y-v)*ri;
   for(let u=xa;u<=xb;u++){
    const a=1-vv-(x-u)*(x-u)*ri;
    if(a<=0)continue;
    const i=(v*width+u)*4,d=a*a*alpha,back=buf[i+3]*(1-d)/255,total=d+back;
    buf[i]=(R*d+buf[i]*back)/total;
    buf[i+1]=(G*d+buf[i+1]*back)/total;
    buf[i+2]=(B*d+buf[i+2]*back)/total;
    buf[i+3]=255*total
   }
  }
 }
 function shed(id,t){
  const {sides,peel}=flight,plate=holders[id];
  if(t>=.46){plate.style.visibility='hidden';return}
  const src=frames[id].data,pix=sides.data;
  // Remove individual scales from the outside in. Keep labels readable
  // until the corresponding wing begins to lift.
  for(let m=0;m<count;m++){
   const k=indices[m],i=k*4;
   pix[i]=src[i];pix[i+1]=src[i+1];pix[i+2]=src[i+2];
   pix[i+3]=src[i+3]*(1-clamp((t-peel[k])/.065))
  }
  contexts[id].putImageData(sides,0,0);
  plate.style.setProperty('--vanish',1-S(t,.082,.435))
 }
function stream(id,t){
  const {cells,marks,matter,tall,width,height}=flight;
  const dest=cells[0],source=cells[id],src=frames[id].data;
  const side=tall?(source.x-dest.x)/(width*.325):id%2?-1:1;
  const row=tall?(id%2?-1:1):floor((id-1)/2)-1;
  const hues=[null,[240,115,32],[220,33,133],[0,157,131],[118,171,4],[126,47,192],[30,96,209]];
  const [red,green,blue]=hues[id],unit=width/(tall?480:1200);
  for(let i=0;i<marks.length;i++){
   const m=marks[i],q=(t-m.delay)/m.duration;
   if(q<=0||q>=1)continue;
   const f=smooth(q),b=4*f*(1-f),u=1-f;
   const dx=source.x*u+dest.x*f,dy=source.y*u+dest.y*f;
   const span=source.span*u+dest.span*f;
   const phi=m.curl+6.35*q+.58*row;
   const coil=sin(phi),turn=cos(phi),swirl=.63+abs(m.noise);
   const condense=S(q,0,.34)*(1-S(q,.62,1));
   // A perspective bend brings the near grains up off the plane. Narrow
   // filaments open onto corresponding coloured points on the larger wing.
   const xShake=(tall?14:22)*swirl*turn+16*m.noise;
   const yShake=(tall?16:24)*swirl*coil+18*m.noise;
   const cx=tall?side*(53+15*row)*sin(PI*q)-row*21*cos(PI*1.8*q):side*(84+22*row*sin(PI*q));
   const cy=tall?62:row*(48-32*sin(q*TAU))-(row?14:37)*sin(q*PI);
   const z=b*(m.z*28+39*turn+18*coil+24*m.noise);
   const perspective=1/(1-z/(tall?880:1580));
   const x=dx+perspective*(m.u*span*(1-.91*condense)+unit*condense*(cx+xShake));
   const y=dy+perspective*(m.v*span*(1-.94*condense)+unit*condense*(cy+yShake));
   const size=clamp(unit*m.size*(.94+.31*turn*b)*perspective,1.04,5.2);
   const alpha=m.alpha*S(q,0,.057)*(1-S(q,.58,.975));
   const tint=.11+.57*b;
   dab(matter,x,y,size,alpha,lerp(src[m.p],red,tint),lerp(src[m.p+1],green,tint),lerp(src[m.p+2],blue,tint))
  }
 }
 function paint(t){
  if(t>=finishAt){result();return}
  const {matter}=flight;
  matter.data.fill(0);
  let amount=0;
  for(let j=0;j<route.length;j++){
   const id=route[j],local=t-stride*j;
   if(local<0)break;
   shed(id,local);
   if(local<duration)stream(id,local);
   amount+=S(local,.38,1.165)
  }
  layer.putImageData(matter,0,0);
  paintMean(amount);
  const step=Math.ceil(amount);
  if(step!==focusCount){
   title.textContent=step===0?original:step===1?'First order':'Averaging '+step+' orders';
   focusCount=step
  }
  const n=Math.min(6,Math.floor(t/stride)+1);
  const line='Adding '+studyOrders[route[n-1]].split('').join(' → ')+'   ·   '+n+' of 6';
  if($('meanLine').textContent!==line)$('meanLine').textContent=line;
 }
 function advance(now){
  if(phase!=='running')return;
  if(stamp)time+=min(.12,(now-stamp)/1000);
  stamp=now;paint(time);
  if(phase==='running')frame=requestAnimationFrame(advance)
 }
 function pause(){
  if(phase!=='running')return;
  cancelAnimationFrame(frame);mode('paused');stamp=0;
  status.textContent='Average paused. '+$('meanLine').textContent
 }
 function resume(){
  mode('running');frame=requestAnimationFrame(advance)
 }
 function start(auto=false){
  unschedule();
  if(phase||active||section.classList.contains('flying'))return;
  if(selected)choose(0);
  if(!auto){
   const view=stage.getBoundingClientRect();
   if(view.top<0||view.bottom>innerHeight)stage.scrollIntoView({behavior:motion.matches?'instant':'smooth',block:'center'})
  }
  route=mobile.matches?tallRoute:wideRoute;
  if(motion.matches){result();return}
  flight=makeFlight();
  time=stamp=0;focusCount=-1;
  for(const el of holders)el.inert=true;
  status.textContent='Taking the average of all six images in linear RGB.';
  $('meanTitle').textContent='Averaging the light from six pictures';
  mode('running');paint(0);frame=requestAnimationFrame(advance)
 }
 action.onclick=()=>{
  if(phase==='paused')resume();
  else if(phase==='running')pause();
  else if(phase==='result')restore();
  else start()
 };
 // An idle reader sees the whole sequence once. Touching the diagram or
 // opening its explanation leaves the six views available for inspection.
 section.addEventListener('ordersready',()=>{
  unschedule();
  if(motion.matches||document.hidden||section.querySelector('details[open]'))return;
  pending=setTimeout(()=>{
   pending=0;
   const rect=stage.getBoundingClientRect();
   if(!selected&&!active&&!document.hidden&&!motion.matches&&
      rect.top<innerHeight*.83&&rect.bottom>innerHeight*.17)start(true)
  },3800)
 });
 for(const event of ['pointerdown','focusin','keydown'])section.addEventListener(event,unschedule,true);
 reset.addEventListener('click',restore,true);
 $('replay').addEventListener('click',restore,true);
 input.addEventListener('input',()=>{unschedule();if(phase&&phase!=='result')restore()},true);
 section.addEventListener('gainschange',()=>{
  if(phase==='result')updateResult();
  else if(phase){
   // A resize can change the camera's sampling grid and the stage aspect.
   work=null;flight=makeFlight();paint(time)
  }
 });
 section.addEventListener('keydown',ev=>{
  if(ev.key==='Escape'&&phase){restore();action.focus({preventScroll:true})}
 });
 if('IntersectionObserver'in window){
  new IntersectionObserver(rows=>{
   if(rows[0].isIntersecting)return;
   unschedule();pause()
  }).observe(stage)
 }
 window.addEventListener('beforeprint',restore);
 document.addEventListener('visibilitychange',()=>{if(document.hidden){unschedule();pause()}});
 document.addEventListener('click',e=>{
  if(e.target.closest('a')){unschedule();pause()}
 },true);
 motion.addEventListener('change',()=>{
  unschedule();if(motion.matches&&phase&&phase!=='result')result()
 });
 function openAverage(){
  if(location.hash!=='#average')return;
  if(section.classList.contains('flying'))reset.click();
  if(phase)restore();
  stage.scrollIntoView({block:'center',behavior:'instant'});
  start(true)
 }
 window.addEventListener('hashchange',openAverage);
 document.querySelectorAll('a[href="#average"]').forEach(a=>a.addEventListener('click',event=>{
  if(event.button||event.altKey||event.metaKey||event.ctrlKey||event.shiftKey)return;
  event.preventDefault();
  if(location.hash!=='#average')history.pushState(null,'','#average');
  openAverage()
 }));
 if(location.hash==='#average')window.addEventListener('load',()=>requestAnimationFrame(openAverage));
})();

})();
