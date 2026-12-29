(()=>{
/* Original procedural illustration. World coordinates are right, down, towards the lens.
   All scenery, optical parts and scales are functions of absolute film time. */
"use strict";
const cv=document.getElementById("picture");
const cx=cv.getContext("2d",{alpha:false,desynchronized:false,willReadFrequently:false});
const W=1920,H=1080,PI=Math.PI,TAU=PI*2,{cos,sin,abs,sqrt,exp,pow,hypot,max,min,floor,round}=Math;
const clamp=(v,a=0,b=1)=>min(b,max(a,v)),lerp=(a,b,t)=>a+(b-a)*t;
function seed32(k){return function(){k=(k+0x6D2B79F5)|0;let a=k;a=Math.imul(a^a>>>15,1|a);a^=a+Math.imul(a^a>>>7,61|a);return((a^a>>>14)>>>0)/4294967296}}
const sc=(t,a,b)=>clamp((t-a)/(b-a)), smooth=x=>x*x*(3-2*x),S=(t,a,b)=>smooth(sc(t,a,b));

// Solve cubic-bezier(0.4,0,0.2,1) once per clocked move.
function E(t,a,b){let p=sc(t,a,b),u=p;if(p===0||p===1)return p;
 for(let i=0;i<5;i++)u=clamp(u-(u*(1.2+u*(-1.8+1.6*u))-p)/(1.2+u*(-3.6+4.8*u)));return smooth(u)}
function key(t,arr){
 for(let i=1;i<arr.length;i++){if(t<arr[i][0]){let [a,u]=arr[i-1],[b,v,e=E]=arr[i];return lerp(u,v,e(t,a,b))}}
 return arr[arr.length-1][1]
}
const mix=(a,b,f)=>[lerp(a[0],b[0],f),lerp(a[1],b[1],f),lerp(a[2],b[2],f)];
const rgb=(c,a=1)=>'rgba('+round(c[0])+','+round(c[1])+','+round(c[2])+','+clamp(a)+')';
const R=[255,64,51], B=[49,132,255], G=[62,232,158], K=[47,55,74], V=[193,112,255], INK=[246,248,247];
let scale=1;
function sheet(w,h){let s=document.createElement("canvas");s.width=w;s.height=h;return s}
function gradient(g,c){for(let i=0;i<c.length;i++){const e=c[i];if(Array.isArray(e))g.addColorStop(e[0],e[1]);else g.addColorStop(i/(c.length-1),e)}return g}
function wash(x,y,w,h,fills,tilt=0,c=cx){
 if(w<=0||h<=0)return;c.save();c.translate(x,y);c.rotate(tilt);c.scale(w,h);
 c.fillStyle=gradient(c.createRadialGradient(0,0,0,0,0,1),fills);c.fillRect(-1,-1,2,2);c.restore()
}
function shine(x,y,w,h,col,amount=1,tilt=0,c=cx){
 wash(x,y,w,h,[rgb(col,amount),[.35,rgb(col,.48*amount)],[.7,rgb(col,.12*amount)],rgb(col,0)],tilt,c)
}
function line(x,y,u,v,colour,width=2,c=cx){c.beginPath();c.moveTo(x,y);c.lineTo(u,v);c.lineWidth=width;c.strokeStyle=colour;c.stroke()}
function oval(x,y,w,h,fill,stroke,sw=1,c=cx){
 c.beginPath();c.ellipse(x,y,max(0,w),max(0,h),0,0,TAU);if(fill){c.fillStyle=fill;c.fill()}if(stroke){c.lineWidth=sw;c.strokeStyle=stroke;c.stroke()}
}
function label(txt,x,y,size=50,col='#fff',opacity=1,weight=510){
 if(opacity<=.001||!txt)return;
 cx.save();cx.globalAlpha*=clamp(opacity);cx.font=weight+' '+size+'px Inter, sans-serif';
 cx.textAlign='center';cx.textBaseline='middle';cx.letterSpacing=(-.031*size)+'px';cx.fillStyle=col;
 cx.shadowBlur=13*scale;cx.shadowColor='#020615';cx.shadowOffsetY=2*scale;cx.fillText(txt,x,y);cx.restore()
}
function filmGrain(){
 const g=sheet(384,384),ctx=g.getContext('2d'),d=ctx.createImageData(384,384),z=seed32(50438);
 for(let i=0;i<d.data.length;i+=4){let f=(z()+z()-1);d.data[i]=d.data[i+1]=d.data[i+2]=f>0?242:3;d.data[i+3]=abs(f)*(f>0?6:21)}
 ctx.putImageData(d,0,0);return cx.createPattern(g,'repeat')
}
const grain=filmGrain();
const air=(()=>{const rng=seed32(28);return Array.from({length:382},(_,i)=>[rng()*2300-200,rng()*1260-160,rng(),rng()*TAU,rng()*2+.5])})();
function world(t,wing=0,dx=0){
 scale=cv.width/W;cx.setTransform(scale,0,0,scale,0,0);cx.globalAlpha=1;cx.globalCompositeOperation='source-over';
 cx.fillStyle=gradient(cx.createLinearGradient(320,0,1210,1170),['#0a1a2b','#081222','#060a15','#030611']);cx.fillRect(0,0,W,H);
 const p=sin(.21*t),q=cos(.16*t);
 // Broad strip light spilling into atmospheric haze, behind the focal plane.
 shine(420+90*p+dx,-90,1230,1020,[71,147,170],.22+.24*wing,-.5);
 shine(1640+40*q,340+65*p,820,760,[71,54,130],.28-.18*wing);
 shine(1230+dx,370+120*p,1090,820,[19,59,101],.24);
 shine(1860-120*p+dx,120,920,740,[219,117,79],.26*wing);
 cx.save();cx.globalCompositeOperation='lighter';
 for(let j=0;j<4;j++){
  let w=65+j*72;
  shine(265+j*115+dx,10,w,1400,[108,167,193],(.013+.013*wing)*(.7+.3*sin(t*.36+j)),.61+.03*j)
 }
 for(let i=0;i<air.length;i++){
  let [x,y,z,a,size]=air[i];x+=dx*(.12+.8*z)+44*sin(t*.129*z+a)+32*p*z;y+=50*cos(t*.21*z+a)-45*z*p;
  let alpha=(.08+.22*wing)*(.56+.44*sin(t*.7+a))*(.55+.45*z);
  if(i<29){
   let radius=6+pow(z,2)*61;
   let c=x>1350&&wing>.1?[233,148,88]:[122,192,230];
   shine(x,y,radius*1.7,radius*1.7,c,alpha*.28);
   oval(x,y,radius,radius,rgb(c,alpha*.16),rgb(c,alpha*.17),1.5)
  }else{
   let r=size*(.32+z*z*1.45);
   oval(x,y,r*.85,r,rgb([169,215,235],alpha));
   if(i%7===0)shine(x,y,r*5,r*5,[174,230,255],alpha*.4)
  }
 }
 cx.restore()
}
function finish(ink=true){
 cx.save();cx.setTransform(scale,0,0,scale,0,0);
 cx.fillStyle=grain;cx.fillRect(0,0,W,H);
 wash(965,450,1320,938,['#01041000',[.57,'#01041002'],'#010410a6']);
 if(ink){cx.fillStyle=gradient(cx.createLinearGradient(0,778,0,H),['#01040e00','#01051179','#01040ea2']);cx.fillRect(0,778,W,302)}
 cx.restore()
}
/* A perspective camera used for the body, the individual soft scales and the bench. */
function camera(yaw,pitch,roll,dist,focal=2090,ox=960,oy=452,tx=0,ty=0,tz=0){
 let c=cos(yaw),s=sin(yaw),m=cos(pitch),n=sin(pitch),u=cos(roll),v=sin(roll);
 let a=u*c-v*n*s,b=-v*m,d=u*s+v*n*c,e=v*c+u*n*s,f=u*m,g=v*s-u*n*c,h=-m*s,i=n,j=m*c;
 return {a,b,d,e,f,g,h,i,j,dist,focal,ox,oy,tx,ty,tz,project(x,y,z){
  x-=tx;y-=ty;z-=tz;let depth=h*x+i*y+j*z,k=focal/(dist-depth);
  return [ox+k*(a*x+b*y+d*z),oy+k*(e*x+f*y+g*z),k,depth]
 }}
}
/* The viewing axis runs from the near point on the left to the far point
   on the right. Project the rims of turned optical parts into the same camera. */
const glassPalette={R,B,G,K,V,L:INK};
const baseMetal=[118,152,180],nearWhite=[245,249,255];
const glints=(()=>{let r=seed32(122);return Array.from({length:184},()=>[r()*TAU,sqrt(r()),r(),r()])})();
function projectRim(camera,x,y,z,r,angle=0){
 const at=camera.project(x,y,z),l=camera.project(x-r*sin(angle),y,z+r*cos(angle)),q=camera.project(x+r*sin(angle),y,z-r*cos(angle));
 const t=camera.project(x,y-r,z),b=camera.project(x,y+r,z);
 let ax=(l[0]-q[0])*.5,ay=(l[1]-q[1])*.5,bx=(b[0]-t[0])*.5,by=(b[1]-t[1])*.5;
 let ox=(l[0]+q[0])*.5,oy=(l[1]+q[1])*.5+(b[1]+t[1])*.5-at[1];
 return {ox,oy,ax,ay,bx,by,w:hypot(ax,bx),h:hypot(ay,by),
  point:(a,v=1)=>[ox+v*(ax*cos(a)+bx*sin(a)),oy+v*(ay*cos(a)+by*sin(a))],
  basis(c=cx){c.transform(ax,ay,bx,by,ox,oy)}}
}
function pathRim(rim,r=1,from=0,to=TAU,c=cx,move=true){
 let steps=max(16,Math.ceil(abs(to-from)*24));
 for(let m=0;m<=steps;m++){
  let a=from+(to-from)*m/steps,u=r*cos(a),v=r*sin(a),x=rim.ox+rim.ax*u+rim.bx*v,y=rim.oy+rim.ay*u+rim.by*v;
  if(m===0&&move)c.moveTo(x,y);else c.lineTo(x,y)
 }
}
function edge(rim,r,col,w=1,a=0,b=TAU,c=cx){
 c.beginPath();pathRim(rim,r,a,b,c);c.strokeStyle=col;c.lineWidth=w;c.stroke()
}
function wall(back,front,col,opaque=false){
 cx.beginPath();pathRim(back,1,-PI*.5,PI*.5);pathRim(front,1,PI*.5,-PI*.5,cx,false);cx.closePath();
 let x=back.ox,y=back.oy,h=back.h,shine=mix(col,nearWhite,.84),dark=mix(col,[0,5,14],.89);
 cx.fillStyle=gradient(cx.createLinearGradient(x,y-h,x,y+h),[
  rgb(shine,.9),[.035,rgb(col,.95)],[.085,rgb(dark,.96)],[.205,rgb(col,.89)],[.237,rgb(shine,.95)],
  [.27,rgb(col,.87)],[.4,rgb(dark,opaque?1:.85)],[.62,rgb(col,opaque?1:.64)],[.8,rgb(dark,.95)],
  [.935,rgb(col,.93)],[.982,rgb(shine,.88)],rgb(dark,.98)]);
 cx.fill()
}
function disc(view,x,y,z,r,col,t,opt={}){
 const {alpha=1,angle=0,width=.081,strength=1,neutral=false}=opt;
 if(alpha<.002||r<=.0001)return;
 let off=width/2,front=projectRim(view,x-off*cos(angle),y,z-off*sin(angle),r,angle);
 let back=projectRim(view,x+off*cos(angle),y,z+off*sin(angle),r,angle);
 const [u,v,p]=view.project(x,y,z);
 let bright=mix(col,[255,255,251],.83),bright2=mix(col,[221,247,255],.42),deep=mix(col,[3,8,22],.77);
 let motion=.5+.5*sin(1.07*t+.58*x);
 let fine=clamp(r*p/200,.43,1.5);
 cx.save();cx.globalAlpha*=clamp(alpha);
 let sw=front.w,sh=front.h;
 if(!neutral){
  cx.save();cx.globalCompositeOperation='lighter';shine(u,v,sw*2.3,sh*1.62,col,.12*strength);
  shine(u,v+sh+7,sw*1.6,19,col,.09*strength);cx.restore()
 }
 edge(back,1,rgb(bright2,.84),1.5*fine);edge(back,.971,rgb(col,.7),4*fine);
 wall(back,front,col);
 cx.save();
 front.basis();
 oval(0,0,1,1,rgb(deep,neutral?.22:.29));cx.clip();
 // Edge tint, dark absorption band and the soft projected footprint.
 wash(0,0,1,1,[rgb(col,(neutral?.16:.81)*strength),[.29,rgb(col,(neutral?.09:.65)*strength)],[.73,rgb(col,.165*strength)],[.885,rgb(deep,.37)],[.965,rgb(col,.58)],[.98,rgb(bright,.72)],rgb(col,.78)]);
 shine(.01,0,.54,.53,col,.56*strength);
 wash(-.37,-.8,1.23,.89,[rgb(bright,.36),rgb(bright,.09),rgb(bright,0)],-.14);
 // Two reflected windows move continuously across the convex surface.
 let u0=-.62+.38*motion+.09*x;
 let gl=cx.createLinearGradient(u0-1,-.54,u0+1,.16);
 cx.fillStyle=gradient(gl,['#cfe7ff00',[.31,'#cfe7ff00'],[.343,'#cfe7ff14'],[.35,'#feffff45'],
  [.37,'#ffffff0b'],[.42,'#ffffff26'],[.475,'#ffffff05'],[.48,'#ffffff38'],[.495,'#ffffff04'],[.72,'#f2f5ff00'],[.81,'#e4fdff1e'],[.82,'#b1eeff09'],'#cfe7ff00']);
 cx.fillRect(-1,-1,2,2);
 // Grazing dark reflection and caustic.
 cx.beginPath();cx.moveTo(-1,.68);cx.bezierCurveTo(-.5,.12,.42,-.13,1.2,.18);cx.lineTo(1.2,1.2);cx.lineTo(-1,1.2);cx.closePath();
 cx.fillStyle=gradient(cx.createLinearGradient(0,.17,0,.94),['#070e2620','#0611216b',rgb(col,.42)]);cx.fill();
 cx.save();cx.globalCompositeOperation='lighter';
 shine(.10,.885,.63,.088,bright2,.32,-.08);
 shine(.55,-.799,.44,.044,bright,.5,.55);
 for(let i=0;i<glints.length;i++){
  let [a,d,q,l]=glints[i];
  let ink=clamp((.6+.45*sin(a*4+t*1.3))*q);
  oval(d*cos(a),d*sin(a),.003+.007*l,.001+.0029*l,rgb(bright,ink*.41))
 }
 cx.restore();cx.restore();
 // The visible outline stays hairline-sharp under camera motion.
 edge(front,1,rgb(bright,.76),1.35*fine);
 edge(front,.993,rgb(col,.87),1.7*fine);
 edge(front,.973,rgb(bright,.51),1.3*fine);
 edge(front,.942,rgb(bright,.43),.86*fine);
 edge(front,.903,rgb(bright,.16),.9*fine);
 edge(front,.982,rgb(bright,.89),2.6*fine,-2.9,-2.34+.6*motion);
 edge(front,.992,rgb(bright,.82),2.4*fine,-1.63,-1.04+.34*motion);
 edge(front,.989,rgb(bright,.81),1.9*fine,1.42,1.91);
 for(let h=0;h<90;h++){
  let a=h*TAU/90+.06*t,from=front.point(a,.932),to=front.point(a,h%9?.941:.958);
  line(...from,...to,rgb(bright,h%9?.26:.52),.86*fine)
 }
 let px=front.point(-1.21+.32*motion,.99);
 cx.save();cx.globalCompositeOperation='lighter';
 shine(...px,69*fine,6*fine,bright,.65,.17);shine(...px,20*fine,18*fine,bright,.63);
 shine(...front.point(1.46,.99),38*fine,13*fine,col,.54,-.15);
 cx.restore();cx.restore();
 return front
}
function lens(view,x,t,r=.37){
 let rim=projectRim(view,x,0,0,r),unit=view.project(x,0,0)[2];
 cx.save();
 let lit=baseMetal;
 let seq=[[0,r],[-.036,r],[-.052,r*.98],[-.09,r],[-.15,r],[-.21,r*.9],[-.245,r*.88],[-.32,r*.86],[-.38,r*.92],[-.46,r*.92],[-.5,r*.78],[-.72,r*.77]];
 let pre=rim;
 for(let z=0;z<seq.length;z++){
  let [off,rad]=seq[z],face=projectRim(view,x+off,0,0,rad);
  if(z)wall(pre,face,z===3?[189,141,90]:z===8?baseMetal:[40,54,71],true);
  edge(face,1,'#0b1320',2);edge(face,.989,z===3?'#f6cb94':'#a9ccea88',1,-1.57,1.57);pre=face
 }
 for(let j=0;j<11;j++)edge(projectRim(view,x-.245-j*.008,0,0,r*.88),1,'#0d1728cf',1.3,-1.56,1.56);
 cx.beginPath();pathRim(rim);cx.fillStyle='#030b17';cx.fill();
 for(let q=0;q<4;q++)edge(rim,1-q*.075,q===0?'#dbecf8':'#536880',q===0?2:1);
 disc(view,x+.008,0,0,r*.73,[63,177,208],t,{strength:.81,width:.016,neutral:true});
 let p=view.project(x,0,0);cx.globalCompositeOperation='lighter';
 shine(p[0],p[1],unit*.27,unit*.31,[154,233,255],.45);cx.restore()
}

function ray(view,t,start,end,alpha,ink,extent,pulse){
 const a=view.project(start,0,0),b=view.project(end,0,0);
 cx.save();cx.setLineDash(pulse?[]:[9,6]);
 line(a[0],a[1],b[0],b[1],pulse?'#4e3c6985':'#65547dbf',pulse?2.1:3);
 cx.restore()
}
function benchView(t,oy=385,yaw=.45,pitch=.091,roll=-.038,zoom=1){
 return camera(yaw,pitch,roll,14,2940*zoom,1005+sin(.43*t)*28,oy)
}

function ground(t,view,arr){
 scale=cv.width/W;cx.setTransform(scale,0,0,scale,0,0);
 cx.fillStyle="#fff";cx.fillRect(0,0,W,H);
 for(const el of arr){
  let [x,y]=view.project(el.x,1.28,el.z||0);
  shine(x,y,315,51,[50,32,65],.105*(el.alpha??1),-.065);
  shine(x,y,116,22,el.col,.17*(el.alpha??1),-.065)
 }
}
function opticalStack(t,view,items,opt={}){
 let near=opt.near??-2.94,far=opt.far??3.79;
 if(!opt.layer)ground(t,view,items);
 if(!opt.noLens)lens(view,near,t,.34);
 ray(view,t,near,far,.75,INK,opt.extent??1,false);
 let sorted=items.slice().sort((a,b)=>view.project(b.x,b.y||0,b.z||0)[3]-view.project(a.x,a.y||0,a.z||0)[3]);
 sorted.reverse();
 for(let obj of sorted){
  let {x,y=0,z=0,r=1.02,col,alpha=1}=obj;
  disc(view,x,y,z,r,col,t,obj)
 }
 ray(view,t,near,far,.48,INK,opt.extent??1,true);
 for(let obj of items){
  let {x,y=0,z=0,col,txt,alpha=1,tagAlpha=1,r=1.02}=obj;
  if(txt&&tagAlpha>0){
   let [u,v,k]=view.project(x,y,z),y0=v+k*r;
   label(txt,u,y0+(obj.labelDy??60),obj.size??49,rgb(mix(col,INK,.77)),tagAlpha*alpha)
  }
 }
}

window.paintOptics=function(blue,split,opacity){
 const t=4.42+1.5*blue+1.2*split;
 const k=4*blue*(1-blue)*(1-split),s=split*(1-split)*4;
 const sight=benchView(t,464,.47+.087*Math.sin(t),.096,-.024,1.19);
 const first=1-opacity/2,last=(1-opacity)/first;
 const tint=a=>.26+1.12*a;
 const R1={x:lerp(-1.21+blue*2.57,-1.87,split),y:k*.46,z:k,angle:.21*k,col:R,r:1.14,width:.06+.08*opacity*(1-split/2),strength:tint(lerp(opacity,1-first,split))};
 const B1={x:lerp(1.36-2.57*blue,0,split),y:-.48*k-.36*s,z:-k*1.21,angle:-.21*k,col:B,r:1.14,width:.06+.08*opacity,strength:tint(opacity)};
 const R2={x:lerp(R1.x,1.91,split),y:.58*s,z:s,angle:s*.16,col:R,alpha:clamp(3*split),r:1.14,width:.06+.08*(1-last),strength:tint(1-last)};
 opticalStack(t,sight,[R1,B1,R2],{near:-2.97,far:3.46});
};

})();
