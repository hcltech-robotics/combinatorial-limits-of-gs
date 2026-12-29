/* Replay of the recorded study. The browser displays certified decisions.
   Moving a convex weight is an exploratory numerical calculation only. */
(() => {
  'use strict';
  const $ = id => document.getElementById(id);
  const root = $('capture');
  if (!root) return;
  const q = new URLSearchParams(location.search);
  const coord = (key, fallback, origin) => {
    const v = Number(q.get(key));
    return Number.isInteger(v) && v >= origin && v < origin+64 ? v : fallback;
  };
  const records = {}, pending = new Set();
  let x = coord('x',189,158), y = coord('y',238,208), view = q.get('view') === 'B' ? 'B' : 'A';
  let active, overlay = false;
  const views = Array.from(root.querySelectorAll('[data-view-choice]'));
  const presets = Array.from(root.querySelectorAll('[data-point]'));
  const rows = Array.from(root.querySelectorAll('.rayTally tbody tr'));
  const clips = Array.from(root.querySelectorAll('[data-cut]'));
  const image = $('rayMapImage'), pad = $('rayPick'), slider = $('mixSlider');
  const bound = (v,up) => {
    // A directed decimal display, with an extra guard at the 9th place.
    const n = up ? Math.ceil(v*1e9)+1 : Math.floor(v*1e9)-1;
    return (n/1e9).toFixed(9);
  };
  function say(message) {
    $('rayLoad').hidden=!message;
    $('rayLoad').textContent=message;
  }
  function loadView() {
    if (records[view]) { render(); return; }
    if (pending.has(view)) return;
    const key=view;
    say('Loading the recorded rays…');
    pending.add(key);
    const script=document.createElement('script');
    script.src='rays/'+key+'.js';
    script.onerror=()=>{
      pending.delete(key);
      if (view===key) {
        say('Unable to open the ray records. Choose the view again to retry.');
        $('rayReadout').hidden=true;
      }
    };
    document.head.appendChild(script);
  }
  window.orderedRayData=(key,data)=>{
    if(!['A','B'].includes(key)||data.length!==4096) throw Error('Invalid capture');
    records[key]=data;
    pending.delete(key);
    if(key===view) render();
  };
  function pickView(v) {
    view=v;
    views.forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.viewChoice===v)));
    image.src='rays/'+v+'-map.png';
    image.alt='Joint minimum counts in view '+v+'. Purple needs one extra piece. Orange and teal need two.';
    $('nK0').textContent=view==='A'?'2,256':'2,255';
    $('nK1').textContent=view==='A'?'1,687':'1,688';
    active=null;
    $('rayReadout').hidden=true;
    $('rayAddress').textContent='View '+v+' · ('+x+', '+y+')';
    $('rayOutcome').textContent='';
    $('rayWhy').textContent='';
    rows.forEach(r=>r.classList.remove('isPicked'));
    loadView();
  }
  function word(sequence, host, dups=[]) {
    host.replaceChildren();
    sequence.forEach(id=>{
      const mark=document.createElement('span');
      mark.textContent=String(id);
      const n=dups.indexOf(id);
      if(n>=0)mark.className=n===0?'dup':'dup2';
      host.append(mark,document.createTextNode(' '));
    });
  }
  const digit = (rgb,k=6) => rgb.map(v=>v.toFixed(k)).join(', ');
  const encode = v => Math.round(Math.max(0,Math.min(1,v<=.0031308 ? 12.92*v : 1.055*Math.pow(v,1/2.4)-.055))*255);
  function valueTable(r,trial) {
    const lines=[['Volume',r.t],['Stock',r.d],['Matched order',r.m],['Selective',r.s],['Hybrid',r.g],['Stack',r.y]];
    if(r.z) lines.push([trial?'Trial blend':'Blend', trial || [0,1,2].map(i=>r.z.reduce((s,z)=>s+z[1]*z[2][i],0))]);
    const holder=$('rayValues');
    holder.replaceChildren();
    for(const [title,values] of lines){
      const line=document.createElement('tr');
      const label=document.createElement('th');
      const mark=document.createElement('span');
      mark.className='rgbSwatch';
      mark.style.backgroundColor='rgb('+values.map(encode).join(',')+')';
      label.scope='row'; label.append(mark,document.createTextNode(title));
      line.append(label);
      for(const v of values) {
        const td=document.createElement('td'); td.textContent=v.toFixed(6); line.append(td);
      }
      holder.append(line);
    }
  }
  function mix(w,verified=false) {
    if(!active||active.b!==2) return;
    const [left,right]=active.z;
    const trial=left[2].map((x,k)=>x*w+right[2][k]*(1-w));
    const err=Math.max(...trial.map((v,k)=>Math.abs(v-active.t[k])));
    slider.value=String(w);
    slider.style.setProperty('--f',w*100+'%');
    $('mixPercent').textContent=(100*w).toFixed(5)+'%';
    slider.setAttribute('aria-valuetext',$('mixPercent').textContent+' on first order');
    $('mixResult').textContent=verified ?
      'Verified blend. Its maximum channel error is at most '+bound(active.error[1],true)+'.' :
      'Numerical trial. RGB ('+digit(trial)+') gives an estimated error of '+err.toFixed(8)+'. The proof above uses the recorded weight.';
    valueTable(active,verified?null:trial);
  }
  function recipe(r) {
    const dups=r.f?Object.keys(r.f).map(Number):[];
    word(r.stack,$('rayStack'),dups);
    $('frontList').replaceChildren();
    const keys=[...new Set(r.stack)];
    for(const i of dups){
      const orig=r.alpha[keys.indexOf(i)],a=r.f[i],b=(orig-a)/(1-a);
      const p=document.createElement('p');
      p.textContent='Label '+i+' · original opacity '+orig.toFixed(6)+' · front '+a.toFixed(6)+' · back '+b.toFixed(6);
      $('frontList').append(p);
    }
    $('blendWords').replaceChildren();
    if(!r.z)$('blendWords').textContent='The stack above is a single whole order.';
    for(const [ids,weight] of r.z||[]){
      const p=document.createElement('p'),t=document.createElement('b'),s=document.createElement('span');
      t.textContent=(100*weight).toFixed(5)+'%';
      s.className='rayWord';
      word(ids,s);
      p.append(t,s); $('blendWords').append(p);
    }
    $('mixLab').hidden=r.b!==2;
    if(r.b===2)mix(r.z[0][1],true);
    else valueTable(r,null);
    const [depth,leaves]=r.proof;
    const lower=r.k===1?'all whole orders':r.b===3?'every blend of two orders':'every stack with one extra piece';
    $('rayCover').textContent=(r.k ?
      'The exclusion covers '+lower+' in '+leaves+' cases, fixing the relative order of at most '+depth+' labels per case. ' :
      'A whole order meets the tolerance. No lower exclusion is needed. ')+
      'The matched order retains stock’s sorting and completes the accepted list. The selective and hybrid rows show separate online renderings. The swatch errors use rounded RGB values. Displayed colours and opacities are rounded.';
  }
  function render(){
    const u=x-158,v=y-208;
    $('rayMap').style.setProperty('--rx',(u+.5)/64*100+'%');
    $('rayMap').style.setProperty('--ry',(v+.5)/64*100+'%');
    presets.forEach(btn=>btn.setAttribute('aria-pressed',String(btn.dataset.point===x+','+y)));
    if(!records[view]){loadView();return}
    say('');
    const a=active=records[view][64*v+u];
    const level=a.k===0?0:a.k===1?1:a.b===2?2:3;
    rows.forEach((r,i)=>r.classList.toggle('isPicked',i===level));
    $('rayReadout').hidden=false;
    const label='View '+view+' · ('+x+', '+y+') · '+a.n+' labels';
    $('rayAddress').textContent=label;
    $('rayWhere').textContent=label;
    $('rayOutcome').textContent=['No extra pieces · One order','One extra piece · Two orders','Two extra pieces · Two orders','Two extra pieces · Three orders'][level];
    $('rayWhy').textContent=[
       'One whole order meets the tolerance. The stock order may still miss.',
       'Every whole order fails. Splitting one label puts enough colour on both sides of the intervening layers.',
       'Every single split fails. The two successful orders move more than one label.',
       'No blend of two orders works. A single stack with two split labels also reaches the target tolerance.'
    ][level];
    for (const [title,c] of [['Stock',a.d],['Target',a.t],['Hybrid',a.g]]) {
      $('sw'+title).style.backgroundColor='rgb('+c.map(encode).join(',')+')';
      if(title!=='Target') {
        const err=Math.max(...c.map((n,i)=>Math.abs(n-a.t[i])));
        $(title.toLowerCase()+'Diff').textContent='Error ≈ '+err.toFixed(5);
      }
    }
    $('stackBound').textContent=bound(a.error[0],true);
    $('blendBound').textContent=bound(a.error[1],true);
    $('whyBound').textContent=['Whole order','Whole-order lower bound','One-split lower bound','Two-order lower bound'][level];
    $('rejectBound').textContent=a.k?bound(a.error[2],false):'Sufficient';
    const link=new URL(location.href);
    link.search='';link.searchParams.set('view',view);link.searchParams.set('x',x);link.searchParams.set('y',y);
    link.hash='ray-map';
    $('rayPermalink').href=link.href;
    for (const c of clips) {
      link.searchParams.set('view',c.dataset.cut);
      c.href=link.href;
    }
    recipe(a);
  }
  function choose(j,k) {
    x=Math.min(221,Math.max(158,j)); y=Math.min(271,Math.max(208,k));
    render();
  }
  function at(e){
    const box=pad.getBoundingClientRect();
    choose(Math.floor(64*(e.clientX-box.left)/box.width)+158,Math.floor(64*(e.clientY-box.top)/box.height)+208);
  }
  pad.addEventListener('pointerdown',e=>{
    if(e.isPrimary&&e.button===0){pad.focus({preventScroll:true});at(e);overlay=e.pointerType==='mouse';if(overlay)pad.setPointerCapture(e.pointerId)}
  });
  pad.addEventListener('pointermove',e=>{if(overlay&&(e.buttons&1))at(e)});
  pad.addEventListener('lostpointercapture',()=>{overlay=false});
  pad.addEventListener('keydown',event=>{
    const delta={ArrowLeft:[-1,0],ArrowRight:[1,0],ArrowUp:[0,-1],ArrowDown:[0,1]}[event.key];
    if(!delta)return;event.preventDefault();
    const scale=event.shiftKey?8:1;
    choose(x+delta[0]*scale,y+delta[1]*scale);
  });
  for(const b of views)b.addEventListener('click',()=>pickView(b.dataset.viewChoice));
  for(const b of presets)b.addEventListener('click',()=>choose(...b.dataset.point.split(',').map(Number)));
  $('thresholdLink').addEventListener('click',e=>{
    if(e.metaKey||e.ctrlKey||e.altKey||e.shiftKey)return;
    e.preventDefault();choose(170,209);$('ray-map').scrollIntoView({block:'start'});
  });
  slider.addEventListener('input',()=>mix(slider.valueAsNumber));
  for(const b of root.querySelectorAll('[data-mix]'))b.addEventListener('click',()=>{
    if(!active||!active.z)return;
    const reset=b.dataset.mix==='reset';
    mix(reset?active.z[0][1]:Number(b.dataset.mix),reset);
  });
  const crops=root.querySelector('.rayViews');
  function locatePoint(e,c) {
    const box=c.getBoundingClientRect();
    const coord=(p,offset,span)=>Math.max(0,Math.min(63,Math.floor(64*(p-offset)/span)));
    return [coord(e.clientX,box.left,box.width),coord(e.clientY,box.top,box.height)];
  }
  for(const c of clips){
    c.addEventListener('pointermove',e=>{
      if(e.pointerType!=='mouse')return;
      const [u,v]=locatePoint(e,c);
      crops.style.setProperty('--ux',100*(u+.5)/64+'%');
      crops.style.setProperty('--uy',100*(v+.5)/64+'%');
      crops.classList.add('aim');
    });
    c.addEventListener('pointerleave',()=>crops.classList.remove('aim'));
    c.addEventListener('click',e=>{
      if(e.metaKey||e.ctrlKey||e.altKey||e.shiftKey)return;
      e.preventDefault();
      if(e.detail>0){
        const [u,v]=locatePoint(e,c);
        x=158+u;y=208+v;
      }
      pickView(c.dataset.cut);
      $('ray-map').scrollIntoView({block:'start',behavior:'instant'});
      pad.focus({preventScroll:true});
    });
  }
  function init(){pickView(view)}
  if(!('IntersectionObserver' in window)||location.hash==='#ray-map'||location.hash==='#rayRecipe')init();
  else{
    const observer=new IntersectionObserver(es=>{
      if(es.some(e=>e.isIntersecting)){observer.disconnect();init()}
    },{rootMargin:'640px'});
    observer.observe($('rayExplorer'));
  }
})();
