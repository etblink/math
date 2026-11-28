// Grouped section integral, reuse exact moment engine from pinned scalar replay.
function integrateGroupedSections(manifest,records){
 const abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a};
 const F=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(!d)throw Error("zero denominator");if(d<0n){n=-n;d=-d}let g=gcd(n,d);return [n/g,d/g]};
 const parse=s=>F(...String(s).split("/")),add=(a,b)=>F(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],mul=(a,b)=>F(a[0]*b[0],a[1]*b[1]),div=(a,b)=>F(a[0]*b[1],a[1]*b[0]),pow=(a,n)=>n<0?pow([a[1],a[0]],-n):F(a[0]**BigInt(n),a[1]**BigInt(n)),eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],str=a=>a.join("/"),fl=a=>Number(a[0])/Number(a[1]);
 const zero=F(0),one=F(1),O=[0,0,0],S=[1,0,0],U=[0,1,0],D=[0,0,1],E=[S,U,D],key=e=>e.join(","),unkey=k=>k.split(",").map(Number),plus=(...aa)=>aa.reduce((a,b)=>a.map((x,i)=>x+b[i]),O);
 const bump=(p,k,c)=>{if(!c[0])return;let v=add(p.get(k)||zero,c);if(v[0])p.set(k,v);else p.delete(k)};
 const lin=(...pairs)=>{let z=new Map;for(let [c,p] of pairs)for(let [k,v] of p)bump(z,k,mul(c,v));return z};
 const shift=(p,e)=>new Map([...p].map(([k,c])=>[key(plus(unkey(k),e)),c]));
 const prod=(p,q)=>{let z=new Map;for(let [k,a] of p)for(let [l,b] of q)bump(z,key(plus(unkey(k),unkey(l))),mul(a,b));return z};
 const mono=e=>new Map([[key(e),one]]),cache=f=>{let c=new Map;return (...args)=>{let k=JSON.stringify(args);if(!c.has(k))c.set(k,f(...args));return c.get(k)}};
 const M=cache((k,l,m)=>{if(!k&&!l&&!m)return mono(O);if(k)return lin(...V(k-1,l,m).map(x=>[one,x]));if(l)return lin([F(1,2),M(2,l-1,m)],...W(0,l-1,m).map(x=>[F(-1,2),x]));let a=W(0,0,m-1),b=V(1,0,m-1),c=M(0,1,m-1);return lin(...E.map((e,i)=>[F(2*m+5,6),shift(lin([one,a[i]],[F(-1),b[i]],[one,c]),e)]))});
 const V=cache((k,l,m)=>E.map((e,i)=>{let p=[[F(9+2*m),M(k,l,m)]];if(k)p.push([F(2*k),V(k-1,l,m)[i]]);if(l)p.push([F(2*l),V(k+1,l-1,m)[i]],[F(-2*l),W(k,l-1,m)[i]]);return shift(lin(...p.map(([c,x])=>[mul(F(1,2),c),x])),e)}));
 const W=cache((k,l,m)=>E.map((e,i)=>{let p=[[one,M(k+1,l,m)],[F(10+2*l+2*m),V(k,l,m)[i]]];if(k)p.push([F(2*k),W(k-1,l,m)[i]]);if(l)p.push([F(-2*l),M(k,l-1,m+1)]);return shift(lin(...p.map(([c,x])=>[mul(F(1,2),c),x])),e)}));
 const ele=[lin(...E.map(x=>[one,mono(x)])),lin(...[[1,1,0],[1,0,1],[0,1,1]].map(x=>[one,mono(x)])),mono([1,1,1])];
 const ep=cache((a,b,c)=>{let p=mono(O);[a,b,c].forEach((n,i)=>{for(let j=0;j<n;j++)p=prod(p,ele[i])});return p});
 const cmp=(a,b)=>{for(let i=0;i<3;i++)if(a[i]!==b[i])return a[i]-b[i];return 0};
 const sym=cache((k,l,m)=>{let p=new Map(M(k,l,m)),out=new Map;while(p.size){let x=[...p.keys()].map(unkey).sort(cmp).at(-1),[a,b,c]=x;if(!(a>=b&&b>=c))throw Error("not symmetric");let e=[a-b,b-c,c],v=p.get(key(x));bump(out,key(e),v);p=lin([one,p],[neg(v),ep(...e)])}return out});
 const mpadd=(...items)=>E.map((_,i)=>lin(...items.map(([c,v])=>[c,v[i]])));
 const rmult=v=>[shift(v[2],D),lin([one,v[0]],[F(-1),shift(v[2],U)]),lin([one,v[1]],[one,shift(v[2],S)])];
 const ME=cache((e,p)=>{let [k,l,n]=e;if(p===0)return [sym(...e),new Map,new Map];let z;if(p===1){z=[[F(9+2*n),ME(e,0)]];if(k)z.push([F(2*k),ME([k-1,l,n],1)]);if(l)z.push([F(2*l),ME([k+1,l-1,n],1)],[F(-2*l),ME([k,l-1,n],2)])}else{z=[[one,ME([k+1,l,n],0)],[F(10+2*l+2*n),ME(e,1)]];if(k)z.push([F(2*k),ME([k-1,l,n],2)]);if(l)z.push([F(-2*l),ME([k,l-1,n+1],0)])}return mpadd([F(1,2),rmult(mpadd(...z))])});
 const choose=(n,k)=>{if(k<0||k>n)return 0n;let r=1n;for(let j=1;j<=k;j++)r=r*BigInt(n-j+1)/BigInt(j);return r};
 let widths=manifest.widths.map(w=>w.map(parse));
 const widthEngine=cache((iw,jw)=>{
  let [a,b]=widths[iw],[c,d]=widths[jw];if(!eq(b,d))throw Error("b mismatch");
  let g=mul(F(1,2),add(a,c)),h=mul(F(1,2),add(a,neg(b))),k=mul(F(1,2),add(c,neg(d))),D0=mul(add(g,neg(h)),add(g,neg(k))),hk=mul(h,k),D1=add(D0,neg(hk)),k1=add(mul(F(3),g),neg(add(h,k))),k2=add(mul(F(2),g),neg(add(h,k)));
  const R=cache((r,L)=>{let n=3+L-r;if(n<0)throw Error("negative n");let z=zero;for(let t=0;t<=n;t++)z=add(z,mul(F(choose(n,t),2*r+2*t+1),div(pow(hk,t),pow(D1,r+t))));return mul(pow(D0,r-4-L),z)});
  const sq=x=>mul(x,x),gh=add(g,neg(h)),gk=add(g,neg(k));
  const factors={n:[[[0,0,one]],[[1,0,gk],[1,1,k]],[[2,0,sq(gk)],[2,1,mul(k,add(mul(F(2),g),neg(k)))]]],m:[[[0,0,one]],[[1,0,gh],[1,1,h]],[[2,0,sq(gh)],[2,1,mul(h,add(mul(F(2),g),neg(h)))]]],z:[[[0,1,one]],[[1,1,g]],[[2,1,add(sq(g),neg(hk))],[2,2,hk]]]};
  const emon=cache((e,kind,j)=>{let [i,l,n]=e;if(kind==="I"){if(j===0)return mul(F(3),emon(e,"one",0));if(j===1)return emon(plus(e,S),"one",0);return add(emon(plus(e,[2,0,0]),"one",0),mul(F(-2),emon(plus(e,U),"one",0)))}let ff=kind==="one"?[[0,0,one]]:factors[kind][j],z=zero;for(let t=0;t<=i;t++)for(let [dp,r,co] of ff)z=add(z,mul(mul(mul(F(choose(i,t)),pow(mul(g,k2),i-t)),pow(k1,l)),mul(co,R(r,i+l+n-t+dp))));return div(z,pow(g,5+i+l+n))});
  const scalar=cache(e=>{let z=zero;for(let [s,v] of sym(...e))z=add(z,mul(v,emon(unkey(s),"one",0)));return z});
  const atom=cache((e,p,kind)=>{let z=zero;ME(e,p).forEach((pol,j)=>{for(let [s,v] of pol)z=add(z,mul(v,emon(unkey(s),kind,j)))});return z});
  const integral=cache((e,p,tag)=>{if(tag==="scalar"){if(p!==0)throw Error("scalar p");return scalar(e)}let tr=atom(e,p,"I");if(tag==="I")return tr;let n=atom(e,p,"n"),m=atom(e,p,"m");if(tag==="A")return add(mul(a,tr),mul(mul(F(-2),h),n));if(tag==="B")return add(mul(c,tr),mul(mul(F(-2),k),m));if(tag==="BA")return add(add(mul(mul(a,c),tr),mul(mul(mul(F(-2),h),c),n)),add(mul(mul(mul(F(-2),k),a),m),mul(mul(F(4),hk),atom(e,p,"z"))));throw Error("bad tag")});
  return {integral};
 });

 // Each record already includes trial coefficients, scalar multipliers and their derivatives.
 const maps={};for(let [name,rows] of Object.entries(records)){maps[name]=new Map;for(let r of rows){if(!r.parity_zero&&!Array.isArray(r.coefficients))throw Error("incomplete section "+name+" "+r.pair);maps[name].set(r.pair.join("|"),r.coefficients||[])}}
 const keys=[...new Set(manifest.rows.map(r=>r.width+","+r.degree))].sort();if(keys.length!==16)throw Error("section set");
 const symmetric=new Set(["mass","y","v","tau"]);
 const get=(name,a,b)=>{if(symmetric.has(name)&&a>b)[a,b]=[b,a];let r=maps[name]?.get(a+"|"+b);if(!r)throw Error("missing section "+name+" "+a+" "+b);return r};
 const blocks={};
 for(let a of keys)for(let b of keys){let w=a.split(",")[0]+","+b.split(",")[0],B=blocks[w]??={mass:new Map,H:new Map,aux:new Map};
  const inc=(out,e,g,t,c)=>{if(!c[0])return;if(g>=3){inc(out,plus(e,S),g-1,t,c);inc(out,plus(e,U),g-2,t,neg(c));inc(out,plus(e,D),g-3,t,c)}else bump(out,key(e)+"|"+g+"|"+t,c)};
  const put=(e,g,t,c)=>{inc(B.H,e,g,t,c);inc(B.aux,plus(e,S),g,t,c)};
  for(let r of get("mass",a,b)){let e=r.exponents,c=parse(r.coefficient);inc(B.mass,e,0,"scalar",c);put(e,1,"BA",mul(F(1,2),c));put(plus(e,U),0,"scalar",c)}
  for(let r of get("y",a,b))put(r.exponents,0,"scalar",parse(r.coefficient));
  for(let r of get("tau",a,b))put(r.exponents,0,"scalar",mul(F(1,2),parse(r.coefficient)));
  for(let [l,q,tag] of [[a,b,"A"],[b,a,"B"]])for(let r of get("nu",l,q))put(r.exponents,r.G_power,tag,mul(F(-1,2),parse(r.coefficient)));
  for(let r of get("t",a,b))inc(B.aux,r.exponents,r.G_power,"B",mul(F(1,8),parse(r.coefficient)));
  for(let name of ["beta","v"])for(let r of get(name,a,b))inc(B.aux,r.exponents,0,"scalar",mul(F(-1,8),parse(r.coefficient)));
 }
 let totals={mass:zero,H:zero,aux:zero},reportBlocks={},blockExact={};
 for(let [w,B] of Object.entries(blocks)){let [iw,jw]=unkey(w),engine=widthEngine(iw,jw);reportBlocks[w]={};blockExact[w]={};
  for(let [name,poly] of Object.entries(B)){let z=zero;for(let [k,c] of poly){let [e,g,t]=k.split("|");z=add(z,mul(c,engine.integral(unkey(e),Number(g),t)))}totals[name]=add(totals[name],z);blockExact[w][name]=z;reportBlocks[w][name]={monomials:poly.size,exact:str(z),decimal:fl(z)}}
 }
 const qH=div(totals.H,totals.mass),qA=div(totals.aux,totals.mass),qD=add(qA,mul(F(1,16),qH)),margin=add(mul(F(25),totals.mass),mul(F(-66),add(totals.aux,mul(F(1,16),totals.H)))),fid=div(margin,mul(F(25),totals.mass));
 return {scope:"Exact grouped-section integration; qualification depends on provenance of input records.",sectionPairs:keys.length**2,blocks:reportBlocks,totals:Object.fromEntries(Object.entries(totals).map(([k,v])=>[k,{exact:str(v),decimal:fl(v)}])),qH:{exact:str(qH),decimal:fl(qH)},qaux:{exact:str(qA),decimal:fl(qA)},qdelta:{exact:str(qD),decimal:fl(qD)},margin:{exact:str(margin),decimal:fl(margin)},conditional_fidelity:{exact:str(fid),decimal:fl(fid)},checks:{mass_positive:totals.mass[0]>0n,H_positive:totals.H[0]>0n,aux_positive:totals.aux[0]>0n,reverse_width_blocks:["mass","H","aux"].map(k=>eq(blockExact["0,1"][k],blockExact["1,0"][k])),strict_margin:margin[0]>0n}};
}

export {integrateGroupedSections};
