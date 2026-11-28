// Weighted B2/CV high-section corrections; source conventions from higher_jets.py and weighted form audit.
function weightedSectionCorrections(seed,H3,diag,coord,left,right,rank1,cyclicCoefficients,manifest,cross,J){
 const assert=(ok,m)=>{if(!ok)throw Error(JSON.stringify(m))};
 const P=Array.from({length:27},(_,p)=>[Math.floor(p/9),p%9]);
 const deg=[0,1,2,3,4,5,6,7,8,3,3,4,4,5,5,6,6,7,7,8,8];
 const active=[...new Set([...left,...right])].sort((a,b)=>a-b),pairs=left.flatMap(p=>right.map(q=>[p,q]));
 const gammaFlip=[9,11,14,10,12,15,13,8,0],gammaSign=[9,10,11,15,13,12,14,0,8];
 const poppar=m=>{m^=m>>>16;m^=m>>>8;m^=m>>>4;return (0x6996>>>(m&15))&1};
 const gamma=gammaFlip.map((f,i)=>Array.from({length:16},(_,a)=>[a^f,poppar(a&gammaSign[i])?-1:1]));
 const mul=(A,B)=>A.map(([j,w])=>[B[j][0],w*B[j][1]]);
 for(let i=0;i<9;i++)for(let j=0;j<9;j++){let A=mul(gamma[i],gamma[j]),B=mul(gamma[j],gamma[i]);assert(A.every(([a,w],k)=>i===j?a===k&&w===1&&B[k][0]===k&&B[k][1]===1:a===B[k][0]&&w===-B[k][1]),"Clifford")}
 const B=(a,b,G,h=0)=>G.map(([j,w],i)=>[3*(i>>1)+a,i&1,3*(j>>1)+b,j&1,w,h]);
 const K=P.map(([a,i])=>B((a+1)%3,(a+2)%3,gamma[i],1));
 const ops=(...parts)=>parts.flatMap(([c,T])=>c?T.map(([p,u,q,v,w,h])=>[p,u,q,v,c*w,h]):[]);
 const stats={actions:0,dual_controls:0,max_bound:0,combines:0,wide_actions:0,wide_combines:0,max_wide_bound:'0',max_output_component:'0',wide_vectors:0,content_reductions:0,chunked_dots:0,bigint_dots:0};
 function max(V){if(!V.size)return 0n;let wide=typeof V.values().next().value[0]==='bigint';if(!wide){let a=0;for(let [r,i] of V.values())a=Math.max(a,Math.abs(r),Math.abs(i));return BigInt(a)}let a=0n;for(let [r,i] of V.values()){if(r<0n)r=-r;if(i<0n)i=-i;if(r>a)a=r;if(i>a)a=i}return a}
 function add(O,m,r,i){let z=O.get(m),a=(z?z[0]:0)+r,b=(z?z[1]:0)+i;if(a||b)O.set(m,[a,b]);else O.delete(m)}
 function safeBound(parts){let n=0n;for(let [c,V] of parts)n+=BigInt(Math.abs(c))*BigInt(max(V));return n}
 function small(n){if(n<2n**52n){stats.max_bound=Math.max(stats.max_bound,Number(n));return true}if(n>BigInt(stats.max_wide_bound))stats.max_wide_bound=String(n);return false}
 function wideAdd(O,m,a,b){let z=O.get(m),r=(z?z[0]:0n)+a,i=(z?z[1]:0n)+b;if(r||i)O.set(m,[r,i]);else O.delete(m)}
 function narrow(O){let m=max(O);if(m>BigInt(stats.max_output_component))stats.max_output_component=String(m);if(m>=2n**52n){stats.wide_vectors++;return O}let W=new Map();for(let [k,[a,b]] of O)W.set(k,[Number(a),Number(b)]);return W}
 function lin(...parts){let O=new Map(),n=safeBound(parts);stats.combines++;if(!small(n)){stats.wide_combines++;for(let [c,V] of parts)if(c)for(let [m,[a,b]] of V)wideAdd(O,m,BigInt(c)*BigInt(a),BigInt(c)*BigInt(b));return narrow(O)}
 for(let [c,V] of parts)if(c)for(let [m,[a,b]] of V)add(O,m,c*Number(a),c*Number(b));return O}
 const cache=new WeakMap();
 function compile(T){let g=new Map();for(let [p,u,q,v,w,h] of T){let d=(1<<p)^(1<<q),la=(1<<(p+u))-1,lb=(1<<(q+v))-1,phase=(h+u+v+2*((la>>>q)&1))&3,par=la^lb;
  if(!g.has(d))g.set(d,new Map());let row=g.get(d),key=par*4+(phase&1),c=phase>=2?-w:w;row.set(key,(row.get(key)||0)+c)}
  return [...g].map(([d,row])=>[d,[...row].filter(([k,c])=>c).map(([k,c])=>[Math.floor(k/4),k&1,c])]).filter(([d,t])=>t.length)}
 function legacyApply(T,V,control=false){let O=new Map();if(!T.length||!V.size)return O;let wide=!small(BigInt(max(V))*T.reduce((s,t)=>s+BigInt(Math.abs(t[4])),0n));stats.actions++;if(wide)stats.wide_actions++;
  let G=cache.get(T);if(!G){G=compile(T);cache.set(T,G)}
  for(let [d,terms] of G)for(let [m,z] of V){let cr=0,ci=0;for(let [par,h,w] of terms){let c=poppar(m&par)?-w:w;if(h)ci+=c;else cr+=c}
   if(cr||ci){if(wide){let a=BigInt(z[0]),b=BigInt(z[1]),c=BigInt(cr),e=BigInt(ci);wideAdd(O,m^d,c*a-e*b,c*b+e*a)}else add(O,m^d,cr*Number(z[0])-ci*Number(z[1]),cr*Number(z[1])+ci*Number(z[0]))}} if(wide)O=narrow(O);
  if(control){let L=new Map();
   for(let [p,u,q,v,w,h] of T){let Q=1<<q,P=1<<p;for(let [m,[a,b]] of V){let n=m^Q,phase=(h+u+v+2*(poppar(m&(Q-1))+v*((m>>>q)&1)+poppar(n&(P-1))+u*((n>>>p)&1)))&3;let r=phase===0?a:phase===1?-b:phase===2?-a:b,i=phase===0?b:phase===1?a:phase===2?-b:-a;if(wide)wideAdd(L,n^P,BigInt(w)*BigInt(r),BigInt(w)*BigInt(i));else add(L,n^P,w*Number(r),w*Number(i))}}
   if(wide)L=narrow(L);assert(equal(O,L),"compiled/literal action discrepancy");stats.dual_controls++;
  }return O}

 // Reusable sparse typed-array accumulator for bounded primitive integer actions.
 const ix=new Int32Array(1<<24),cap=1<<21,mm=new Int32Array(cap),rr=new Float64Array(cap),ii=new Float64Array(cap);
 let cnt=0;stats.sparse_actions=0;stats.sparse_peak=0;stats.sparse_dual_controls=0;stats.wide_fallback=0;
 function acc(m,r,i){if(!r&&!i)return;let j=ix[m]-1;if(j<0){j=cnt++;if(cnt>cap)throw Error("scratch capacity");ix[m]=j+1;mm[j]=m;rr[j]=r;ii[j]=i}else{rr[j]+=r;ii[j]+=i}}
 function finish(){const W=new Map();for(let j=0;j<cnt;j++){ix[mm[j]]=0;if(rr[j]||ii[j])W.set(mm[j],[rr[j],ii[j]])}stats.sparse_peak=Math.max(stats.sparse_peak,cnt);cnt=0;return W}
 const arrcache=new WeakMap();
 function arrays(V){let a=arrcache.get(V);if(a)return a;const m=new Int32Array(V.size),r=new Float64Array(V.size),i=new Float64Array(V.size);let j=0;for(let [k,z] of V){m[j]=k;r[j]=Number(z[0]);i[j]=Number(z[1]);j++}a=[m,r,i];arrcache.set(V,a);return a}
 function apply(T,V,control=false){
  if(!T.length||!V.size)return new Map();
  const bound=BigInt(max(V))*T.reduce((s,t)=>s+BigInt(Math.abs(t[4])),0n);
  if(!small(bound)){stats.wide_fallback++;return legacyApply(T,V,control)}
  stats.actions++;stats.sparse_actions++;let G=cache.get(T);if(!G){G=compile(T);cache.set(T,G)}
  const [M,A,B]=arrays(V);assert(cnt===0,"scratch empty");
  for(let [d,terms] of G)for(let j=0;j<M.length;j++){let m=M[j],cr=0,ci=0;for(let [par,h,w] of terms){let c=poppar(m&par)?-w:w;if(h)ci+=c;else cr+=c}
    if(cr||ci)acc(m^d,cr*A[j]-ci*B[j],cr*B[j]+ci*A[j]);}
  const O=finish();
  if(control){
    // Distinct ordered right-to-left Majorana application, not grouped coefficients.
    for(let [p,u,q,v,w,h] of T){let Q=1<<q,P=1<<p;for(let j=0;j<M.length;j++){let m=M[j],n=m^Q,a=A[j],b=B[j],phase=(h+u+v+2*(poppar(m&(Q-1))+v*((m>>>q)&1)+poppar(n&(P-1))+u*((n>>>p)&1)))&3;
      let r=phase===0?a:phase===1?-b:phase===2?-a:b,i=phase===0?b:phase===1?a:phase===2?-b:-a;acc(n^P,w*r,w*i)}}
    let L=finish();assert(equal(O,L),"sparse compiled/literal action discrepancy");stats.dual_controls++;stats.sparse_dual_controls++;
  }
  return O;
 }
 function equal(A,B){if(A.size!==B.size)return false;for(let [m,z] of A){let x=B.get(m);if(!x||BigInt(x[0])!==BigInt(z[0])||BigInt(x[1])!==BigInt(z[1]))return false}return true}
 function dot(A,B){let r=0n,i=0n;for(let [m,[a,b]] of A){let x=B.get(m);if(x){let [c,d]=x;r+=BigInt(a)*BigInt(c)+BigInt(b)*BigInt(d);i+=BigInt(a)*BigInt(d)-BigInt(b)*BigInt(c)}}return [r,i]}
 const factors=[];
 function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
 function primitive(V,p,inherited=1n,fs=factors){let g=0n;for(let [r,i] of V.values()){let a=BigInt(r),b=BigInt(i);g=gcd(g,a<0n?-a:a);g=gcd(g,b<0n?-b:b);if(g===1n)break}if(!g)g=1n;
  fs[p]=inherited*g;if(g===1n)return V;stats.content_reductions++;
  let W=new Map();for(let [m,[a,b]] of V)W.set(m,[BigInt(a)/g,BigInt(b)/g]);return narrow(W)}
 const maxima=new WeakMap();
 function vmax(V){if(!maxima.has(V))maxima.set(V,max(V));return maxima.get(V)}
 function fastDot(A,B){let b=2n*vmax(A)*vmax(B);if(b===0n)return [0n,0n];if(b>=2n**50n){stats.bigint_dots++;return dot(A,B)}
  stats.chunked_dots++;let cap=Number((2n**51n-1n)/b);cap=Math.min(cap,1048576);
  let n=0,r=0,i=0,R=0n,I=0n;for(let [m,z] of A){let w=B.get(m);if(!w)continue;let a=Number(z[0]),c=Number(w[0]),d=Number(z[1]),e=Number(w[1]);r+=a*c+d*e;i+=a*e-d*c;if(++n===cap){R+=BigInt(r);I+=BigInt(i);n=0;r=i=0}}
  return [R+BigInt(r),I+BigInt(i)]}
 function gram(A,B,fA=factors,fB=factors){return pairs.map(([p,q])=>fastDot(A[p],B[q]).map(z=>String(z*fA[p]*fB[q])))}
 const x=P.map(([a,i])=>a===i?diag[a]:0),s=x.reduce((s,v)=>s+v*v,0),Z=y=>ops(...K.map((k,p)=>[y[p],k]));
 const cp=[[0,1],[0,2],[1,2]],M=(y,d,c)=>ops(...Array.from({length:9},(_,i)=>[y[9*d+i],K[9*c+i]])),L=y=>[Z(y),...cp.map(([d,c])=>ops([1,M(y,d,c)],[-1,M(y,c,d)]))];
 const z=Z(x),ls=L(x),w=apply(z,seed,true);
 const SCALE=330;
 function Phi(){return lin([320*SCALE*s,w],...ls.map(l=>[-2*SCALE,apply(l,apply(l,w),true)]))}
 let V=[primitive(lin([SCALE,seed]),0)];const maxS=Math.max(0,...active.filter(p=>p<9));for(let p=0;p<maxS;p++)V.push(primitive(apply(z,V[p]),p+1,factors[p]));
 for(let base of [9,10]){let mx=Math.max(-1,...active.filter(p=>p>=base&&(p-base)%2===0));if(mx>=base){V[base]=primitive(base===9?Phi():lin([6,H3]),base);for(let p=base;p<mx;p+=2)V[p+2]=primitive(apply(z,V[p]),p+2,factors[p])}}
 let anchor=dot(H3,H3);assert(seed.size===19136&&dot(seed,seed)[0]===8072064n,"seed norm");

 const [b,i]=coord,k=9*b+i,e=P.map((_,j)=>+(j===k)),dl=L(e),dz=K[k],dw=apply(dz,seed,true);
 const df=[];
 function dstep(p,q){let f=factors[p],d=df[p],g=gcd(f,d);let a=f/g,b=d/g;assert(a<2n**52n&&b<2n**52n,"derivative factor bound");return primitive(lin([Number(a),apply(dz,V[p])],[Number(b),apply(z,A[p])]),q,g,df)}
 let A=[new Map()];df[0]=1n;
 for(let p=0;p<maxS;p++)A[p+1]=dstep(p,p+1);
 if(V[9]){let dphi=lin([640*SCALE*x[k],w],[320*SCALE*s,dw],...ls.flatMap((l,j)=>{let h=dl[j];return [apply(h,apply(l,w)),apply(l,apply(h,w)),apply(l,apply(l,dw))].map(v=>[-2*SCALE,v])}));A[9]=primitive(dphi,9,1n,df)}
 if(V[10]){
  assert(rank1.size===28256&&dot(rank1,rank1)[0]===265261122846720n,"rank1 anchor norm");
  const identity=Array.from({length:16},(_,a)=>[a,1]);
  const G=(a,b)=>B(a,b,identity);
  const R=j=>ops(...[0,1,2].map(a=>[1,B(a,a,mul(gamma[0],gamma[j]))]));
  let Hbasis=[rank1,apply(G(0,1),rank1,true),apply(G(0,2),rank1,true)];
  Hbasis.push(apply(G(0,1),Hbasis[1]),apply(G(0,2),Hbasis[1]));
  Hbasis.push(apply(G(0,1),Hbasis[3]),apply(G(0,2),Hbasis[3]));
  function lift(coeff){
   assert(coeff.den===720,"cyclic denominator");
   let terms=[];
   for(let j=0;j<9;j++){let nums=coeff.numerators[j];if(!nums.some(Boolean))continue;
    let U=lin(...nums.map((v,k)=>[v,Hbasis[k]]));
    terms.push(j===0?[8,U]:[-1,apply(R(j),U,true)]);
   }
   let W=lin(...terms),U=new Map();
   for(let [m,[a,b]] of W){let x=BigInt(a),y=BigInt(b);assert(x%960n===0n&&y%960n===0n,["cyclic lift nonintegral",m,String(x),String(y)]);U.set(m,[x/960n,y/960n]);}
   return narrow(U);
  }
  const base=lift(cyclicCoefficients(diag,null));assert(equal(base,lin([6,H3])),"cyclic rank-three anchor discrepancy");
  A[10]=primitive(lift(cyclicCoefficients(diag,coord)),10,1n,df);
 }
 for(let base of [9,10])if(V[base]){let mx=Math.max(...active.filter(p=>p>=base&&(p-base)%2===0));for(let p=base;p<mx;p+=2)A[p+2]=dstep(p,p+2)}
 const coreIndex=r=>r.seed==="S"?r.power:(r.seed==="Phi"?9:10)+2*r.power;
 const abs=x=>x<0n?-x:x,F=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);let g=gcd(abs(a),abs(b));return [a/g,b/g]},parse=x=>F(...String(x).split("/")),fadd=(a,b)=>F(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),fmul=(a,b)=>F(a[0]*b[0],a[1]*b[1]),same=(a,b)=>a[0]===b[0]&&a[1]===b[1];
 const invariant=[BigInt(s),BigInt(diag[0]**2*diag[1]**2+diag[0]**2*diag[2]**2+diag[1]**2*diag[2]**2),BigInt((diag[0]*diag[1]*diag[2])**2)];
 const mon=e=>e.reduce((p,n,i)=>p*invariant[i]**BigInt(n),1n);


 assert(diag.join(",")==="1,2,3","rank3 fixture");
 const dInv=b===i?[2n*BigInt(diag[b]),2n*BigInt(diag[b])*(BigInt(s)-BigInt(diag[b]**2)),2n*BigInt(diag[b])*BigInt(diag[(b+1)%3]**2*diag[(b+2)%3]**2)]:[0n,0n,0n];
 const dmon=e=>e.reduce((sum,n,i)=>{if(!n)return sum;let f=e.slice();f[i]--;return sum+BigInt(n)*dInv[i]*mon(f)},0n);

 const groups=new Map(),dgroups=new Map(),bgroups=new Map(),cgroups=new Map(),rg=new Map();
 const B2=ops(...P.map(([a,j],p)=>[p===k?0:x[p],B(a,b,mul(gamma[j],gamma[i]))]));
 // CV=i sum X_ci (X_j cross X_l)_a t_c gamma_i gamma_j gamma_l t_a.
 const CV=ops(...P.flatMap(([c,j],p)=>x[p]?Array.from({length:9},(_,j1)=>j1).flatMap(j1=>Array.from({length:9-j1-1},(_,q)=>q+j1+1).flatMap(j2=>Array.from({length:3},(_,a)=>{
  let h=(a+1)%3,t=(a+2)%3,co=x[9*h+j1]*x[9*t+j2]-x[9*t+j1]*x[9*h+j2];return [x[p]*co,B(c,a,mul(mul(gamma[j],gamma[j1]),gamma[j2]),1)];
 }))):[]));
 const BV=new Map(),CVV=new Map(),bf=[],cf=[],doCV=b===0&&i===0;
 function accGroup(G,V,c){if(!c)return;for(let [j,[a,b]] of V)wideAdd(G,j,c*BigInt(a),c*BigInt(b))}
 for(let row of manifest.rows){const p=coreIndex(row),id=row.width+","+row.degree;let G=groups.get(id),D=dgroups.get(id),BG=bgroups.get(id),CG=cgroups.get(id);if(!G){G=new Map;D=new Map;BG=new Map;CG=new Map;groups.set(id,G);dgroups.set(id,D);bgroups.set(id,BG);cgroups.set(id,CG);rg.set(id,[])}rg.get(id).push(row);
  if(!BV.has(p))BV.set(p,primitive(apply(B2,V[p],BV.size===0),p,factors[p],bf));
  if(doCV&&!CVV.has(p))CVV.set(p,primitive(apply(CV,V[p],CVV.size===0),p,factors[p],cf));
  const c=BigInt(row.coefficient)*2n**BigInt(4-Math.floor(deg[p]/2)),m=mon(row.exponents),dm=dmon(row.exponents);
  accGroup(G,V[p],c*m*factors[p]);accGroup(D,V[p],c*dm*factors[p]);accGroup(D,A[p],c*m*df[p]);
  accGroup(BG,BV.get(p),c*m*bf[p]);if(doCV)accGroup(CG,CVV.get(p),c*m*cf[p]);
 }
 const normbase=BigInt(SCALE)**2n*256n*8072064n;
 const keys=[...groups.keys()].sort(),errors=[],beta=[],t=[],v=[];let skewChecks=0,tChecks=0,vChecks=0,parityZeros=0,cvHermitianChecks=0;
 function normalized(A,B,d,e,shift,tag,id){let [r,i]=dot(A,B);if((d+e+shift)%2){if(r||i)errors.push([id,tag,"parity",String(r),String(i)]);parityZeros++;return F(0)}if(i)errors.push([id,tag,"imaginary",String(i)]);return F(r,normbase*BigInt(shift?2:1+d%2))}
 function expected(name,aa,bb){let val=F(0);for(let a of aa)for(let q of bb){if((a.degree+q.degree+(name==="v"?1:0))%2)continue;
  let w=BigInt(a.coefficient)*BigInt(q.coefficient)*mon(a.exponents)*mon(q.exponents),z=F(0);
  for(let p of J[name][coreIndex(a)+","+coreIndex(q)])z=fadd(z,fmul(parse(p.coefficient),F(mon(p.exponents)*(name==="t"?BigInt(diag[b]**2)**BigInt(p.G_power):1n))));
  val=fadd(val,fmul(F(w),z));}return val}
 for(let id of keys)for(let rid of keys){let d=Number(id.split(",")[1]),e=Number(rid.split(",")[1]);
  const Braw=normalized(bgroups.get(id),dgroups.get(rid),d,e,0,"beta",id+"|"+rid);beta.push({left:id,right:rid,value:fmul(F(-1,2),Braw).join("/")});
  const Traw=normalized(groups.get(id),bgroups.get(rid),d,e,0,"t",id+"|"+rid);
  const reverse=normalized(bgroups.get(id),groups.get(rid),d,e,0,"t_skew",id+"|"+rid);
  skewChecks++;if(!same(Traw,fmul(F(-1),reverse)))errors.push([id,rid,"B2 skew",Traw.join("/"),reverse.join("/")]);
  if(b===i){let actual=fmul(F(diag[b],2),Traw),target=expected("t",rg.get(id),rg.get(rid));tChecks++;if(!same(actual,target))errors.push([id,rid,"t",actual.join("/"),target.join("/")]);t.push({left:id,right:rid,actual:actual.join("/"),expected:target.join("/")});}
  else if(Traw[0])errors.push([id,rid,"offdiagonal B2 pairing",Traw.join("/")]);
  if(doCV&&keys.indexOf(id)<=keys.indexOf(rid)){let actual=normalized(groups.get(id),cgroups.get(rid),d,e,1,"v",id+"|"+rid),rev=normalized(cgroups.get(id),groups.get(rid),d,e,1,"v_reverse",id+"|"+rid),target=expected("v",rg.get(id),rg.get(rid));cvHermitianChecks++;if(!same(actual,rev))errors.push([id,rid,"CV Hermitian",actual.join("/"),rev.join("/")]);vChecks++;if(!same(actual,target))errors.push([id,rid,"v",actual.join("/"),target.join("/")]);v.push({left:id,right:rid,actual:actual.join("/"),expected:target.join("/")});}
 }
 const control=v.find(x=>x.actual!=="0/1");let cvSignControl=control?!same(fmul(F(-1),parse(control.actual)),parse(control.expected)):null;
 // Dropping invariant multiplier derivative: recompute beta for one group pair using core derivatives only.
 let betaMultiplierControl=null;if(b===i){let id="0,7",rid="1,7",D=new Map();if(rg.has(rid)&&bgroups.has(id)){for(let row of rg.get(rid)){let p=coreIndex(row),c=BigInt(row.coefficient)*2n**BigInt(4-Math.floor(deg[p]/2))*mon(row.exponents)*df[p];accGroup(D,A[p],c)}let full=beta.find(x=>x.left===id&&x.right===rid);betaMultiplierControl=!same(fmul(F(-1,2),normalized(bgroups.get(id),D,7,7,0,"beta_control",id+"|"+rid)),parse(full.value));}}
 return {scope:"High fixed-section weighted B2 and CV corrections; exact directional beta, diagonal t and CV at E00; previously verified cyclic H3 base; beta aggregate requires all representatives.",diag,coord,rows:manifest.rows.length,groups:keys,beta,t,v,tChecks,vChecks,skewChecks,cvHermitianChecks,parityZeros,cvSignControl,betaMultiplierControl,errors,stats};
}

export {weightedSectionCorrections};
