// ARCHIVE CONTROL ONLY; never occupation fitting input.
function archivedGroupControl(manifest,P,J){
const abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a},F=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d}let g=gcd(n,d);return[n/g,d/g]},parse=x=>F(...String(x).split("/")),add=(a,b)=>F(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),mul=(a,b)=>F(a[0]*b[0],a[1]*b[1]),str=x=>x.join("/");
const S=[1,0,0],U=[0,1,0],D=[0,0,1],O=[0,0,0],plus=(...a)=>a.reduce((s,e)=>s.map((v,i)=>v+e[i]),O),deriv=([k,l,n])=>{let z=[];if(k)z.push([[k-1,l,n],0,2*k]);if(l)z.push([[k+1,l-1,n],0,2*l],[[k,l-1,n],1,-2*l]);if(n)z.push([[k,l+1,n-1],0,2*n],[[k+1,l,n-1],1,-2*n],[[k,l,n-1],2,2*n]);return z};
const order=["S","Phi","H3"],core=r=>r.seed==="S"?r.power:(r.seed==="Phi"?9:10)+2*r.power,group=new Map;for(let r of manifest.rows){let k=r.width+","+r.degree;if(!group.has(k))group.set(k,[]);group.get(k).push(r)}
const keys=[...group.keys()].sort(),sym=keys.flatMap((k,i)=>keys.slice(i).map(l=>[k,l])),ordered=keys.flatMap(k=>keys.map(l=>[k,l])),spec={mass:[0,0,false],y:[1,1,false],v:[3,1,false],tau:[-2,0,false],beta:[0,0,true],nu:[0,0,true],t:[2,0,true]},records=Object.fromEntries(Object.keys(spec).map(k=>[k,[]]));
for(let [name,[shift,par,ord]] of Object.entries(spec))for(let [a,b] of ord?ordered:sym){let d=Number(a.split(",")[1]),e=Number(b.split(",")[1]),rec={pair:[a,b],degree:d+e+shift};records[name].push(rec);if((d+e)%2!==par){rec.parity_zero=true;continue}
 const out=new Map;
 function inc(ex,g,c){if(!c[0])return;if(g>=3){inc(plus(ex,S),g-1,c);inc(plus(ex,U),g-2,[-c[0],c[1]]);inc(plus(ex,D),g-3,c);return}let k=ex.join(",")+"|"+g,v=add(out.get(k)||F(0),c);if(v[0])out.set(k,v);else out.delete(k)}
 function trace(ex,g,c){if(g===0)inc(ex,0,mul(c,F(3)));else if(g===1)inc(plus(ex,S),0,c);else if(g===2){inc(plus(ex,S,S),0,c);inc(plus(ex,U),0,mul(c,F(-2)))}else{trace(plus(ex,S),g-1,c);trace(plus(ex,U),g-2,[-c[0],c[1]]);trace(plus(ex,D),g-3,c)}}
 for(let l of group.get(a))for(let q of group.get(b)){let id=core(l)+","+core(q),rev=core(q)+","+core(l),x=l.exponents,y=q.exponents,xy=plus(x,y),dl=deriv(x),dr=deriv(y),c=F(BigInt(l.coefficient)*BigInt(q.coefficient)),fam=[l.seed,q.seed].sort((a,b)=>order.indexOf(a)-order.indexOf(b)).join(","),mass=P[fam][String(l.power+q.power)];
 if(name==="mass"||name==="y"){for(let r of P[fam][String(l.power+q.power+(name==="y"?1:0))])inc(plus(xy,r.exponents),0,mul(c,parse(r.coefficient)));continue}
 for(let r of J[name][id])inc(plus(xy,r.exponents),r.G_power||0,mul(c,parse(r.coefficient)));
 if(name==="nu")for(let r of mass)for(let [ex,g,n] of dr)inc(plus(x,ex,r.exponents),g+1,mul(mul(c,parse(r.coefficient)),F(n)));
 if(name==="beta")for(let r of J.t[id])for(let [ex,g,n] of dr)trace(plus(x,ex,r.exponents),g+r.G_power,mul(mul(c,parse(r.coefficient)),F(n)));
 if(name==="tau"){
 for(let r of mass)for(let [ex,g,n] of dl)for(let [ey,h,k] of dr)trace(plus(ex,ey,r.exponents),g+h+1,mul(mul(c,parse(r.coefficient)),F(n*k)));
 for(let [rID,ds,other] of [[id,dl,y],[rev,dr,x]])for(let r of J.nu[rID])for(let [ex,g,n] of ds)trace(plus(ex,other,r.exponents),g+r.G_power,mul(mul(c,parse(r.coefficient)),F(n)));
 }
 }
 rec.coefficients=[...out].map(([k,v])=>{let [ex,g]=k.split("|");return {exponents:ex.split(",").map(Number),G_power:Number(g),coefficient:str(v)}})
}
return records
}
export {archivedGroupControl};
