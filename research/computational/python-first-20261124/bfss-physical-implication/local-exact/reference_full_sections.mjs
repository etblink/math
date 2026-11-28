// Exact frozen kernel reference evaluator. No occupation inputs. Source pins in fixture audit.
function reference(diag,rows,P,J){
const abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a},F=(n,d=1n)=>{n=BigInt(n);d=BigInt(d);if(d===0n)throw Error("zero den");if(d<0n){n=-n;d=-d}let g=gcd(n,d);return[n/g,d/g]},parse=x=>F(...String(x).split("/")),add=(a,b)=>F(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),mul=(a,b)=>F(a[0]*b[0],a[1]*b[1]),str=x=>x.join("/"),sum=xs=>xs.reduce(add,F(0));
const group=new Map(),order=["S","Phi","H3"],core=r=>r.seed==="S"?r.power:(r.seed==="Phi"?9:10)+2*r.power;
for(let r of rows){const k=r.width+","+r.degree;if(!group.has(k))group.set(k,[]);group.get(k).push(r);}
const keys=[...group.keys()].sort(),sym=keys.flatMap((k,i)=>keys.slice(i).map(l=>[k,l])),ordered=keys.flatMap(k=>keys.map(l=>[k,l]));
 const g=diag.map(x=>BigInt(x*x)),inv=[g.reduce((a,b)=>a+b),g[0]*g[1]+g[0]*g[2]+g[1]*g[2],g[0]*g[1]*g[2]],mon=e=>e.reduce((s,n,i)=>s*inv[i]**BigInt(n),1n);
 const dInv=diag.map((v,k)=>[2n*BigInt(v),2n*BigInt(v)*(inv[0]-g[k]),2n*BigInt(v)*g[(k+1)%3]*g[(k+2)%3]]);
 const dm=(e,k)=>e.reduce((s,n,i)=>{if(!n)return s;let f=e.slice();f[i]--;return s+BigInt(n)*dInv[k][i]*mon(f)},0n);
 const poly=terms=>sum(terms.map(t=>mul(parse(t.coefficient),F(mon(t.exponents)))));
 const ten=(name,l,q,k)=>sum(J[name][core(l)+","+core(q)].map(t=>mul(parse(t.coefficient),F(mon(t.exponents)*g[k]**BigInt(t.G_power)))));
 const nv=(name,l,q,k)=>{let t=ten(name,l,q,k);if(diag[k]===0){if(t[0]!==0n)throw Error("tensor nonzero at null axis");return F(0)}return mul(t,F(1,diag[k]))};
 const mass=(l,q,plus=0)=>poly(P[[l.seed,q.seed].sort((a,b)=>order.indexOf(a)-order.indexOf(b)).join(",")][String(l.power+q.power+plus)]);
 function evaluate(name,a,b,k=null){
  let z=F(0);for(let l of group.get(a))for(let q of group.get(b)){
   const odd=name==="y"||name==="v";if((l.degree+q.degree+(odd?1:0))%2)continue;
   let id=core(l)+","+core(q),ml=mon(l.exponents),mr=mon(q.exponents),c=BigInt(l.coefficient)*BigInt(q.coefficient),v;
   if(name==="mass"||name==="y")v=mul(F(ml*mr),mass(l,q,odd?1:0));
   else if(name==="v")v=mul(F(ml*mr),poly(J.v[id]));
   else if(name==="nu")v=add(mul(F(ml*mr),nv("nu",l,q,k)),mul(F(ml*dm(q.exponents,k)),mass(l,q)));
   else if(name==="t")v=mul(F(ml*mr),ten("t",l,q,k));
   else {v=mul(F(ml*mr),poly(J[name][id]));for(let i=0;i<3;i++){
     let dl=dm(l.exponents,i),dr=dm(q.exponents,i);
     if(name==="beta"){if(dr)v=add(v,mul(F(ml*dr),nv("t",l,q,i)));}
     else {if(dl*dr)v=add(v,mul(F(dl*dr),mass(l,q)));if(dl)v=add(v,mul(F(dl*mr),nv("nu",l,q,i)));if(dr)v=add(v,mul(F(ml*dr),nv("nu",q,l,i)));}
   }}
   z=add(z,mul(F(c),v));
  }return str(z)
 }
 return {static:{diag,sym,mass:sym.map(([a,b])=>evaluate("mass",a,b)),y:sym.map(([a,b])=>evaluate("y",a,b)),v:sym.map(([a,b])=>evaluate("v",a,b))},diagonals:diag.map((_,k)=>({diag,coord:[k,k],ordered,nu:ordered.map(([a,b])=>evaluate("nu",a,b,k)),t:ordered.map(([a,b])=>evaluate("t",a,b,k))})),aggregate:{diag,sym,ordered,tau:sym.map(([a,b])=>evaluate("tau",a,b)),beta:ordered.map(([a,b])=>evaluate("beta",a,b))}};
}
export {reference};
