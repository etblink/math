// Exact FPQ-1F singular-pair controls. No numerical norm estimates.
const run = function () {
  const eq=(a,b)=>JSON.stringify(a,(_,v)=>typeof v==="bigint"?v.toString():v)===JSON.stringify(b,(_,v)=>typeof v==="bigint"?v.toString():v);
  const assert=(ok,name)=>{if(!ok)throw Error(name);};
  const dot=(v,w)=>v.reduce((s,x,i)=>s+x*w[i],0n);
  const mv=(A,v)=>A.map(r=>dot(r,v));
  const transpose=A=>A[0].map((_,j)=>A.map(r=>r[j]));
  const mul=(A,B)=>A.map(r=>transpose(B).map(c=>dot(r,c)));
  const add=(A,B)=>A.map((r,i)=>r.map((v,j)=>v+B[i][j]));
  const outer=(u,v)=>u.map(x=>v.map(y=>x*y));
  const scale=(A,c)=>A.map(r=>r.map(v=>v*c));
  const I=[[1n,0n,0n],[0n,1n,0n],[0n,0n,1n]];
  const A=[[4n,1n,0n],[1n,3n,1n],[0n,1n,4n]], B=[[4n,0n,-1n],[0n,5n,1n],[-1n,1n,3n]];
  // u=(3,4,0)/5 and v=(0,5,12)/13. X=65 u v^T, so ||X||=65.
  const U=[3n,4n,0n],V=[0n,5n,12n],X=outer(U,V),a=1n,b=1n,s=65n;
  assert(dot(U,U)===25n&&dot(V,V)===169n,"unit rational pair");
  assert(!eq(mul(A,B),mul(B,A)),"noncommuting A and B");
  const diagLower=(A,c)=>A.every((r,i)=>r[i]-c>=r.reduce((sum,x,j)=>sum+(i===j?0n:x<0n?-x:x),0n));
  assert(diagLower(A,a)&&diagLower(B,b),"lower coercivity by diagonal dominance");
  assert(eq(mv(X,V),U.map(x=>169n*x))&&eq(mv(transpose(X),U),V.map(x=>25n*x)),"singular pair");
  const D=add(mul(A,X),mul(X,B));
  // <u,Dv> = dot(U,DV)/65, and ||X||=65.
  const num=dot(U,mv(D,V));
  assert(num===169n*dot(U,mv(A,U))+25n*dot(V,mv(B,V)),"paired Sylvester identity");
  assert(num>=s*s*(a+b),"coercivity lower bound from pair");
  const As=scale(I,2n),Bs=scale(I,3n),Ds=add(mul(As,X),mul(X,Bs));
  assert(eq(Ds,scale(X,5n)),"sharp scalar factors");
  assert(dot(U,mv(Ds,V))===5n*s*s,"attainment of bound");
  const Z=scale(I,0n);
  assert(eq(add(mul(Z,X),mul(X,Z)),Z)&&!eq(X,Z),"singular negative control");
  const C=scale(I,-1n);
  assert(eq(add(mul(I,X),mul(X,C)),Z)&&!eq(X,Z),"cancellation negative control");
  return {positive_checks:8,negative_controls:2,exact:true,pairingNumerator:num.toString(),pairingDenominator:"65"};
};
console.log(JSON.stringify(run()));
