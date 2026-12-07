// FPQ-1E: exact rational rectangular polar controls; no Lean or numerical proof.
// A is diag(1,...,9); scale A,B,E by 1/45 for trace-one ideal A.
// Eleven-dimensional target embeds isometrically into Sym16 with normalized HS.
// Decimal output is diagnostic only; assertions use exact BigInt.
const run = function(){
  const n=9,d=11;
  const assert=(x,msg)=>{if(!x)throw Error(msg);};
  const zero=(r,c)=>Array.from({length:r},()=>Array(c).fill(0n));
  const id=n=>{let a=zero(n,n);for(let i=0;i<n;i++)a[i][i]=1n;return a;};
  const tr=a=>a[0].map((_,j)=>a.map(row=>row[j]));
  const mul=(a,b)=>a.map(row=>b[0].map((_,j)=>row.reduce((s,v,k)=>s+v*b[k][j],0n)));
  const scale=(a,k)=>a.map(row=>row.map(v=>v*k));
  const sub=(a,b)=>a.map((row,i)=>row.map((v,j)=>v-b[i][j]));
  const add=(a,b)=>a.map((row,i)=>row.map((v,j)=>v+b[i][j]));
  const eq=(a,b)=>sub(a,b).every(row=>row.every(v=>v===0n));
  const norm2=a=>a.flat().reduce((s,x)=>s+x*x,0n);
  const rot=(i,j,k)=>{let den=k*k+1n,c=k*k-1n,s=2n*k,R=scale(id(d),den);R[i][i]=c;R[j][j]=c;R[i][j]=-s;R[j][i]=s;return [R,den];};
  const J=id(d).map(row=>row.slice(0,n)), A=zero(n,n);
  for(let i=0;i<n;i++)A[i][i]=BigInt(i+1);
  const B=scale(A,100n);B[0][1]=1n;B[1][0]=1n;B[1][2]=-1n;B[2][1]=-1n;
  // B/100 is positive definite by strict diagonal dominance, and [A,B] != 0.
  assert(B.every((row,i)=>row[i]>row.reduce((s,v,j)=>s+(j===i?0n:v<0n?-v:v),0n)),"B SPD");
  assert(!eq(mul(A,B),mul(B,A)),"noncommuting factors");
  const [R,r]=rot(0,1,50n),[S,s]=rot(0,9,100n),[T,t]=rot(2,10,200n);
  const q=r*s*t,Q=mul(mul(mul(T,S),R),J);
  assert(eq(mul(tr(Q),Q),scale(id(n),q*q)),"Q isometry");
  const N=mul(Q,B), M=mul(J,A), E=sub(N,scale(M,100n*q)), den=100n*q;
  assert(eq(mul(tr(N),N),scale(mul(B,B),q*q)),"polar Gram");
  // ||E/den||op <= ||E/den||F < 1/7 = a/7.
  assert(49n*norm2(E)<den*den,"strict sufficient error");
  const C=mul(tr(J),Q), X=sub(C,scale(id(n),q));
  const lhs=add(scale(mul(A,X),100n*q),scale(mul(X,B),q));
  const rhs=sub(scale(mul(tr(J),E),q),mul(tr(E),Q));
  assert(eq(lhs,rhs),"Sylvester residual");
  const P=mul(J,tr(J)), perp=sub(id(d),P);
  assert(eq(mul(mul(perp,E),id(n)),mul(mul(perp,Q),B)),"perpendicular residual");
  assert(!eq(mul(perp,Q),zero(d,n))&&!eq(X,zero(n,n)),"both components active");
  assert(16n*norm2(sub(Q,scale(J,q)))<q*q,"actual uniform gap via Frobenius");
  // 16[(1/6)^2+(2/13)^2] = 16*(169+144)/(36*169) < 1.
  assert(16n*(169n+144n)<36n*169n,"refined universal threshold");
  // Singular positive semidefinite A cannot identify a frame on its kernel.
  const D=id(n);D[0][0]=0n;
  const U=J.map(row=>row.slice());U[0][0]=0n;U[9][0]=1n;
  assert(eq(mul(tr(U),U),id(n))&&!eq(U,J)&&eq(mul(U,D),mul(J,D)),"rank-loss negative control");
  return {positive_checks:10,negative_controls:1,deltaF:Number(norm2(E))**0.5/Number(den),frameF:Number(norm2(sub(Q,scale(J,q))))**0.5/Number(q),exact:true};
};
console.log(JSON.stringify(run()));
