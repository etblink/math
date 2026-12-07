// FPQ-1C source-exact integer replay. Run from repository root with Node.
// Reads the immutable original Gamma9 arrays; no external Lean imports.
import fs from 'node:fs';
import {execFileSync} from 'node:child_process';
const source="lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/SU2RealGammaProbe.lean";
const expected="b9b8192055c70f0d001d7982669b9823c55562ed";
if(execFileSync("git",["hash-object",source],{encoding:"utf8"}).trim()!==expected)throw Error("source blob mismatch");
const c=fs.readFileSync(source,"utf8");
const parse=(name)=>{const start=c.indexOf("private def "+name+" :"), end=c.indexOf("\n\n",start);return [...c.slice(start,end).matchAll(/!\[([\s\S]*?)\]/g)].map(x=>x[1].match(/-?\d+/g).map(Number))};
function replay(perm,sign){
 const assert=(c,m)=>{if(!c)throw Error(m)};
 const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
 const transpose=A=>A[0].map((_,j)=>A.map(r=>r[j]));
 const mul=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,x,k)=>s+x*B[k][j],0)));
 const add=(A,B)=>A.map((r,i)=>r.map((x,j)=>x+B[i][j]));
 const scale=(k,A)=>A.map(r=>r.map(x=>k*x));
 const eq=(A,B)=>A.every((r,i)=>r.every((x,j)=>x===B[i][j]));
 const dot=(x,y)=>x.reduce((s,v,i)=>s+v*y[i],0);
 const vec=(A,x)=>A.map(r=>dot(r,x));
 const G=perm.map((p,a)=>p.map((j,i)=>Array.from({length:16},(_,k)=>k===j?sign[a][i]:0)));
 assert(G.length===9&&G.every(A=>A.length===16),"source shape");
 const B=G.slice(0,8).map(A=>A.slice(0,8).map(r=>r.slice(8)));
 let clifford=0,block=0;
 for(let a=0;a<9;a++){
  assert(eq(G[a],transpose(G[a])),"symmetry");
  for(let b=0;b<9;b++){assert(eq(add(mul(G[a],G[b]),mul(G[b],G[a])),scale(a===b?2:0,I(16))),"CAR");clifford++}
 }
 for(let a=0;a<8;a++)for(let b=0;b<8;b++){
  assert(eq(add(mul(B[a],transpose(B[b])),mul(B[b],transpose(B[a]))),scale(a===b?2:0,I(8))),"block upper");
  assert(eq(add(mul(transpose(B[a]),B[b]),mul(transpose(B[b]),B[a])),scale(a===b?2:0,I(8))),"block lower");block+=2
 }
 // Evaluate the equatorial clutching map at the first north-frame unit vector.
 const D=transpose(B.map(A=>transpose(A).map(r=>r[0])));
 const p=D.map(r=>r.findIndex(x=>x!==0));
 assert(p.every(j=>j>=0)&&new Set(p).size===8&&D.every(r=>r.filter(x=>x!==0).length===1),"evaluation signed permutation");
 let det=1;for(let i=0;i<8;i++){det*=D[i][p[i]];for(let j=i+1;j<8;j++)if(p[i]>p[j])det=-det}
 // homogeneous readout: M_i(n)=n_i G(n), using integer n before normalization.
 const gamma=n=>G.reduce((A,g,i)=>add(A,scale(n[i],g)),scale(0,I(16)));
 let readout=0,charts=0,negative=0;
 const ns=[...I(9),[1,2,-3,4,0,1,0,-2,3],[2,0,0,1,-3,0,4,1,-1]];
 for(const n of ns){
   const H=gamma(n),norm=dot(n,n),M=n.map(x=>scale(x,H));
   for(let i=0;i<9;i++)for(let j=0;j<9;j++){let tr=mul(M[i],M[j]).reduce((s,r,k)=>s+r[k],0);assert(tr===16*norm*n[i]*n[j],"marked Gram");readout++}
   assert(M.every((m,i)=>eq(m,scale(-n[i],gamma(n.map(x=>-x))))),"Weyl even");
 }
 // Exact rational unit base points: (w,t)=(2k,1-||k||^2)/(1+||k||^2).
 // At north chart use unnormalized (q,B(2k)^T q/2)=(q,B(k)^T q).
 // H(num)*frame=den*frame; north/south chart transition tested via frame correspondence.
 for(const k of [...I(8),[1,-2,1,0,3,0,-1,2],[0,0,0,0,0,0,0,0]]){
   const n2=dot(k,k), den=1+n2, n=k.map(x=>2*x).concat([1-n2]);
   const H=gamma(n),W=B.reduce((A,b,i)=>add(A,scale(k[i],b)),scale(0,I(8)));
   for(const q of I(8)){
      const z=q.concat(vec(transpose(W),q));
      assert(vec(H,z).every((x,i)=>x===den*z[i]),"north eigenframe");
      assert(dot(z,z)===den,"frame norm");
      if(n2){const s=vec(transpose(W),q),zz=vec(W,s).concat(s.map(x=>n2*x));assert(zz.every((x,i)=>x===n2*z[i]),"south transition");}
      charts++;
   }
 }
 // One marked component cannot reconstruct on its own vanishing hyperplane.
 assert(eq(scale(0,G[1]),scale(0,G[2]))&&!eq(G[1],G[2]),"single readout negative");negative++;
 return {clifford,block,clutchEvaluationMatrix:D,clutchEvaluationDeterminant:det,markedGramChecks:readout,northFrameChecks:charts,negativeControls:negative};
}
console.log(JSON.stringify(replay(parse("perm"),parse("sign")),null,2));
