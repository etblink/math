// ART-SOURCE: exact independent integer coefficient replay, no dependencies.
// Arrays extracted directly from pinned SU2RealGammaProbe.lean (blob b9b8192055c70f0d001d7982669b9823c55562ed).
const perm=[[9,8,11,10,13,12,15,14,1,0,3,2,5,4,7,6],[11,10,9,8,15,14,13,12,3,2,1,0,7,6,5,4],[14,15,12,13,10,11,8,9,6,7,4,5,2,3,0,1],[10,11,8,9,14,15,12,13,2,3,0,1,6,7,4,5],[12,13,14,15,8,9,10,11,4,5,6,7,0,1,2,3],[15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0],[13,12,15,14,9,8,11,10,5,4,7,6,1,0,3,2],[8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]];
const sign=[[1,-1,1,-1,1,-1,1,-1,-1,1,-1,1,-1,1,-1,1],[1,1,-1,-1,1,1,-1,-1,-1,-1,1,1,-1,-1,1,1],[1,-1,-1,1,1,-1,-1,1,-1,1,1,-1,-1,1,1,-1],[1,-1,-1,1,-1,1,1,-1,-1,1,1,-1,1,-1,-1,1],[1,-1,1,-1,-1,1,-1,1,-1,1,-1,1,1,-1,1,-1],[1,1,1,1,-1,-1,-1,-1,-1,-1,-1,-1,1,1,1,1],[1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1,1,-1,-1],[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[1,1,1,1,1,1,1,1,-1,-1,-1,-1,-1,-1,-1,-1]];
function replay(perm,sign){
 const n=16, d=9, m=3, I=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
 const G=perm.map((p,k)=>p.map((j,i)=>I[j].map(x=>x*sign[k][i])));
 const trans=A=>A[0].map((_,i)=>A.map(row=>row[i]));
 const mm=(A,B)=>A.map(row=>B[0].map((_,j)=>row.reduce((s,a,k)=>s+a*B[k][j],0)));
 const tr=A=>A.reduce((s,row,i)=>s+row[i],0);
 const pairs=[];for(let i=0;i<d;i++)for(let j=i+1;j<d;j++)pairs.push([i,j,mm(G[i],G[j])]);
 const check=(x,y,label)=>{if(x!==y)throw Error(label+": "+x+" != "+y);};
 const eps=(a,b,c)=>a===b||b===c||a===c?0:((b-a+3)%3===1?1:-1);
 const counts={gammaSymmetry:0,gammaCAR:0,kineticTrace:0,mixedTrace:0,potentialTrace:0,yukawaPolynomialCoefficients:0,wrongYukawaSignRejected:0};
 for(let i=0;i<d;i++)for(let j=0;j<n;j++)for(let k=0;k<n;k++){check(G[i][j][k],G[i][k][j],"sym");counts.gammaSymmetry++;}
 for(let i=0;i<d;i++)for(let j=0;j<d;j++){let A=mm(G[i],G[j]),B=mm(G[j],G[i]);for(let p=0;p<n;p++)for(let q=0;q<n;q++){check(A[p][q]+B[p][q],2*(i===j&&p===q),"CAR");counts.gammaCAR++;}check(tr(mm(trans(G[i]),G[j])),16*(i===j),"kinetic");counts.kineticTrace++;}
 for(let l=0;l<d;l++)for(let [i,j,H]of pairs){check(tr(mm(trans(G[l]),H)),0,"mixed");counts.mixedTrace++;}
 for(let [i,j,H]of pairs)for(let [k,l,K]of pairs){check(tr(mm(trans(H),K)),16*(i===k&&j===l),"potential");counts.potentialTrace++;}
 // Exact derivative of B, using the unreduced gamma matrix products.
 // Polynomial coefficient for X_{c,k}; operator coefficients in the
 // ordered Clifford degree-2 basis (source pack 2*(3*j+a)+s).
 const label=(alpha,a)=>6*Math.floor(alpha/2)+2*a+alpha%2;
 const coeff=Array.from({length:27},()=>new Int32Array(48*48));
 const expected=Array.from({length:27},()=>new Int32Array(48*48));
 function add(arr,p,q,z){if(!z)return;if(p===q)throw Error("unexpected scalar");if(p<q)arr[p*48+q]+=z;else arr[q*48+p]-=z;}
 for(let [i,j,H]of pairs)for(let l=0;l<d;l++){
   if(l!==i&&l!==j)continue;
   const A=mm(trans(G[l]),H), k=l===i?j:i;
   for(let a=0;a<m;a++)for(let b=0;b<m;b++)for(let c=0;c<m;c++){
     const v=l===i?eps(b,a,c):eps(b,c,a);if(!v)continue;
     for(let beta=0;beta<n;beta++)for(let gamma=0;gamma<n;gamma++)
       add(coeff[3*k+c],label(beta,a),label(gamma,b),v*A[beta][gamma]);
   }
 }
 for(let k=0;k<d;k++)for(let c=0;c<m;c++)for(let b=0;b<n;b++)for(let a=0;a<n;a++)
    add(expected[3*k+c],label(b,(c+1)%3),label(a,(c+2)%3),-16*G[k][b][a]);
 for(let k=0;k<27;k++)for(let p=0;p<48;p++)for(let q=p+1;q<48;q++){
   const v=expected[k][p*48+q];check(coeff[k][p*48+q],v,"divergence");counts.yukawaPolynomialCoefficients++;
   if(v&&coeff[k][p*48+q]!==-v)counts.wrongYukawaSignRejected++;
 }
 return counts;
}
console.log(JSON.stringify(replay(perm,sign),null,2));
