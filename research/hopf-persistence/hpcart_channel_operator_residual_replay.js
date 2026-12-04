// Exact ART-CHANNEL operator-valued north-pole residual replay.
// Original gamma arrays from blob b9b8192055c70f0d001d7982669b9823c55562ed. Integer coefficients,
// charged occupation and formal spectator Clifford words; no spectator sampling.
const perm=[[9,8,11,10,13,12,15,14,1,0,3,2,5,4,7,6],[11,10,9,8,15,14,13,12,3,2,1,0,7,6,5,4],[14,15,12,13,10,11,8,9,6,7,4,5,2,3,0,1],[10,11,8,9,14,15,12,13,2,3,0,1,6,7,4,5],[12,13,14,15,8,9,10,11,4,5,6,7,0,1,2,3],[15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0],[13,12,15,14,9,8,11,10,5,4,7,6,1,0,3,2],[8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]];
const sign=[[1,-1,1,-1,1,-1,1,-1,-1,1,-1,1,-1,1,-1,1],[1,1,-1,-1,1,1,-1,-1,-1,-1,1,1,-1,-1,1,1],[1,-1,-1,1,1,-1,-1,1,-1,1,1,-1,-1,1,1,-1],[1,-1,-1,1,-1,1,1,-1,-1,1,1,-1,1,-1,-1,1],[1,-1,1,-1,-1,1,-1,1,-1,1,-1,1,1,-1,1,-1],[1,1,1,1,-1,-1,-1,-1,-1,-1,-1,-1,1,1,1,1],[1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1,1,-1,-1],[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[1,1,1,1,1,1,1,1,-1,-1,-1,-1,-1,-1,-1,-1]];
function replay(perm,sign){
 const pc=x=>{let n=0;while(x){x&=x-1;n++;}return n;};
 const parity=x=>pc(x)%2?-1:1;
 const north=65280;
 // State = charged occupation, spectator Clifford word, polynomial
 // exponents packed in 16 base-8 digits. All coefficients Gaussian integers.
 const enc=(m,b,p)=>`${m},${b},${p}`;
 const dec=k=>k.split(",").map(Number);
 const pow=Array.from({length:16},(_,i)=>8**i);
 const add=(map,k,a,b)=>{let [x,y]=map.get(k)||[0,0];x+=a;y+=b;if(x||y)map.set(k,[x,y]);else map.delete(k);};
 const sum=(...args)=>{let out=new Map();for(let [s,M]of args)for(let[k,[a,b]]of M)add(out,k,s*a,s*b);return out;};
 const mul=(a,b,c,d)=>[a*c-b*d,a*d+b*c];
 function maj(m,b,a,k){
   if(a===2)return [m,b^(1<<k),parity(m)*parity(b&((1<<k)-1)),0];
   const s=parity(m&((1<<k)-1));
   return [m^(1<<k),b,a===0?s:0,a===1?s*((m>>k&1)?-1:1):0];
 }
 // left action on a charged occupation times a formal spectator operator.
 function bilinear(M,terms,padd=0){
   const out=new Map();
   for(let [key,[x,y]]of M){const [m,b,p]=dec(key);
     for(let [a,k,c,l,ar,ai]of terms){
       const [m1,b1,r1,i1]=maj(m,b,c,l),[m2,b2,r2,i2]=maj(m1,b1,a,k);
       const [rr,ii]=mul(...mul(...mul(x,y,r1,i1),r2,i2),ar,ai);
       add(out,enc(m2,b2,p+padd),rr,ii);
     }
   }return out;
 }
 function dGamma(M,i){ // dGamma(gamma_i gamma_8), no 1/2
   let out=new Map();
   for(let[key,[x,y]]of M){const[m,b,p]=dec(key);
     for(let k=0;k<16;k++){const l=perm[i][k],sg=sign[i][k]*sign[8][l];if(!(m>>l&1))continue;let m1=m^(1<<l);if(m1>>k&1)continue;let e=sg*parity(m&((1<<l)-1))*parity(m1&((1<<k)-1));add(out,enc(m1^(1<<k),b,p),e*x,e*y);}
   }return out;
 }
 const vac=new Map([[enc(north,0,0),[1,0]]]);
 const Y=[];for(let a=0;a<2;a++)for(let i=0;i<8;i++)Y.push(Array.from({length:16},(_,k)=>[(a+1)%3,k,(a+2)%3,perm[i][k],0,sign[i][k]]));
 const colors=[0,1].map(a=>Array.from({length:16},(_,k)=>[a,k,2,k,1,0]));
 const assert=(b,msg)=>{if(!b)throw Error(msg)};
 const L=M=>{let out=new Map();for(let[key,[x,y]]of M){let[m,b,p]=dec(key),degree=0;for(let j=0;j<16;j++)degree+=Math.floor(p/pow[j])%8;const exc=pc(m^north);add(out,key,(degree+exc)*x,(degree+exc)*y);for(let j=0;j<16;j++){const k=Math.floor(p/pow[j])%8;if(k>=2)add(out,enc(m,b,p-2*pow[j]),-k*(k-1)/2*x,-k*(k-1)/2*y);}}return out;};
 // Gaussian moments after w=sqrt(omega)z, variance 1/2.
 // For degree <=4, 4*moment is integer.
 function moment4(p){let r=4;for(let j=0;j<16;j++){let k=Math.floor(p/pow[j])%8;if(k%2)return 0;for(let a=1;a<k;a+=2)r*=a/2;}return r;}
 function compress4(M){let out=new Map();for(let[key,[x,y]]of M){let[m,b,p]=dec(key);if(m===north){let c=moment4(p);add(out,enc(north,b,0),c*x,c*y);}}return out;}
 function expect(M,v,msg){assert(sum([1,M],[-v,vac]).size===0,msg);}
 const first=Y.map((T,j)=>bilinear(vac,T,pow[j]));
 for(let F of first)assert(sum([1,L(F)],[-2,F]).size===0,"first excitation");
 let frozen=new Map(),geo=new Map(),angC=new Map(),angS=new Map();
 for(let j=0;j<16;j++){add(geo,enc(north,0,2*pow[j]),12,0);for(let k=0;k<16;k++)add(geo,enc(north,0,2*pow[j]+2*pow[k]),-1,0);}
 for(let j=0;j<8;j++)for(let k=j+1;k<8;k++){add(frozen,enc(north,0,2*pow[j]+2*pow[8+k]),4,0);add(frozen,enc(north,0,2*pow[k]+2*pow[8+j]),4,0);add(frozen,enc(north,0,pow[j]+pow[k]+pow[8+j]+pow[8+k]),-8,0);}
 for(let j=0;j<16;j++)for(let k=0;k<16;k++)frozen=sum([1,frozen],[-1,bilinear(first[k],Y[j],pow[j])]);
 for(let T of colors)angC=sum([1,angC],[-1,bilinear(bilinear(vac,T),T)]);
 for(let i=0;i<8;i++)angS=sum([1,angS],[-1,dGamma(dGamma(vac,i),i)]);
 // Eightfold residual coefficients, fourfold Gaussian compression.
 expect(compress4(frozen),-9*32,"frozen");
 expect(compress4(geo),3*32,"radial/drift");
 expect(compress4(angC),4*32,"color");
 expect(compress4(angS),8*32,"spatial");
 const B=sum([1,frozen],[1,geo],[1,angC],[1,angS]);
 expect(compress4(B),6*32,"total");
 const Q=sum([1,B],[-48,vac]);const LQ=L(Q);
 assert(sum([1,L(LQ)],[-6,LQ],[8,Q]).size===0,"spectral support");
 // 8 times the dimensionless inverse = 6Q-LQ
 const inv8=sum([6,Q],[-1,LQ]);assert(sum([1,L(inv8)],[-8,Q]).size===0,"inverse");
 expect(compress4(inv8),0,"inverse vacuum");
 // Radial first derivative coefficient q/2-4, multiplied by 2.
 const radial=new Map();for(let j=0;j<16;j++)add(radial,enc(north,0,2*pow[j]),1,0);add(radial,enc(north,0,0),-8,0);
 assert(sum([1,L(radial)],[-2,radial]).size===0,"radial mixed excitation");expect(compress4(radial),0,"radial mixed compression");
 for(let i=0;i<8;i++){let a=dGamma(vac,i);assert(sum([1,L(a)],[-2,a]).size===0,"spatial mixed excitation");expect(compress4(a),0,"spatial mixed compression");}
 // Negative control: drop color term. Compression must no longer be 6.
 expect(compress4(sum([1,B],[-1,angC])),2*32,"missing color negative control");
 return {firstExcitationComponents:first.length,frozenTerms:frozen.size,radialTerms:geo.size,colorTerms:angC.size,spatialTerms:angS.size,totalResidualTerms:B.size,offChannelTerms:Q.size,inverseTerms:inv8.size,projectedCoefficients:[-9,3,4,8,6],spectralSupport:[2,4],mixedDerivativeChecks:9,missingColorControl:2};
}
console.log(JSON.stringify(replay(perm,sign),null,2));
