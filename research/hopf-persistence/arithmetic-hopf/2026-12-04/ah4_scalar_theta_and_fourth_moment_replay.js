// AH4 exact replay. Node.js, BigInt coefficient arithmetic, no external dependencies.
function replay(){
 const N=512, conv=(a,b)=>{let c=Array(N+1).fill(0n);for(let i=0;i<=N;i++)if(a[i])for(let j=0;j<=N-i;j++)if(b[j])c[i+j]+=a[i]*b[j];return c;};
 const pow=(a,k)=>{let c=Array(N+1).fill(0n);c[0]=1n;for(let i=0;i<k;i++)c=conv(c,a);return c;};
 const a=Array(N+1).fill(0n);for(let j=-Math.floor(Math.sqrt(N));j<=Math.floor(Math.sqrt(N));j++)a[j*j]++;
 const cubic4=pow(a,4), cubic8=pow(a,8), D4=cubic4.map((x,i)=>i%2?0n:x), D8=cubic8.map((x,i)=>i%2?0n:x), DD=conv(D4,D4);
 // Half-integer coset: squared norm = 2 + sum n(n+1), half by flipping a single coordinate.
 const h=Array(N+1).fill(0n);for(let j=-N;j<=N;j++){let m=j*(j+1);if(m<=N)h[m]++;}
 const H=pow(h,8), E=D8.map((x,i)=>x+(i>=2?H[i-2]/2n:0n));
 const sig=(n,k)=>{if(!Number.isInteger(n)||n<=0)return 0n;let z=0n;for(let d=1;d<=n;d++)if(n%d===0)z+=BigInt(d)**BigInt(k);return z;};
 let checks=0;const assert=(x,m)=>{if(!x)throw Error(m);checks++;};
 for(let n=1;n<=N;n++){
  const odd8=n%2?16n*sig(n,3):0n;
  const base8=16n*(sig(n,3)-2n*sig(n/2,3)+16n*sig(n/4,3));
  assert(cubic8[n]===base8,"Z8 "+n);
  assert(D8[n]===16n*(7n*sig(n/2,3)+8n*sig(n/4,3)),"D8 "+n);
  assert(DD[n]===48n*sig(n/2,3)+192n*sig(n/4,3),"D4D4 "+n);
  assert(E[n]===240n*sig(n/2,3),"E8 "+n);
  assert(cubic4[n]===8n*(sig(n,1)-4n*sig(n/4,1)),"Z4 "+n);
  assert(D4[n]===24n*(sig(n/2,1)-2n*sig(n/4,1)),"D4 "+n);
  assert(2n*DD[n]===3n*D8[n]-E[n],"theta identity "+n);
  assert(cubic8[n]-D8[n]===odd8,"odd "+n);
 }
 const root=(d)=>{let R=[];for(let i=0;i<d;i++)for(let j=i+1;j<d;j++)for(const s of [-1,1])for(const t of [-1,1]){let x=Array(d).fill(0);x[i]=s;x[j]=t;R.push(x);}return R;};
 const Z=Array.from({length:16},(_,i)=>Array.from({length:8},(_,j)=>j===i>>1?i%2?1:-1:0));
 const D=root(8), C=root(4).flatMap(x=>[[...x,0,0,0,0],[0,0,0,0,...x]]);
 // Integer double coordinates for E8 roots
 const EE=D.map(x=>x.map(v=>2*v));
 for(let mask=0;mask<256;mask++){const v=Array.from({length:8},(_,i)=>(mask>>i&1)?-1:1);if(v.reduce((s,x)=>s*x,1)===1)EE.push(v);}
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const moments={};for(const [name,R] of Object.entries({Z8:Z,D8:D,D4D4:C,E8:EE})){
  const norm=R[0].reduce((s,x)=>s+x*x,0);let num=0n;for(const x of R)for(const y of R){let dot=x.reduce((s,v,i)=>s+v*y[i],0);num+=BigInt(dot)**4n;}
  let den=BigInt(R.length)**2n*BigInt(norm)**4n,g=gcd(num,den); moments[name]={size:R.length,pairwiseFourthMoment:`${num/g}/${den/g}`};
 }
 assert(moments.Z8.pairwiseFourthMoment==="1/8","Z8 moment");assert(moments.D8.pairwiseFourthMoment==="5/112","D8 moment");assert(moments.D4D4.pairwiseFourthMoment==="1/16","D4D4 moment");assert(moments.E8.pairwiseFourthMoment==="3/80","E8 moment");
 // Direct binary rank from source XOR shifts for density witnesses.
 const shifts=[1,3,6,2,4,7,5,0];
 const rank=(p)=>{let rows=Array.from({length:8},(_,i)=>p.reduce((r,v,j)=>r^((v&1)<<(i^shifts[j])),0)),k=0;for(let j=0;j<8;j++){let i=rows.findIndex((r,i)=>i>=k&&(r>>j&1));if(i<0)continue;[rows[k],rows[i]]=[rows[i],rows[k]];for(let l=k+1;l<8;l++)if(rows[l]>>j&1)rows[l]^=rows[k];k++;}return k;};
 const examples={E8:[0,0,0,0,1,1,1,1],D4D4:[1,1,1,0,1,0,0,0],D8:Array(8).fill(1)};
 assert(rank(examples.E8)===4,"E8 mask");assert(rank(examples.D4D4)===2,"D4D4 mask");assert(rank(examples.D8)===1,"D8 mask");
 return {maxNorm:N,checks,shortestShellMoments:moments,maskRanks:Object.fromEntries(Object.entries(examples).map(([k,p])=>[k,rank(p)])),counts:[1,2,4,6,8].map(n=>({n,Z8:String(cubic8[n]),D8:String(D8[n]),D4D4:String(DD[n]),E8:String(E[n])}))};
}
console.log(JSON.stringify(replay(), null, 2));
