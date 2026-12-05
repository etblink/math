// Exact coefficient audit, Node.js BigInt. No external dependencies.
function replay(){
 const N=128, zero=()=>Array(N+1).fill(0n);
 const conv=(a,b)=>{const c=zero();for(let i=1;i<=N;i++)for(let j=1;i*j<=N;j++)c[i*j]+=a[i]*b[j];return c;};
 const plus=(a,b)=>a.map((x,i)=>x+b[i]);
 const shift=(a,k,c)=>a.map((_,i)=>i>0&&i%k===0?c*a[i/k]:0n);
 const mu=zero();mu[1]=1n;for(let i=1;i<=N;i++)for(let j=2*i;j<=N;j+=i)mu[j]-=mu[i];
 const z=(j)=>Array.from({length:N+1},(_,i)=>i?BigInt(i)**BigInt(j):0n);
 const theta=zero();for(let i=-Math.floor(Math.sqrt(N));i<=Math.floor(Math.sqrt(N));i++)theta[i*i]++;
 let r=zero();r[0]=1n;for(let k=0;k<16;k++){let b=zero();for(let i=0;i<=N;i++)if(r[i])for(let j=0;i+j<=N;j++)if(theta[j])b[i+j]+=r[i]*theta[j];r=b;}r[0]=0n;
 const inv3=mu.map((v,i)=>v*BigInt(i)**3n);
 const w=conv(conv(r,mu),inv3);
 let f=zero();f[1]=1n;for(let j=1;j<=N;j++)for(let a=0;a<(j%2?8:16);a++)for(let n=N;n>=j;n--)f[n]-=f[n-j];
 const cases={trivial:n=>1n, principal4:n=>BigInt(n%2),chi4:n=>n%2? (n%4===1?1n:-1n):0n,chi3:n=>n%3===0?0n:n%3===1?1n:-1n,legendre5:n=>n%5===0?0n:[1,4].includes(n%5)?1n:-1n};
 let checks=0;for(const [name,chi] of Object.entries(cases)){
  const twist=a=>a.map((x,n)=>n?x*chi(n):0n);
  const c=chi(2), E=conv(twist(z(7)),twist(inv3)), C=conv(conv(twist(f),twist(mu)),twist(inv3));
  const er=plus(plus(E,shift(E,2,-2n*c)),shift(E,4,256n*c*c)), cr=plus(C,shift(C,2,16n*c));
  for(let n=1;n<=N;n++){if(17n*w[n]*chi(n)!==32n*er[n]+512n*cr[n])throw Error(name+":"+n);checks++;}
 }
 return {checks,maxNorm:N,characters:Object.keys(cases),firstWeightedCoefficients:w.slice(1,9).map(String)};
}
console.log(JSON.stringify(replay(),null,2));
