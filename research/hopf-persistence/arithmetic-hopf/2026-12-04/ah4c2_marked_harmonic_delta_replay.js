// Exact marked Gamma9 harmonic theta replay, Node.js BigInt.
function replay(){
  const N=128, zero=()=>Array(N+1).fill(0n);
  const th=zero();for(let j=-Math.floor(Math.sqrt(N));j<=Math.floor(Math.sqrt(N));j++)th[j*j]++;
  const mul=(a,b)=>{const c=zero();for(let i=0;i<=N;i++)if(a[i])for(let j=0;i+j<=N;j++)if(b[j])c[i+j]+=a[i]*b[j];return c;};
  let r8=zero();r8[0]=1n;for(let i=0;i<8;i++)r8=mul(r8,th);const r16=mul(r8,r8);
  const T=zero();for(let n=1;n<=N;n++)for(let k=0;k<=n;k++)T[n]+=r8[k]*r8[n-k]*(9n*BigInt(2*k-n)**2n-BigInt(n)**2n);
  const D=zero();D[1]=1n;for(let j=1;j<=N;j++)for(let a=0;a<24;a++)for(let n=N;n>=j;n--)D[n]-=D[n-j];
  const get=(a,n)=>Number.isInteger(n)&&n>=1?a[n]:0n;
  let checks=0;const ok=(x,m)=>{if(!x)throw Error(m);checks++;};
  for(let n=1;n<=N;n++){
    ok(T[n]===256n*(D[n]+48n*get(D,n/2)+4096n*get(D,n/4)),'delta '+n);
    ok(T[n]===256n*(n%2?D[n]:-D[n]),'parity delta '+n);
  }
  const words=['JIIJ','JIJX','JXJZ','JZJZ','JJIZ','JJXX','JJZX','XIII'];
  const A=words.map(w=>Array.from({length:8},(_,i)=>{let j=0,s=1;for(let l=0;l<4;l++){let b=(i>>(3-l))&1,c=w[l];j=(j<<1)|(c==='X'||c==='J'?1-b:b);if((c==='J'||c==='Z')&&b)s=-s;}if(j<8)throw Error('block');return [j,s];}));
  let spinors=0;
  function eachShell(d,n,cb){let v=Array(d).fill(0);function rec(i,r){if(i===d-1){let m=Math.floor(Math.sqrt(r));if(m*m!==r)return;v[i]=m;cb(v);if(m){v[i]=-m;cb(v);}return;}let m=Math.floor(Math.sqrt(r));for(let j=-m;j<=m;j++){v[i]=j;rec(i+1,r-j*j);}}rec(0,n);}
  const result=[];
  for(let n=1;n<=5;n++){
    let k=0;const M=Array.from({length:9},()=>Array(9).fill(0n)),F=Array(9).fill(0n);
    eachShell(16,n,v=>{
      let Q=A.map(g=>2*g.reduce((s,[j,z],i)=>s+z*v[i]*v[j],0));
      Q.push(v.slice(0,8).reduce((s,x)=>s+x*x,0)-v.slice(8).reduce((s,x)=>s+x*x,0));
      ok(Q.reduce((s,x)=>s+x*x,0)===n*n,'norm');
      for(let i=0;i<9;i++){F[i]+=BigInt(Q[i]);for(let j=0;j<9;j++)M[i][j]+=BigInt(Q[i]*Q[j]);}
      k++;spinors++;
    });
    ok(BigInt(k)===r16[n],'count');
    let mass=BigInt(n*n*k);
    for(let i=0;i<9;i++){
      ok(F[i]===0n,'linear');
      for(let j=0;j<9;j++){
        if(i!==j)ok(M[i][j]===0n,'offdiag');
        else if(i===8)ok(9n*M[i][i]===mass+T[n],'axis');
        else ok(72n*M[i][i]===8n*mass-T[n],'horizontal');
      }
    }
    ok(8n*(9n*M[0][0]-mass)===-T[n],'marked exchange');
    result.push({n,spinors:k,T:String(T[n]),horizontal:String(M[0][0]),axis:String(M[8][8])});
  }
  return {checks,maxNorm:N,spinors,directMaxNorm:5,sturmBound:6,firstDeltaCoefficients:D.slice(1,9).map(String),direct:result};
}
console.log(JSON.stringify(replay(),null,2));
