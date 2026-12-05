// Exact BigInt replay: parity theta convolution, Shimura coefficients, and primitive height formulas.
function replay(){
  const H=64,M=H*H,zero=n=>Array(n+1).fill(0n);
  const E=zero(M),O=zero(M);
  for(let j=-H;j<=H;j++)(j%2?O:E)[j*j]++;
  function mul(a,b){const c=zero(M),idx=b.flatMap((v,i)=>v?[[i,v]]:[]);for(let i=0;i<=M;i++)if(a[i])for(const [j,v] of idx){if(i+j>M)break;c[i+j]+=a[i]*v;}return c;}
  const ep=[zero(M)],op=[zero(M)];ep[0][0]=op[0][0]=1n;
  for(let i=1;i<=9;i++){ep.push(mul(ep[i-1],E));op.push(mul(op[i-1],O));}
  const ws=[1,4,5,8,9],R={},P={},S={};
  const div=n=>{let a=[];for(let d=1;d<=n;d++)if(n%d===0)a.push(d);return a;};
  for(const w of ws){const a=mul(op[w],ep[9-w]);R[w]=zero(H);P[w]=zero(H);S[w]=zero(H);
    for(let h=1;h<=H;h++){R[w][h]=a[h*h];P[w][h]=R[w][h];for(const d of div(h))if(d>1&&d%2)P[w][h]-=P[w][h/d];}
    for(let h=1;h<=H;h++)for(const d of div(h))if(d%2)S[w][h]+=BigInt(d)**3n*R[w][h/d];
  }
  const f=zero(H);f[1]=1n;
  for(let j=1;j<=H;j++)for(let a=0;a<(j%2?8:16);a++)for(let n=H;n>=j;n--)f[n]-=f[n-j];
  const get=(a,n)=>Number.isInteger(n)&&n>=1?a[n]:0n;
  const sigma=n=>Number.isInteger(n)&&n>=1?div(n).reduce((a,d)=>a+BigInt(d)**7n,0n):0n;
  const mu=zero(H);mu[1]=1n;for(let i=1;i<=H;i++)for(let j=2*i;j<=H;j+=i)mu[j]-=mu[i];
  function dc(a,b){const c=zero(H);for(let i=1;i<=H;i++)for(let j=1;i*j<=H;j++)c[i*j]+=a[i]*b[j];return c;}
  const ar=j=>Array.from({length:H+1},(_,n)=>n&&n%2?BigInt(n)**BigInt(j):0n);
  const mo=mu.map((v,n)=>n%2?v:0n),mo3=mo.map((v,n)=>v*BigInt(n)**3n);
  const U=dc(ar(7),mo3),V=dc(dc(f.map((v,n)=>n%2?v:0n),mo),mo3);
  let checks=0;const ok=(x,m)=>{if(!x)throw Error(m);checks++;};
  for(let h=1;h<=H;h++){
    const a=sigma(h),b=sigma(h/2),c=sigma(h/4),g=f[h],j=get(f,h/2);
    const B=2n*(a-129n*b+128n*c);
    const lift={1:B+32n*(g+8n*j),4:256n*(b-c)+16n*j,5:B-2n*(g+8n*j),8:256n*(b-c)-256n*j,9:2n*(B-2n*(g+8n*j))};
    for(const w of ws)ok(17n*S[w][h]===lift[w],`lift ${w} ${h}`);
    let m=h,e=0;while(m%2===0){m/=2;e++;}
    let rhs;
    if(!e)rhs={1:2n*U[m]+32n*V[m],4:0n,5:2n*(U[m]-V[m]),8:0n,9:4n*(U[m]-V[m])};
    else {const u=256n*128n**BigInt(e-1)*U[m],v=(-8n)**BigInt(e-1)*V[m];rhs={1:0n,4:u+16n*v,5:0n,8:u-256n*v,9:0n};}
    for(const w of ws)ok(17n*P[w][h]===rhs[w],`primitive ${w} ${h}`);
    ok(P[9][h]===2n*P[5][h],`P9 ${h}`);
    ok(P[1][h]-P[5][h]===(!e?2n*V[m]:0n),`odd difference ${h}`);
    ok(P[4][h]-P[8][h]===(e?16n*(-8n)**BigInt(e-1)*V[m]:0n),`even difference ${h}`);
    if(h%2===1)for(const d of div(h))if(d!==1&&d!==h&&div(d).every(p=>p===1||h/d%p!==0)){ok(U[h]===U[d]*U[h/d],`U multiplicativity ${h}`);ok(V[h]===V[d]*V[h/d],`V multiplicativity ${h}`);}
  }
  return {maxHeight:H,maxSquaredNorm:M,checks,sturmPositiveCoefficients:16,primitiveCounts: [1,2,3,4,5,6,7,8,16,32,64].map(h=>({h,P:ws.map(w=>String(P[w][h])),U:String(U[h]),V:String(V[h])})),firstLiftCoefficients:ws.map(w=>({w,S:S[w].slice(1,17).map(String)}))};
}
console.log(JSON.stringify(replay(),null,2));
