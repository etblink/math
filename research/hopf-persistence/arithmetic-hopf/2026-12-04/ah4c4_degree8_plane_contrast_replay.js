// Exact executed degree-eight plane harmonic and weight-24 lift audit.
function replay(){
const H=32,N=H*H,zero=n=>Array(n+1).fill(0n),E=zero(N),O=zero(N);
for(let j=-H;j<=H;j++)(j%2?O:E)[j*j]++;
function mul(a,b,n){let c=zero(n),idx=b.flatMap((v,i)=>v&&i<=n?[[i,v]]:[]);for(let i=0;i<=n;i++)if(a[i])for(const [j,v] of idx){if(i+j>n)break;c[i+j]+=a[i]*v;}return c;}
const dil=(a,k,n)=>Array.from({length:n+1},(_,i)=>i%k?0n:a[i/k]),D=a=>a.map((v,i)=>v*BigInt(i)),div=n=>Array.from({length:n},(_,i)=>i+1).filter(d=>n%d===0);
const tau=zero(N),sig=zero(N);for(let d=1;d<=N;d++)for(let n=d;n<=N;n+=d)sig[n]+=BigInt(d);
tau[1]=1n;for(let n=2;n<=N;n++){let v=0n;for(let j=1;j<n;j++)v+=sig[j]*tau[n-j];if((-24n*v)%BigInt(n-1))throw Error("eta recurrence");tau[n]=-24n*v/BigInt(n-1);}
const de=mul(O,D(E),N),br=mul(D(O),E,N).map((v,i)=>v-de[i]),br2=mul(br,br,N),br4=mul(br2,br2,N);
const theta=E.map((v,i)=>v+O[i]),r=mul(tau,theta,N),t=mul(dil(tau,4,N),theta,N),F4=mul(br4,E,N),F5=mul(br4,O,N);
const A=mul(tau,mul(mul(Array.from({length:H+1},(_,n)=>n?240n*div(n).reduce((s,d)=>s+BigInt(d)**3n,0n):1n),Array.from({length:H+1},(_,n)=>n?240n*div(n).reduce((s,d)=>s+BigInt(d)**3n,0n):1n),H),Array.from({length:H+1},(_,n)=>n?240n*div(n).reduce((s,d)=>s+BigInt(d)**3n,0n):1n),H),H);
const B=mul(tau,tau,H),R=A.map((v,i)=>v-1664n*B[i]-8388608n*dil(B,2,H)[i]),T=B.map((v,i)=>v-2048n*dil(B,2,H)[i]);
const L4=dil(R,2,H).map(v=>16n*v),L5=T.map((v,i)=>16n*v-L4[i]);
let checks=0;const ok=(b,m)=>{if(!b)throw Error(m);checks++;};
for(let n=0;n<=N;n++)ok(br4[n]===16n*dil(tau,4,N)[n],"bracket "+n);
const mu=zero(H);mu[1]=1n;for(let i=1;i<=H;i++)for(let j=2*i;j<=H;j+=i)mu[j]-=mu[i];
const lift=(f,h)=>div(h).filter(d=>d%2).reduce((v,d)=>v+BigInt(d)**11n*f[(h/d)**2],0n);
const P4=zero(H),P5=zero(H),harm4=zero(H),harm5=zero(H);
let e=zero(N),o=zero(N);e[0]=o[0]=1n;for(let j=0;j<4;j++){e=mul(e,E,N);o=mul(o,O,N);}
const eo=mul(e,o,N),c4=mul(eo,E,N),c5=mul(eo,O,N);
for(let h=1;h<=H;h++){
ok(lift(r,h)===R[h],"R "+h);ok(lift(t,h)===T[h],"T "+h);ok(lift(F4,h)===L4[h],"F4 "+h);ok(lift(F5,h)===L5[h],"F5 "+h);
for(const [f,L,p,c,P] of [[F4,L4,harm4,c4,P4],[F5,L5,harm5,c5,P5]]){
p[h]=div(h).filter(d=>d%2).reduce((v,d)=>v+mu[d]*BigInt(d)**8n*f[(h/d)**2],0n);
P[h]=div(h).filter(d=>d%2).reduce((v,d)=>v+mu[d]*c[(h/d)**2],0n);
let z=0n;for(const a of div(h))if(a%2)for(const b of div(h/a))if(b%2)z+=mu[a]*BigInt(a)**8n*mu[b]*BigInt(b)**11n*L[h/a/b];
ok(z===p[h],"primitive "+h);
}
}
// Hecke T2 on level-one weight24 basis.
ok(A[2]===696n&&B[2]===1n,"T2 first row");
ok(A[4]+8388608n*A[1]-696n*A[2]===20736000n&&B[4]-696n*B[2]===384n,"T2 second row");
// Direct affine support polynomial and harmonicity.
const shifts=[1,3,6,2,4,7,5,0],pc=m=>m.toString(2).replace(/0/g,"").length;
const masks=Array.from({length:256},(_,m)=>m).filter(m=>pc(m)===4),coeff=m=>shifts.reduce((a,v,i)=>a^((m>>i&1)?v:0),0)===0?4:-1;
for(let m=0;m<256;m++)if(pc(m)===3)ok(masks.filter(a=>(a&m)===m).reduce((s,a)=>s+coeff(a),0)===0,"harmonic triple");
for(const m of masks)for(let j=0;j<=4;j++){const bin=[1,4,6,4,1][j];ok(masks.filter(a=>pc(a&m)===j).reduce((s,a)=>s+coeff(a),0)===coeff(m)*bin*((4-j)%2?-1:1),"overlap");}
const gcd=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b)[a,b]=[b,a%b];return a;};let direct=0;
for(let h=1;h<=3;h++){
let v=Array(9).fill(0),sum=[0n,0n],count=[0n,0n];function visit(){if(v.reduce(gcd,h)!==1)return;let m=v.slice(0,8).reduce((a,x,i)=>a|((x&1)<<i),0);if(pc(m)!==4)return;let cls=coeff(m)===4?0:1;let value=0;for(const a of masks){let p=1;for(let i=0;i<8;i++)if(a>>i&1)p*=v[i]*v[i];value+=coeff(a)*p;}sum[cls]+=BigInt(value);count[cls]++;direct++;}
function rec(i,n){if(i===8){let m=Math.floor(Math.sqrt(n));if(m*m===n){v[i]=m;visit();if(m){v[i]=-m;visit();}}return;}let m=Math.floor(Math.sqrt(n));for(let j=-m;j<=m;j++){v[i]=j;rec(i+1,n-j*j);}}rec(0,h*h);
ok(count[0]===14n*(P4[h]+P5[h])&&count[1]===56n*(P4[h]+P5[h]),"direct population");
ok(sum[0]===56n*(harm4[h]+harm5[h])&&sum[1]===-sum[0],"direct harmonic");}
return {checks,maxHeight:H,maxSquaredNorm:N,directExceptionalDirections:direct,firstPrimitive:Array.from({length:8},(_,i)=>({height:i+1,P:String(P4[i+1]+P5[i+1]),H:String(harm4[i+1]+harm5[i+1])})),T2:[[696,1],[20736000,384]],sturm:{bracket:24,lift:6}};
}
console.log(JSON.stringify(replay(),null,2));
