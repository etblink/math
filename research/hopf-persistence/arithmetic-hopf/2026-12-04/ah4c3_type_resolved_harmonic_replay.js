// Executed exact BigInt replay of parity-weighted Shimura lifts and type tensors.
function replay(){
const H=40,N=H*H,zero=n=>Array(n+1).fill(0n);
const E=zero(N),O=zero(N);
for(let j=-H;j<=H;j++)(j%2?O:E)[j*j]++;
const conv=(a,b,M=N)=>{let c=zero(M),idx=b.flatMap((v,i)=>v?[[i,v]]:[]);for(let i=0;i<=M;i++)if(a[i])for(const [j,v] of idx){if(i+j>M)break;c[i+j]+=a[i]*v;}return c;};
const e=[zero(N)],o=[zero(N)];e[0][0]=o[0][0]=1n;
for(let i=1;i<=9;i++){e.push(conv(e[i-1],E));o.push(conv(o[i-1],O));}
const deriv=a=>a.map((v,i)=>v*BigInt(i)),div=n=>Array.from({length:n},(_,i)=>i+1).filter(d=>n%d===0),ws=[1,4,5,8,9],P={},D={},R={},S={};
let checks=0;const ok=(x,m)=>{if(!x)throw Error(m);checks++;};
for(const w of ws){
const cnt=conv(o[w],e[9-w]);P[w]=zero(H);D[w]=zero(H);R[w]=zero(H);S[w]=zero(H);
let f=w===9?zero(N):conv(conv(deriv(O),o[w-1]),e[9-w]).map((x,i)=>x);
if(w<9){const g=conv(conv(deriv(E),e[8-w]),o[w]);f=f.map((x,i)=>x-g[i]);}
for(let h=1;h<=H;h++){
R[w][h]=f[h*h];D[w][h]=R[w][h];P[w][h]=cnt[h*h];
for(const d of div(h))if(d>1&&d%2){P[w][h]-=P[w][h/d];D[w][h]-=BigInt(d*d)*D[w][h/d];}
for(const d of div(h))if(d%2)S[w][h]+=BigInt(d)**5n*R[w][h/d];
}}
let tau=zero(H);tau[1]=1n;for(let j=1;j<=H;j++)for(let a=0;a<24;a++)for(let n=H;n>=j;n--)tau[n]-=tau[n-j];
const get=(a,n)=>Number.isInteger(n)&&n>=1?a[n]:0n;
let mu=zero(H);mu[1]=1n;for(let i=1;i<=H;i++)for(let j=2*i;j<=H;j+=i)mu[j]-=mu[i];
let K=zero(H);for(let h=1;h<=H;h+=2)for(const a of div(h))for(const b of div(h/a)){let c=h/a/b;K[h]+=tau[a]*mu[b]*BigInt(b)**2n*mu[c]*BigInt(c)**5n;}
let counts=[],Bnum=[];
for(let h=1;h<=H;h++){
const lifts={1:2n*tau[h]+48n*get(tau,h/2)+4096n*get(tau,h/4),4:16n*get(tau,h/2),5:0n,8:4096n*get(tau,h/4),9:0n};
for(const w of ws)ok(S[w][h]===lifts[w],`lift ${w} ${h}`);
let m=h,p=1;while(m%2===0){m/=2;p*=2;}
const exact={1:p===1?2n*K[m]:0n,4:p>=2?16n*tau[p/2]*K[m]:0n,5:0n,8:p>=4?4096n*tau[p/4]*K[m]:0n,9:0n};
for(const w of ws)ok(D[w][h]===exact[w],`primitive ${w} ${h}`);
const a=D[1][h],b=D[4][h],c=D[5][h],d=D[8][h];
Bnum[h]=[8n*a,-8n*a+280n*b-280n*c+8n*d,-8n*d,-56n*b+56n*c,-224n*b+224n*c];
counts[h]=[P[1][h],8n*P[1][h]+56n*(P[4][h]+P[5][h])+8n*P[8][h],P[8][h]+P[9][h],14n*(P[4][h]+P[5][h]),56n*(P[4][h]+P[5][h])];
ok(Bnum[h].reduce((s,v)=>s+v,0n)===0n,`total isotropy ${h}`);ok(Bnum[h][4]===4n*Bnum[h][3],`paired ${h}`);
if(h%2)ok(Bnum[h][0]+Bnum[h][1]===0n&&Bnum[h].slice(2).every(v=>v===0n),`odd merged ${h}`);
}
const shifts=[1,3,6,2,4,7,5,0];const rank=mask=>{let rows=Array.from({length:8},(_,i)=>shifts.reduce((r,v,j)=>r^(((mask>>j)&1)<<(i^v)),0)),k=0;for(let j=0;j<8;j++){let i=rows.findIndex((v,i)=>i>=k&&(v>>j&1));if(i<0)continue;[rows[k],rows[i]]=[rows[i],rows[k]];for(let l=k+1;l<8;l++)if(rows[l]>>j&1)rows[l]^=rows[k];k++;}return k;};
let types=Array.from({length:256},(_,m)=>{let w=m.toString(2).replace(/0/g,"").length;return w===0?0:w%2?1:w===8?2:w===4?(rank(m)===2?3:4):-1;});
const gcd=(a,b)=>{a=Math.abs(a);b=Math.abs(b);while(b)[a,b]=[b,a%b];return a;};
let direct=0;
function shell(h,cb){let v=Array(9).fill(0);function rec(i,r){if(i===8){let m=Math.floor(Math.sqrt(r));if(m*m!==r)return;v[i]=m;cb(v);if(m){v[i]=-m;cb(v);}return;}let m=Math.floor(Math.sqrt(r));for(let j=-m;j<=m;j++){v[i]=j;rec(i+1,r-j*j);}}rec(0,h*h);}
for(let h=1;h<=4;h++){
let c=Array(5).fill(0n),mat=Array.from({length:5},()=>Array(81).fill(0n));shell(h,v=>{if(v.reduce(gcd,h)!==1)return;let mask=v.slice(0,8).reduce((r,a,i)=>r|((a&1)<<i),0),t=types[mask];if(t<0)throw Error("bad mask");c[t]++;direct++;for(let i=0;i<9;i++)for(let j=0;j<9;j++)mat[t][9*i+j]+=BigInt(v[i]*v[j]);});
for(let t=0;t<5;t++){ok(c[t]===counts[h][t],"direct count");for(let i=0;i<9;i++)for(let j=0;j<9;j++){const z=mat[t][9*i+j],mass=BigInt(h*h)*c[t],a=Bnum[h][t];ok(i!==j?z===0n:i===8?9n*z===mass+a:72n*z===8n*mass-a,`direct tensor ${h}:${t}:${i}:${j}`);}}
}
const sig=(n,k)=>Number.isInteger(n)&&n>=1?div(n).reduce((s,d)=>s+BigInt(d)**BigInt(k),0n):0n;
function coeff(t,n){if(n<=0||!Number.isInteger(n))return 0n;let a=sig(n,3),b=sig(n/2,3),c=sig(n/4,3);return t<=1?16n*(a-2n*b+16n*c):t===2?112n*b+128n*c:t===3?48n*b+192n*c:240n*b;}
for(let n=1;n<=H;n++){let tot=0n;for(const h of div(n))for(let t=0;t<5;t++){let scale=(t===1||t===4?2:1)*h;tot+=BigInt(n/h)**2n*Bnum[h][t]*coeff(t,n/scale);}ok(tot===256n*(n%2?tau[n]:-tau[n]),`global delta ${n}`);}
return {checks,directPrimitiveDirections:direct,maxHeight:H,maxNorm:N,firstContrasts:Array.from({length:8},(_,i)=>({h:i+1,D:ws.map(w=>String(D[w][i+1])),Bnumerator:Bnum[i+1].map(String)}))};
}
console.log(JSON.stringify(replay(),null,2));
