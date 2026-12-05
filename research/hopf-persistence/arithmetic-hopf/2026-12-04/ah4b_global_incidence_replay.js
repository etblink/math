// AH4-B executed exact source-marked global incidence replay. Node.js, no dependencies.
function replay(){
const H=32,N=H*H;
const zeros=()=>Array(N+1).fill(0n);
const even=zeros(),odd=zeros();
for(let j=-H;j<=H;j++)(j%2?odd:even)[j*j]++;
function mul(a,b){const c=zeros(),idx=b.flatMap((v,i)=>v?[[i,v]]:[]);for(let i=0;i<=N;i++)if(a[i])for(const [j,v] of idx){if(i+j>N)break;c[i+j]+=a[i]*v;}return c;}
const E=[zeros()],O=[zeros()];E[0][0]=O[0][0]=1n;
for(let i=1;i<=9;i++){E.push(mul(E[i-1],even));O.push(mul(O[i-1],odd));}
const P={};for(const w of [1,4,5,8,9]){const r=mul(O[w],E[9-w]);P[w]=Array(H+1).fill(0n);for(let h=1;h<=H;h++){P[w][h]=r[h*h];for(let d=3;d<=h;d+=2)if(h%d===0)P[w][h]-=P[w][h/d];}}
const types=['Z8:h','Z8:2h','D8:h','D4D4:h','E8:2h'];
const counts=Array.from({length:H+1},(_,h)=>[P[1][h],8n*P[1][h]+56n*(P[4][h]+P[5][h])+8n*P[8][h],P[8][h]+P[9][h],14n*(P[4][h]+P[5][h]),56n*(P[4][h]+P[5][h])]);
let assertions=0;
function ok(x,msg){if(!x)throw Error(msg);assertions++;}
function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b)[a,b]=[b,a%b];return a;}
const shifts=[1,3,6,2,4,7,5,0];
function rank(p){let rows=Array.from({length:8},(_,i)=>p.reduce((r,v,j)=>r^((v&1)<<(i^shifts[j])),0)),k=0;for(let j=0;j<8;j++){let i=rows.findIndex((v,i)=>i>=k&&(v>>j&1));if(i<0)continue;[rows[k],rows[i]]=[rows[i],rows[k]];for(let l=k+1;l<8;l++)if(rows[l]>>j&1)rows[l]^=rows[k];k++;}return k;}
function classify(a,h){if(a[8]===h||a[8]===-h)return 0;let z=a.slice(0,8).reduce(gcd,h-a[8]),k=(h-a[8])/z,p=a.slice(0,8).map(v=>v/z),q=p.reduce((s,v)=>s+v*v,0);let e=k&-k,t=q&-q;if(k%2===1)return q%2?1:0;if(t<=e)return 0;let r=rank(p);if(r===1)return 2;if(r===2)return 3;if(r===4)return 4;throw Error('rank');}
function parityClass(a){let v=a.slice(0,8).map(x=>x&1),w=v.reduce((s,x)=>s+x,0);if(w===0)return 0;if(w%2)return 1;if(w===8)return 2;if(w===4)return rank(v)===2?3:4;throw Error("parity");}
function eachShell(d,n,cb){let v=Array(d).fill(0);function rec(i,r){if(i===d-1){let m=Math.floor(Math.sqrt(r));if(m*m!==r)return;v[i]=m;cb(v);if(m){v[i]=-m;cb(v);}return;}let m=Math.floor(Math.sqrt(r));for(let j=-m;j<=m;j++){v[i]=j;rec(i+1,r-j*j);}}rec(0,n);}
let primitive=0;
for(let h=1;h<=6;h++){let c=types.map(()=>0n);eachShell(9,h*h,a=>{if(a.reduce(gcd,h)!==1)return;let t=classify(a,h);ok(t===parityClass(a),'type mismatch');c[t]++;primitive++;});for(let i=0;i<5;i++)ok(c[i]===counts[h][i],`count ${h}:${i}`);}
const sigma=(n,j)=>{if(!Number.isInteger(n)||n<1)return 0n;let s=0n;for(let d=1;d<=n;d++)if(n%d===0)s+=BigInt(d)**BigInt(j);return s;};
function coeff(t,n){if(n<=0||!Number.isInteger(n))return 0n;let a=sigma(n,3),b=sigma(n/2,3),c=sigma(n/4,3);return t<=1?16n*(a-2n*b+16n*c):t===2?112n*b+128n*c:t===3?48n*b+192n*c:240n*b;}
const theta=even.map((x,i)=>x+odd[i]);let r16=zeros();r16[0]=1n;for(let i=0;i<16;i++)r16=mul(r16,theta);
for(let n=1;n<=H;n++){let v=0n;for(let h=1;h<=n;h++)for(let t=0;t<5;t++){let l=t===1||t===4?2*h:h;v+=counts[h][t]*coeff(t,n/l);}ok(v===r16[n],'global incidence '+n);}
// direct original gamma word entries: tensor products of 2x2 signed permutations.
const W=['JIIJ','JIJX','JXJZ','JZJZ','JJIZ','JJXX','JJZX','XIII'];
const G=W.map(w=>Array.from({length:8},(_,i)=>{let j=0,s=1;for(let l=0;l<4;l++){let b=(i>>(3-l))&1,c=w[l];j=(j<<1)|(c==='X'||c==='J'?1-b:b);if((c==='J'||c==='Z')&&b)s=-s;}if(j<8)throw Error('block');return [j,s];}));
let spinors=0,groups=0;
for(let n=1;n<=5;n++){const seen=new Map();eachShell(16,n,v=>{let a=G.map(g=>2*g.reduce((s,[j,z],i)=>s+z*v[i]*v[j],0));a.push(v.slice(0,8).reduce((s,x)=>s+x*x,0)-v.slice(8).reduce((s,x)=>s+x*x,0));ok(a.reduce((s,x)=>s+x*x,0)===n*n,'Hopf norm');let d=a.reduce(gcd,n),h=n/d,b=a.map(x=>x/d),t=parityClass(b),key=b.join(',')+'/'+h;let e=seen.get(key);if(e)e.count++;else seen.set(key,{count:1,h,t});spinors++;});let tot=0n;for(const {count,h,t} of seen.values()){ok(BigInt(count)===coeff(t,n/((t===1||t===4?2:1)*h)),'fiber count');tot+=BigInt(count);groups++;}ok(tot===r16[n],'spinor total');}
// Modular-form decomposition: f=q product(1-q^j)^8(1-q^(2j))^8.
const B=128;let f=Array(B+1).fill(0n);f[1]=1n;for(let j=1;j<=B;j++)for(let a=0;a<(j%2?8:16);a++)for(let n=B;n>=j;n--)f[n]-=f[n-j];
for(let n=1;n<=B;n++){let rhs=32n*(sigma(n,7)-2n*sigma(n/2,7)+256n*sigma(n/4,7))+512n*(f[n]+16n*(n%2?0n:f[n/2]));ok(17n*r16[n]===rhs,'modular decomposition '+n);}
return {assertions,primitiveDirections:primitive,directSpinors:spinors,directFibers:groups,maxHeight:H,directHeight:6,globalShellNorm:H,modularCoefficients:B,firstHeights:counts.slice(1,9).map((c,i)=>({height:i+1,counts:c.map(String),total:String(c.reduce((s,x)=>s+x,0n))})),fFirst:f.slice(1,9).map(String)};
}
console.log(JSON.stringify(replay(),null,2));
