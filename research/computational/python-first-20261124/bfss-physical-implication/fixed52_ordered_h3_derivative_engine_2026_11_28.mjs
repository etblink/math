// Literal H3 derivative independent of cyclic construction; sparse typed-array ordered contraction.
function orderedH3Derivative(seed,rank1,cyclicCoefficients,diag=[1,2,3],coord=[0,3],outerColor=null){
 const assert=(x,m)=>{if(!x)throw Error(m)};
 const P=Array.from({length:27},(_,p)=>[p/9|0,p%9]),x=P.map(([a,i])=>a===i?diag[a]:0),e=coord[0]*9+coord[1];
 const flip=[9,11,14,10,12,15,13,8,0],sign=[9,10,11,15,13,12,14,0,8];
 const par=m=>{m^=m>>>16;m^=m>>>8;m^=m>>>4;return (0x6996>>>(m&15))&1};
 const gamma=flip.map((f,i)=>Array.from({length:16},(_,a)=>[a^f,par(a&sign[i])?-1:1]));
 const mul=(A,B)=>A.map(([j,w])=>[B[j][0],w*B[j][1]]);
 const bil=(a,b,G,h=0)=>G.map(([j,w],i)=>[3*(i>>1)+a,i&1,3*(j>>1)+b,j&1,w,h]);
 const K=P.map(([a,i])=>bil((a+1)%3,(a+2)%3,gamma[i],1));
 const I=Array.from({length:16},(_,a)=>[a,1]);
 const G=(a,b)=>bil(a,b,I),R=j=>[0,1,2].flatMap(a=>bil(a,a,mul(gamma[0],gamma[j])));
 const cache=new WeakMap();
 function compiled(T){let a=cache.get(T);if(a)return a;a=T.map(([p,u,q,v,w,h])=>{let la=(1<<(p+u))-1,lb=(1<<(q+v))-1,phase=(h+u+v+2*((la>>>q)&1))&3;return [(1<<p)^(1<<q),la^lb,phase&1,phase>=2?-w:w]});cache.set(T,a);return a}
 // One reusable sparse index, touched entries reset after each contraction.
 const index=new Int32Array(1<<24),cap=1<<21,mm=new Int32Array(cap),rr=new Float64Array(cap),ii=new Float64Array(cap);
 let count=0,actions=0,peak=0,maxBound=0;
 function add(m,r,i){if(!r&&!i)return;let j=index[m]-1;if(j<0){j=count++;if(count>cap)throw Error("scratch capacity");index[m]=j+1;mm[j]=m;rr[j]=r;ii[j]=i}else{rr[j]+=r;ii[j]+=i}}
 function finish(){let m=[],r=[],i=[];for(let j=0;j<count;j++){index[mm[j]]=0;if(rr[j]||ii[j]){m.push(mm[j]);r.push(rr[j]);i.push(ii[j])}}peak=Math.max(peak,count);count=0;return {m:Int32Array.from(m),r:Float64Array.from(r),i:Float64Array.from(i)}}
 function max(V){let m=0;for(let j=0;j<V.m.length;j++)m=Math.max(m,Math.abs(V.r[j]),Math.abs(V.i[j]));return m}
 function accumulate(T,V,c){actions++;let terms=compiled(T),M=V.m,A=V.r,B=V.i;for(let [d,mask,h,w] of terms){let a=w*c;for(let k=0;k<M.length;k++){let m=M[k],sg=par(m&mask)?-a:a,r=A[k],i=B[k];if(h)add(m^d,-sg*i,sg*r);else add(m^d,sg*r,sg*i)}}}
 function act(T,V){assert(count===0,"scratch not empty");let b=max(V)*T.reduce((z,t)=>z+Math.abs(t[4]),0);assert(b<2**52,"action bound");maxBound=Math.max(maxBound,b);accumulate(T,V,1);return finish()}
 function combine(parts){assert(count===0,"scratch not empty");let b=parts.reduce((s,[c,V])=>s+Math.abs(c)*max(V),0);assert(b<2**52,"combine bound");maxBound=Math.max(maxBound,b);for(let [c,V] of parts)for(let j=0;j<V.m.length;j++)add(V.m[j],c*V.r[j],c*V.i[j]);return finish()}
 const norm=V=>{let n=0n;for(let j=0;j<V.m.length;j++){let a=BigInt(V.r[j]),b=BigInt(V.i[j]);n+=a*a+b*b}return n};
 const toMap=V=>new Map(Array.from(V.m,(m,j)=>[m,[V.r[j],V.i[j]]]));
 function equal(A,B){let map=toMap(B);if(A.m.length!==map.size)return false;for(let j=0;j<A.m.length;j++){let z=map.get(A.m[j]);if(!z||z[0]!==A.r[j]||z[1]!==A.i[j])return false}return true}
 assert(seed.m.length===19136&&norm(seed)===8072064n,"seed norm");assert(rank1.m.length===28256&&norm(rank1)===265261122846720n,"rank1 norm");
 // Literally differentiate the six color permutations and both trace insertions.
 const U=new Map(),F=new Map(),Tr=new Map();
 function u(a,b,c,i,j,k){let key=((((a*3+b)*3+c)*9+i)*9+j)*9+k;if(U.has(key))return U.get(key);let v=0;for(let [A,B,C] of [[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]]){let p=9*A+i,q=9*B+j,r=9*C+k;v+=+(p===e)*x[q]*x[r]+x[p]*+(q===e)*x[r]+x[p]*x[q]*+(r===e)}U.set(key,v);return v}
 function t(c,i,j,k){return u(0,0,c,i,j,k)+u(1,1,c,i,j,k)+u(2,2,c,i,j,k)}
 function f(a,b,c,i,j,k){let key=((((a*3+b)*3+c)*9+i)*9+j)*9+k;if(F.has(key))return F.get(key);let v=5*u(a,b,c,i,j,k)-(a===b?t(c,i,j,k):0)-(a===c?t(b,i,j,k):0)-(b===c?t(a,i,j,k):0);F.set(key,v);return v}
 function tr(a,b,c,k){let key=((a*3+b)*3+c)*9+k;if(Tr.has(key))return Tr.get(key);let v=0;for(let i=0;i<9;i++)v+=f(a,b,c,i,i,k);Tr.set(key,v);return v}
 let T=[],nn=0,sumAbs=0;
 for(let p=0;p<27;p++){let [a,i]=P[p],terms=[];for(let q=0;q<27;q++){let [b,j]=P[q];for(let r=0;r<27;r++){let [c,k]=P[r],v=(i===j?tr(a,b,c,k):0)+(i===k?tr(a,b,c,j):0)+(j===k?tr(a,b,c,i):0);if(v){terms.push([q,r,v]);nn++;sumAbs+=Math.abs(v)}}}if(terms.length)T.push([p,terms])}
 const globalBound=max(seed)*sumAbs*16**3;assert(globalBound<2**52,"global ordered bound");
 const first=K.map(k=>act(k,seed));let outer=[];
 for(let [p,terms] of T){if(outerColor!==null&&P[p][0]!==outerColor)continue;for(let [q,r,c] of terms)accumulate(K[q],first[r],c);let mid=finish();outer.push([1,act(K[p],mid)])}
 const direct=combine(outer);
 // independent reference route: cyclic coefficient solution on rank-one anchor.
 if(outerColor!==null)return {diag,coord,outerColor,nn,sumAbs,actions,peak,globalBound,maxBound,vector:direct};
 let H=[rank1,act(G(0,1),rank1),act(G(0,2),rank1)];H.push(act(G(0,1),H[1]),act(G(0,2),H[1]));H.push(act(G(0,1),H[3]),act(G(0,2),H[3]));
 const cf=cyclicCoefficients(diag,coord),parts=[];
 for(let j=0;j<9;j++){let nums=cf.numerators[j];if(!nums.some(Boolean))continue;let v=combine(nums.map((c,k)=>[c,H[k]]));parts.push(j===0?[8,v]:[-1,act(R(j),v)])}
 const cyclic=combine(parts);for(let j=0;j<cyclic.m.length;j++){assert(cyclic.r[j]%960===0&&cyclic.i[j]%960===0,"nonintegral cyclic");cyclic.r[j]/=960;cyclic.i[j]/=960}
 const ok=equal(direct,cyclic),res=combine([[1,direct],[-1,cyclic]]),omit=outer.length>1?combine(outer.slice(1)):combine([]);
 return {scope:"Fresh literal ordered H3 coordinate derivative; compares all occupation coefficients to separate cyclic lift of rank-one anchor.",diag,coord,tensorNonzero:nn,sumAbs,globalBound,maxBound,actions,peak,directSupport:direct.m.length,cyclicSupport:cyclic.m.length,directNorm2:String(norm(direct)),cyclicNorm2:String(norm(cyclic)),mismatches:res.m.length,residualNorm2:String(norm(res)),exactMatch:ok,omittedOuterTermDetected:!equal(omit,direct),cyclicTensorChecks:cf.literalChecks,cyclicBasisChecks:cf.basisChecks};
}
export { orderedH3Derivative };
