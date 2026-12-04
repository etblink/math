// Exact integral Clifford normal-form audit. Node.js >= 18; no dependencies.
// This is not a Lean certificate or dense original Fock matrix calculation.
function replay(){
  const I=new Map([[0n,[1,0]]]), zero=()=>new Map(), T=(p)=>new Map([[1n<<BigInt(p),[1,0]]]);
  function put(m,k,r,i){let [a,b]=m.get(k)||[0,0];a+=r;b+=i;if(a||b)m.set(k,[a,b]);else m.delete(k);}
  function add(...xs){let m=zero();for(let x of xs)for(let [k,[r,i]]of x)put(m,k,r,i);return m;}
  function scale(x,r,i=0){let m=zero();for(let[k,[a,b]]of x)put(m,k,r*a-i*b,r*b+i*a);return m;}
  function pc(x){let n=0;while(x){x&=x-1n;n++;}return n;}
  function mul(x,y){let m=zero();for(let [a,[r,i]]of x)for(let[b,[s,t]]of y){let q=a,par=0;while(q){let bit=q&-q;par^=pc(b&(bit-1n))&1;q^=bit;}let e=par?-1:1;put(m,a^b,e*(r*s-i*t),e*(r*t+i*s));}return m;}
  function star(x){let m=zero();for(let[k,[r,i]]of x){let n=pc(k),e=(n*(n-1)/2)%2?-1:1;put(m,k,e*r,-e*i);}return m;}
  function eq(x,y,label){if(add(x,scale(y,-1)).size)throw Error(label);}
  function anti(x,y){return add(mul(x,y),mul(y,x));}
  const eps=(a,b,c)=>a===b||b===c||a===c?0:((b-a+3)%3===1?1:-1);
  // Literal sourceColorModeEquiv (j,b), real/imaginary bit s:
  // alpha = 2*j+s, packed label = 2*(3*j+b)+s.
  const t=(alpha,b)=>T(6*Math.floor(alpha/2)+2*b+(alpha%2));
  const w=(a,b,c,d)=>scale(mul(t(a,b),t(c,d)),0,1);
  function F4(a,i,j){let xs=[];for(let b=0;b<3;b++)for(let c=0;c<3;c++){let e=eps(a,b,c);if(e)xs.push(scale(add(w(i,b,j,c),w(j,b,i,c)),e));}return add(...xs);}
  const A=Array.from({length:16},(_,i)=>add(t(i,0),scale(t(i,1),0,1)));
  const B=A.map(star);
  let counts={normalizedCAR:0,chargedCAR:0,chargedNilpotent:0,hermiticity:0,spinSymmetry:0,colorTwo:0,occupation:0,diagonalInvolution:0,integerFrameNorm:0,properSignedColorCovariance:0};
  for(let p=0;p<48;p++)for(let q=0;q<48;q++){eq(anti(T(p),T(q)),scale(I,p===q?2:0),"source CAR");counts.normalizedCAR++;}
  for(let i=0;i<16;i++)for(let j=0;j<16;j++){
    eq(anti(A[i],B[j]),scale(I,i===j?4:0),"charged CAR");counts.chargedCAR++;
    eq(anti(A[i],A[j]),zero(),"charged nilpotent");eq(anti(B[i],B[j]),zero(),"creator nilpotent");counts.chargedNilpotent+=2;
    for(let a=0;a<3;a++){let f=F4(a,i,j);eq(star(f),f,"hermiticity");counts.hermiticity++;eq(f,F4(a,j,i),"spin symmetry");counts.spinSymmetry++;}
    eq(F4(2,i,j),scale(add(w(i,0,j,1),w(j,0,i,1)),2),"color 2");counts.colorTwo++;
    eq(F4(2,i,j),add(mul(B[j],A[i]),mul(B[i],A[j]),scale(I,i===j?-4:0)),"occupation");counts.occupation++;
    if(i===j){eq(mul(F4(2,i,i),F4(2,i,i)),scale(I,16),"diagonal involution");counts.diagonalInvolution++;}
  }
  // Independent integer v,u checks: (4F(u;v,v))²=16|u|²|v|⁴ I.
  const vs=[Array.from({length:16},(_,i)=>i===0?1:0),Array.from({length:16},(_,i)=>(i%3)-1),Array.from({length:16},(_,i)=>(i%5)-2)];
  for(let v of vs){let vv=v.reduce((a,x)=>a+x*x,0);for(let u of [[1,0,0],[0,0,1],[1,2,-3],[-2,1,2]]){let f=zero();for(let a=0;a<3;a++)for(let i=0;i<16;i++)for(let j=0;j<16;j++)if(u[a]*v[i]*v[j])f=add(f,scale(F4(a,i,j),u[a]*v[i]*v[j]));eq(mul(f,f),scale(I,16*u.reduce((a,x)=>a+x*x,0)*vv*vv),"norm");counts.integerFrameNorm++;}}
  // Substitution by all 24 proper signed permutation rotations.
  const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
  for(let p of perms)for(let s0 of [-1,1])for(let s1 of [-1,1])for(let s2 of [-1,1]){let s=[s0,s1,s2],inv=0;for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)inv+=p[i]>p[j]?1:0;if((inv%2?-1:1)*s0*s1*s2!==1)continue;
    function rotate(x){let out=zero();for(let[k,[r,i]]of x){let q=scale(I,r,i);for(let l=0;l<48;l++)if((k>>BigInt(l))&1n){let a=Math.floor(l/6)*2+l%2,b=Math.floor(l/2)%3;q=mul(q,scale(t(a,p[b]),s[b]));}out=add(out,q);}return out;}
    for(let a=0;a<3;a++)for(let i=0;i<16;i++)for(let j=0;j<16;j++){eq(rotate(F4(a,i,j)),scale(F4(p[a],i,j),s[a]),"covariance");counts.properSignedColorCovariance++;}
  }
  return counts;
}
console.log(JSON.stringify(replay(),null,2));
