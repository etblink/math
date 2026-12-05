// ART-TRANSFER exact original Gamma9 to standard octonion Hopf presentation.
// Arrays extracted from pinned source blob b9b8192055c70f0d001d7982669b9823c55562ed.
const perm=[[9,8,11,10,13,12,15,14,1,0,3,2,5,4,7,6],[11,10,9,8,15,14,13,12,3,2,1,0,7,6,5,4],[14,15,12,13,10,11,8,9,6,7,4,5,2,3,0,1],[10,11,8,9,14,15,12,13,2,3,0,1,6,7,4,5],[12,13,14,15,8,9,10,11,4,5,6,7,0,1,2,3],[15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0],[13,12,15,14,9,8,11,10,5,4,7,6,1,0,3,2],[8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]];
const sign=[[1,-1,1,-1,1,-1,1,-1,-1,1,-1,1,-1,1,-1,1],[1,1,-1,-1,1,1,-1,-1,-1,-1,1,1,-1,-1,1,1],[1,-1,-1,1,1,-1,-1,1,-1,1,1,-1,-1,1,1,-1],[1,-1,-1,1,-1,1,1,-1,-1,1,1,-1,1,-1,-1,1],[1,-1,1,-1,-1,1,-1,1,-1,1,-1,1,1,-1,1,-1],[1,1,1,1,-1,-1,-1,-1,-1,-1,-1,-1,1,1,1,1],[1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1,1,-1,-1],[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[1,1,1,1,1,1,1,1,-1,-1,-1,-1,-1,-1,-1,-1]];
function replay(perm,sign){
 const assert=(x,l)=>{if(!x)throw Error(l)};
 const unit=i=>Array.from({length:8},(_,j)=>+(i===j));
 const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
 const scale=(s,v)=>v.map(x=>s*x);
 const equal=(a,b)=>a.every((x,i)=>x===b[i]);
 const B=(x,y)=>Array.from({length:8},(_,i)=>x.reduce((s,v,j)=>s+v*sign[i][j]*y[perm[i][j]-8],0));
 // Right and left input changes to make a unital orthogonal multiplication.
 const E=Array.from({length:8},(_,i)=>unit(i));
 const e=E[0],f=E[0],one=B(e,f);
 const Rt=E.map(x=>B(x,f)),Lt=E.map(y=>B(e,y));
 const mult=(a,b)=>B(Rt.map(v=>dot(v,a)),Lt.map(v=>dot(v,b)));
 let orth=0,unital=0,table=0,sourceCross=0;
 for(const basis of [Rt,Lt])for(let i=0;i<8;i++)for(let j=0;j<8;j++){assert(dot(basis[i],basis[j])===+(i===j),"isotopy");orth++;}
 for(const v of E){assert(equal(mult(one,v),v),"left unit");assert(equal(mult(v,one),v),"right unit");unital+=2;}
 let i=E.find(v=>dot(v,one)===0),j=E.find(v=>dot(v,one)===0&&dot(v,i)===0),k=mult(i,j);
 let l=E.find(v=>[one,i,j,k].every(w=>dot(v,w)===0));
 const C=[one,i,j,k,l,mult(i,l),mult(j,l),mult(k,l)];
 for(let p=0;p<8;p++)for(let q=0;q<8;q++){assert(dot(C[p],C[q])===+(p===q),"octonion frame");orth++;}
 // Quaternion Hamilton product, independently defined by real/vector formula.
 function hmul(a,b){return [a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]];}
 const conj=a=>[a[0],-a[1],-a[2],-a[3]];
 function oct(x,y){let a=x.slice(0,4),b=x.slice(4),c=y.slice(0,4),d=y.slice(4);let ac=hmul(a,c),db=hmul(conj(d),b),da=hmul(d,a),bc=hmul(b,conj(c));return ac.map((z,i)=>z-db[i]).concat(da.map((z,i)=>z+bc[i]));}
 const toStd=v=>C.map(w=>dot(w,v));
 for(let p=0;p<8;p++)for(let q=0;q<8;q++){const got=toStd(mult(C[p],C[q])),want=oct(E[p],E[q]);assert(equal(got,want),"standard table "+p+","+q);table++;}
 const inputLeft=x=>toStd(B(x,f)); const inputRight=y=>toStd(B(e,y));
 for(let p=0;p<8;p++)for(let q=0;q<8;q++){assert(equal(toStd(B(E[p],E[q])),oct(inputLeft(E[p]),inputRight(E[q]))),"source crosswalk");sourceCross++;}
 // Classical Hopf map convention 2 a conjugate(b): precompose
 // the second input with conjugation, an orthogonal transformation.
 let quarticKeys=new Map();
 const put=(v,k)=>quarticKeys.set(k,(quarticKeys.get(k)||0)+v);
 for(let a=0;a<8;a++)for(let p=0;p<8;p++)for(let q=0;q<8;q++){const b1=perm[a][p]-8,b2=perm[a][q]-8;put(sign[a][p]*sign[a][q],[Math.min(p,q),Math.max(p,q),Math.min(b1,b2),Math.max(b1,b2)].join(","));}
 for(let p=0;p<8;p++)for(let q=0;q<8;q++)put(-1,[p,p,q,q].join(","));
 assert([...quarticKeys.values()].every(x=>x===0),"norm identity");
 // A sign-flipped table entry must fail the exact multiplication comparison.
 assert(!equal(scale(-1,toStd(mult(C[1],C[2]))),oct(E[1],E[2])),"negative sign control");
 return {orthogonalFrameComparisons:orth,unitComparisons:unital,standardTableComparisons:table,sourceCrosswalkComparisons:sourceCross,quarticKeys:quarticKeys.size,negativeControl:1,Rt,Lt,C,inputLeftColumns:E.map(inputLeft),inputRightColumns:E.map(inputRight)};
}
console.log(JSON.stringify(replay(perm,sign),null,2));
