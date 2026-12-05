// Source: SU2RealGammaProbe.lean blob b9b8192055c70f0d001d7982669b9823c55562ed, upper-block column XOR masks; lower dimensions are standard comparator matrices.
function audit(){
 const pop=x=>{let n=0;while(x){n+=x&1;x>>=1;}return n;};
 const shift=(x,a,d)=>{let y=0;for(let j=0;j<d;j++)if(x>>j&1)y|=1<<(j^a);return y;};
 const shifts={1:[0],2:[0,1],4:[0,2,1,3],8:[1,3,6,2,4,7,5,0]};
 const result={};
 for(const d of [1,2,4,8]){
  const hist={};let checks=0;
  for(let p=1;p<(1<<d);p++){
   let row=0;for(let i=0;i<d;i++)if(p>>i&1)row|=1<<shifts[d][i];
   const rows=Array.from({length:d},(_,a)=>shift(row,a,d));
   const K=Array.from({length:1<<d},(_,v)=>v).filter(v=>rows.every(r=>pop(r&v)%2===0));
   for(const v of K)for(let a=0;a<d;a++){if(!K.includes(shift(v,a,d)))throw Error("translation");checks++;}
   const rank=d-Math.log2(K.length),all= (1<<d)-1;
   const dual=Array.from({length:1<<d},(_,v)=>v).filter(v=>K.every(w=>pop(v&w)%2===0));
   let type;
   if(rank===d)type="cubic";
   else if(rank===d/2 && d>=2){
    if(!K.every(v=>dual.includes(v)))throw Error("self-duality");
    type=K.every(v=>pop(v)%4===0)?"even unimodular":"odd unimodular";
   }else if(rank===1 && dual.includes(all))type="D"+d;
   else if(d===8&&rank===2&&dual.includes(all)&&dual.filter(v=>pop(v)===4).length===2)type="D4+D4";
   else throw Error("unclassified "+d+" "+p+" "+rank);
   hist[type]=(hist[type]||0)+1;
  }
  result[d]={masks:(1<<d)-1,translationChecks:checks,types:hist};
 }
 return result;
}
console.log(JSON.stringify(audit(), null, 2));
