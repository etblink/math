// Exact finite parity support-design audit.
function replay(){
 const shifts=[1,3,6,2,4,7,5,0],pc=m=>m.toString(2).replace(/0/g,"").length;
 const rank=mask=>{let rows=Array.from({length:8},(_,i)=>shifts.reduce((r,v,j)=>r^(((mask>>j)&1)<<(i^v)),0)),k=0;for(let j=0;j<8;j++){let i=rows.findIndex((v,i)=>i>=k&&(v>>j&1));if(i<0)continue;[rows[k],rows[i]]=[rows[i],rows[k]];for(let l=k+1;l<8;l++)if(rows[l]>>j&1)rows[l]^=rows[k];k++;}return k;};
 const masks=Array.from({length:256},(_,i)=>i).filter(m=>pc(m)===4),C=masks.filter(m=>rank(m)===2),F=masks.filter(m=>rank(m)===4);
 let checks=0;const ok=(x,m)=>{if(!x)throw Error(m);checks++;};
 ok(C.length===14&&F.length===56,"counts");
 for(const m of masks){let x=shifts.filter((_,i)=>m>>i&1).reduce((a,b)=>a^b,0);ok(C.includes(m)===(x===0),"affine plane");}
 for(let sub=0;sub<256;sub++)if(pc(sub)<=3){let c=C.filter(m=>(m&sub)===sub).length,f=F.filter(m=>(m&sub)===sub).length;ok(f===4*c,"inclusion "+sub);}
 // Inclusion/exclusion checks all specified patterns on <=3 queried coordinates.
 for(let sub=0;sub<256;sub++)if(pc(sub)<=3)for(let p=sub;;p=(p-1)&sub){ok(F.filter(m=>(m&sub)===p).length===4*C.filter(m=>(m&sub)===p).length,"restriction");if(!p)break;}
 const plane=C[0];ok(C.includes(plane)&&!F.includes(plane),"degree eight witness");
 // h=2, weight four support; each of 16 sign assignments has b_i^2=1/4.
 let csum=0,fsum=0;for(const m of C)if((m&plane)===plane)csum+=16;for(const m of F)if((m&plane)===plane)fsum+=16;
 ok(csum===16&&fsum===0,"degree eight contrast");
 return {checks,planeIndices:shifts.flatMap((_,i)=>plane>>i&1?[i+1]:[]),C:C.length,F:F.length,height2:{Cmean:"1/3584",Fmean:"0"}};
}
console.log(JSON.stringify(replay(),null,2));
