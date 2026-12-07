// FPQ-1 exact integer control, not a Lean proof or independent upstream build.
// Source: etblink/math 209fbeb4930fd06426a9a1d3fec2af142042e7f0,
// research/hopf-persistence/hpcart_transfer_octonion_crosswalk.js (98106098aeb9d993aa9e1bf8206d8c78d868b093).
// External Fano table and Hopf convention: google-deepmind/formal-papers
// 91adefe6461210c45db016e24d90cbff62062886, FanoBasis.lean / DivisionHopf.lean.
const E=Array.from({length:8},(_,i)=>Array.from({length:8},(_,j)=>+(i===j)));
const hm=(a,b)=>[a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]];
const hc=a=>[a[0],-a[1],-a[2],-a[3]],oc=a=>a.map((v,i)=>i===0?v:-v);
const mul=(x,y)=>{const a=x.slice(0,4),b=x.slice(4),c=y.slice(0,4),d=y.slice(4);const ac=hm(a,c),db=hm(hc(d),b),da=hm(d,a),bc=hm(b,hc(c));return ac.map((v,i)=>v-db[i]).concat(da.map((v,i)=>v+bc[i]))};
const triples=[[1,2,3],[1,4,5],[1,7,6],[2,4,6],[2,5,7],[3,4,7],[3,6,5]];
const tbl=Array.from({length:8},()=>Array(8));
for(let i=0;i<8;i++){tbl[0][i]=E[i];tbl[i][0]=E[i];if(i)tbl[i][i]=E[0].map(v=>-v)}
for(const t of triples)for(let k=0;k<3;k++){let i=t[k],j=t[(k+1)%3],z=t[(k+2)%3];tbl[i][j]=E[z];tbl[j][i]=E[z].map(v=>-v)}
const eq=(a,b)=>a.every((x,i)=>x===b[i]);let products=0,corrected=0,naiveFailures=0;
for(let i=0;i<8;i++)for(let j=0;j<8;j++){
 if(!eq(mul(E[i],E[j]),tbl[i][j]))throw Error("Fano mismatch");
 products++;
 if(!eq(oc(mul(oc(E[j]),oc(E[i]))),mul(E[i],E[j])))throw Error("conjugation correction");
 corrected++;
 if(!eq(mul(E[j],oc(E[i])),mul(E[i],E[j])))naiveFailures++;
}
if(products!==64||corrected!==64||naiveFailures!==14)throw Error("unexpected counts");
const residues=[2,8,16].map(n=>({modulus:n,allowed:Array.from({length:n},(_,i)=>i).filter(d=>d*(d-1)%n===0)}));
console.log(JSON.stringify({products,corrected,naiveFailures,residues,evenBasis:(2n**47n).toString(),fockParityBlock:(2n**23n).toString()},null,2));
