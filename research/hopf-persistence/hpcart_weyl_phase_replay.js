// ART-WEYL independent source-array and local Fock phase replay.
// Gamma arrays parsed from original source blob b9b8192055c70f0d001d7982669b9823c55562ed.
const perm=[[9,8,11,10,13,12,15,14,1,0,3,2,5,4,7,6],[11,10,9,8,15,14,13,12,3,2,1,0,7,6,5,4],[14,15,12,13,10,11,8,9,6,7,4,5,2,3,0,1],[10,11,8,9,14,15,12,13,2,3,0,1,6,7,4,5],[12,13,14,15,8,9,10,11,4,5,6,7,0,1,2,3],[15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0],[13,12,15,14,9,8,11,10,5,4,7,6,1,0,3,2],[8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]];
const sign=[[1,-1,1,-1,1,-1,1,-1,-1,1,-1,1,-1,1,-1,1],[1,1,-1,-1,1,1,-1,-1,-1,-1,1,1,-1,-1,1,1],[1,-1,-1,1,1,-1,-1,1,-1,1,1,-1,-1,1,1,-1],[1,-1,-1,1,-1,1,1,-1,-1,1,1,-1,1,-1,-1,1],[1,-1,1,-1,-1,1,-1,1,-1,1,-1,1,1,-1,1,-1],[1,1,1,1,-1,-1,-1,-1,-1,-1,-1,-1,1,1,1,1],[1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1,1,-1,-1],[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],[1,1,1,1,1,1,1,1,-1,-1,-1,-1,-1,-1,-1,-1]];
function replay(perm,sign){
 const counts={sourceMeridianConjugacy:0,meridianOrientation:0,originalColorGeneratorEntries:0,originalParityEntries:0,chargedParticleHolePhases:0,spectatorParityPhases:0,negativeOrientationControl:0};
 const assert=(b,msg)=>{if(!b)throw Error(msg)};
 const pc=x=>{let c=0;while(x){x&=x-1;c++;}return c;};
 // Complex Gaussian integer operations.
 const add=(a,b)=>[a[0]+b[0],a[1]+b[1]], mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
 const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
 function maj(mask,j,phase){const s=pc(mask&((1<<j)-1))%2?-1:1;return [mask^(1<<j),phase?[0,s*(mask>>j&1?-1:1)]:[s,0]];}
 function word(mask,labels){let c=[1,0];for(let k=labels.length-1;k>=0;k--){let [q,z]=maj(mask,...labels[k]);mask=q;c=mul(c,z);}return [mask,c];}
 for(let i=0;i<8;i++){
  const p=perm[i].map(j=>perm[8][j]),s=sign[i].map((v,j)=>v*sign[8][perm[i][j]]);
  for(let j=0;j<16;j++){assert(sign[8][p[j]]===-sign[8][j],"meridian conjugacy");counts.sourceMeridianConjugacy++;}
  const col=p.slice(0,8).map(x=>x-8);assert(col.every(x=>x>=0&&x<8)&&new Set(col).size===8,"block");
  let parity=0;for(let j=0;j<8;j++)for(let k=j+1;k<8;k++)parity+=col[j]>col[k]?1:0;
  const det=(parity%2?-1:1)*s.slice(0,8).reduce((a,b)=>a*b,1);
  assert(det===1,"orientation");counts.meridianOrientation++;
  assert(-det===-1,"orientation flip");counts.negativeOrientationControl++;
 }
 // Original local spin pair generator: -1/2(t_even0 t_even1+t_odd0 t_odd1)
 // equals a_1^* a_0-a_0^* a_1, here on the full local 3-mode carrier.
 for(let m=0;m<8;m++){
  const lhs=Array.from({length:8},()=>[0,0]);const rhs=Array.from({length:8},()=>[0,0]);
  for(let phase of [0,1]){const [q,z]=word(m,[[0,phase],[1,phase]]);lhs[q]=add(lhs[q],mul([-1,0],z));}
  function action(j,create,mask){if(Boolean(mask>>j&1)===create)return null;return [mask^(1<<j),[pc(mask&((1<<j)-1))%2?-1:1,0]];}
  for(const [a,b,s]of [[1,0,1],[0,1,-1]]){let x=action(b,false,m);if(!x)continue;let y=action(a,true,x[0]);if(!y)continue;rhs[y[0]]=add(rhs[y[0]],mul([2*s,0],mul(x[1],y[1])));}
  for(let q=0;q<8;q++){assert(eq(lhs[q],rhs[q]),"generator");counts.originalColorGeneratorEntries++;}
  for(let a=0;a<3;a++){const [q,z]=word(m,[[a,0],[a,1]]);assert(q===m&&eq(mul([0,-1],z),[m>>a&1?-1:1,0]),"original parity");counts.originalParityEntries++;}
 }
 // Charged volume word in the repolarized basis. All charged occupations,
 // independent of spectator because the 16 charged modes precede the eight.
 const charged=Array.from({length:16},(_,j)=>[j,1]);
 for(let m=0;m<65536;m++){
  const [q,z]=word(m,charged);
  let parity=pc(m);for(let j=0;j<16;j++)if(m>>j&1)parity+=15-j;
  assert(q===(m^65535)&&eq(z,[parity%2?-1:1,0]),"charged phase");counts.chargedParticleHolePhases++;
 }
 const spectator=Array.from({length:16},(_,k)=>[16+(k>>1),k%2]);
 for(let m=0;m<256;m++)for(let c of [0,255,65280,65535]){
  const x=c|(m<<16),[q,z]=word(x,spectator);assert(q===x&&eq(z,[pc(m)%2?-1:1,0]),"spectator phase");counts.spectatorParityPhases++;
 }
 const north=65280,south=255;
 assert(eq(word(north,charged)[1],[1,0])&&word(north,charged)[0]===south,"north pole");
 return counts;
}
console.log(JSON.stringify(replay(perm,sign),null,2));
