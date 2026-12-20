/* HPC-DM-09: exact integer CAR trace control, Gamma9 source Pauli words. Run with node. */
(function check(){
  const I=[[1,0],[0,1]],J=[[0,1],[-1,0]],X=[[0,1],[1,0]],Z=[[1,0],[0,-1]];
  const L={I,J,X,Z};
  const kron=(a,b)=>a.flatMap(r=>b.map(s=>r.flatMap(x=>s.map(y=>x*y))));
  const G="JIIJ JIJX JXJZ JZJZ JJIZ JJXX JJZX XIII ZIII".split(" ").map(w=>[...w].map(c=>L[c]).reduce(kron));
  const assert=(x,m)=>{if(!x)throw Error(m)};
  const mul=(a,b)=>a.map(r=>b[0].map((_,j)=>r.reduce((s,x,k)=>s+x*b[k][j],0)));
  for(let i=0;i<9;i++)for(let j=0;j<9;j++){
    const a=mul(G[i],G[j]),b=mul(G[j],G[i]);
    for(let r=0;r<16;r++)for(let s=0;s<16;s++)assert(a[r][s]+b[r][s]===((i===j&&r===s)?2:0),"CAR");
  }
  // K_{i,a}=i sum Gamma_i(alpha,beta) chi_(alpha,b) chi_(beta,c).
  // Pair order stored as p<q; coefficient is integer times i.
  const Ks=[];
  for(let i=0;i<9;i++)for(let a=0;a<3;a++){
    const entries=[];const b=(a+1)%3,c=(a+2)%3;
    for(let r=0;r<16;r++)for(let s=0;s<16;s++)if(G[i][r][s]){
      const p=3*r+b,q=3*s+c;
      entries.push({p:Math.min(p,q),q:Math.max(p,q),v:G[i][r][s]*(p<q?1:-1)});
    }
    assert(entries.length===16,"sixteen terms");
    assert(new Set(entries.flatMap(x=>[x.p,x.q])).size===32,"disjoint pairs");
    Ks.push(entries);
  }
  // Clifford monomial product. Normalized trace picks only empty support.
  function prod(a,b){
    let parity=0;
    for(const x of a)for(const y of b)if(x>y)parity^=1;
    const support=[...a,...b].filter(x=>!(a.includes(x)&&b.includes(x))).sort((x,y)=>x-y);
    return {support,sign:parity?-1:1};
  }
  function trprod(a,b){
    let t=0;
    for(const x of a)for(const y of b){
      const p=prod([x.p,x.q],[y.p,y.q]);
      if(!p.support.length)t-=x.v*y.v*p.sign; // i*i=-1
    }
    return t;
  }
  for(let i=0;i<27;i++)for(let j=0;j<27;j++)
    assert(trprod(Ks[i],Ks[j])===(i===j?16:0),"trace Gram");
  const a=[Ks[0],Ks[4],Ks[8]],sigma=[3,2,1];
  for(const [name,c] of [["zero top",[0,-2,0]],["opposite top",[1,-2,0]],["positive ART",[ -1,0,0]]]){
    // rho=(I + sum c_j K_j/64)/D; positivity >=1-16*sum |c|/64.
    const minNumerator=64-16*c.reduce((s,x)=>s+Math.abs(x),0);
    assert(minNumerator>0,"positive density");
    const e=a.map(k=>a.reduce((s,l,j)=>s+c[j]*trprod(l,k),0)); // expectations times 64
    const y=e.reduce((s,x,j)=>s+x*sigma[j],0);
    assert(y<0,"negative Yukawa");
    if(name==="zero top")assert(e[0]===0,"zero top");
    if(name==="opposite top")assert(e[0]>0,"opposite sign");
    if(name==="positive ART")assert(e[0]<0,"positive sign");
    console.log(`${name}: 64*k=${JSON.stringify(e)}, 64*sqrt(2)*Y=${y}, positivity numerator=${minNumerator}/64`);
  }
  console.log("81 Clifford relations; 27 disjoint-pair decompositions; 729 trace Gram entries; PASS");
})();
