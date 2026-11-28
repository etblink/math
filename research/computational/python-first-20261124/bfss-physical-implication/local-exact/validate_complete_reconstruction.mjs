// Final input checks: completeness, provenance fields, full homogeneous supports, and both excluded holdouts.
function validateReconstruction(x){
 const fit="123 001 012 011 111 013 112 023 113 122 134 125 114".split(" "),hold=["124","223"];
 const exactSet=(a,b)=>Array.isArray(a)&&a.length===b.length&&new Set(a).size===b.length&&b.every(k=>a.includes(k));
 if(x.complete!==true||!exactSet(x.fit,fit)||!exactSet(x.holdouts,hold)||Object.keys(x.deficient_sections||{}).length)throw Error("reconstruction incomplete");
 if(!exactSet(Object.keys(x.inputs||{}),[...fit,...hold])||!Object.values(x.inputs).every(v=>/^[0-9a-f]{40}$/.test(v)))throw Error("input pins missing");
 if(!x.checks?.fit||!x.checks?.holdout||!x.checks?.parity)throw Error("missing reconstruction checks");
 const spec={mass:[136,0,0,false],y:[136,1,1,false],v:[136,3,1,false],tau:[136,-2,0,false],beta:[256,0,0,false],nu:[256,0,0,true],t:[256,2,0,true]},keys=Array.from({length:2},(_,w)=>Array.from({length:8},(_,i)=>w+","+(i+1))).flat();
 if(!exactSet(Object.keys(x.records||{}),Object.keys(spec)))throw Error("kernel families");
 let n=0,z=0;
 for(let [family,[size,shift,par,tensor]] of Object.entries(spec)){
  const a=x.records[family],sym=size===136,pairs=keys.flatMap((k,i)=>(sym?keys.slice(i):keys).map(l=>k+"|"+l));
  if(a.length!==size||!exactSet(a.map(r=>r.pair.join("|")),pairs))throw Error("kernel pairs "+family);
  for(let r of a){const [d,e]=r.pair.map(k=>Number(k.split(",")[1]));if(r.degree!==d+e+shift)throw Error("degree tag");if((d+e)%2!==par){if(r.parity_zero!==true||r.coefficients?.length)throw Error("parity zero");z++;continue}if(r.parity_zero||!Array.isArray(r.coefficients))throw Error("missing polynomial");n++;
   const seen=new Set();for(let t of r.coefficients){const ex=t.exponents,j=t.G_power;if(!Array.isArray(ex)||ex.length!==3||!ex.every(k=>Number.isInteger(k)&&k>=0)||!Number.isInteger(j)||j<0||j>(tensor?2:0)||2*(ex[0]+2*ex[1]+3*ex[2]+j)!==r.degree||!/^-?[1-9][0-9]*\/[1-9][0-9]*$/.test(t.coefficient))throw Error("malformed coefficient "+family);let k=ex.join(",")+"|"+j;if(seen.has(k))throw Error("duplicate monomial");seen.add(k)}
  }
 }
 if(n!==656||z!==656)throw Error("kernel counts");
 return {fit:fit.length,holdouts:hold.length,reconstructed:n,parityZeros:z};
}
export {validateReconstruction};
