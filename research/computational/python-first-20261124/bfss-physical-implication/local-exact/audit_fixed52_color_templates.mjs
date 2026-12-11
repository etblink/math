// Frozen-source color template audit. Computational evidence only, not a Lean proof.
// Run from repository root: node research/computational/python-first-20261124/bfss-physical-implication/local-exact/audit_fixed52_color_templates.mjs
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
const source = readFileSync(process.argv[2] ?? "lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSFixed52SeedData.lean");
const blob = createHash("sha1").update("blob "+source.length+"\0").update(source).digest("hex");
if (blob !== "ea83d318f36e1a2f169169dffc7b5a6efcebda46") throw Error("seed blob mismatch");
function audit(source) {
  const check=(b,msg)=>{if(!b)throw Error(msg)};
  const strings=[...source.matchAll(/"([0-9a-f]+)"/g)].map(x=>x[1]);
  check(strings.length===256,"block count");
  const seed=new Map();
  for(let b=0;b<strings.length;b++){
    check(strings[b].length%6===0,"record width");
    let prev=-1;
    for(let k=0;k<strings[b].length;k+=6){
      const i=parseInt(strings[b].slice(k,k+4),16),v=parseInt(strings[b].slice(k+4,k+6),16)-128;
      check(i>prev&&v!==0,"record order/nonzero");prev=i;seed.set(b*65536+i,v);
    }
  }
  check(seed.size===19136&&[...seed.values()].reduce((s,v)=>s+v*v,0)===8072064,"seed norm/support");
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  const parity=x=>{let n=0;while(x){x&=x-1;n^=1}return n?-1:1};
  const term=(m,p,q,e)=>{const mid=m^(1<<q);return [mid^(1<<p),parity(m&((1<<(q+e))-1))*parity(mid&((1<<(p+e))-1))*(e?-1:1)]};
  const residual=(v,k,m)=>{let z=0;for(let j=0;j<k;j++)z+=((m>>j)&1?-1:1)*v[m^(1<<j)];return z};
  const union=new Set(),planes=[];
  for(const [a,b] of [[0,1],[0,2],[1,2]]){
    const groups=new Map(),out=new Map(),dest=new Set();
    let raw=0,pairedCancel=0,activeTerms=0;
    for(const [m,v] of seed){
      let key=m,local=0,k=0,sign=1;
      for(let j=0;j<8;j++){
        const p=3*j+a,q=3*j+b,mask=(1<<p)|(1<<q),bits=m&mask;
        const [d,s0]=term(m,p,q,0),[d1,s1]=term(m,p,q,1);
        const same=bits===0||bits===mask;
        check(d===d1&&s0+s1===(same?0:2*s0),"paired sign");
        raw+=2;out.set(d,(out.get(d)||0)+(s0+s1)*v);
        if(same){pairedCancel+=2;continue}
        activeTerms++;dest.add(d);
        key=(key&~mask)|(1<<p);
        if(bits===1<<q){local|=1<<k;if(q-p===2&&(m&(1<<(p+1))))sign=-sign}
        k++;
      }
      if(!groups.has(key))groups.set(key,{k,vec:new Map()});
      const gr=groups.get(key);check(gr.k===k&&!gr.vec.has(local),"sector collision");
      gr.vec.set(local,v*sign);
    }
    check([...out.values()].every(v=>v===0),"direct residual");
    const patterns=new Set(),dist={};
    let sectorChecks=0,recordCount=0;
    for(const {k,vec} of groups.values()){
      const dense=Array.from({length:1<<k},(_,i)=>vec.get(i)||0),g=dense.reduce(gcd,0),s=Math.sign(dense.find(x=>x));
      const pat=k+":"+dense.map(v=>v/g*s).join(",");
      patterns.add(pat);
      dist[k]??={groups:0,records:0,maxRecords:0};
      dist[k].groups++;dist[k].records+=vec.size;dist[k].maxRecords=Math.max(dist[k].maxRecords,vec.size);
      recordCount+=vec.size;
      for(let m=0;m<dense.length;m++){check(residual(dense,k,m)===0,"sector residual");sectorChecks++}
    }
    check(recordCount===seed.size,"sector coverage");
    if(union.size)check(patterns.size===union.size&&[...patterns].every(x=>union.has(x)),"template set equality");
    for(const pat of patterns)union.add(pat);
    const neg=new Map();for(let j=0;j<8;j++){
      const p=3*j+a,q=3*j+b,[d,s0]=term(1<<a,p,q,0),[,s1]=term(1<<a,p,q,1);
      neg.set(d,(neg.get(d)||0)+s0+s1);
    }
    const negNorm=[...neg.values()].reduce((s,v)=>s+v*v,0);
    check(negNorm===4,"one-particle negative control");
    planes.push({plane:[a,b],raw,pairedCancel,activeTerms,outputCount:dest.size,nonzeroResiduals:0,groups:groups.size,dist,sectorChecks,patterns:patterns.size,negativeControlNorm2:negNorm});
  }
  const templateCounts={},templates=[...union].sort();let templateChecks=0;
  for(const pat of templates){const [ks,vs]=pat.split(":"),k=+ks,v=vs.split(",").map(Number);
    templateCounts[k]=(templateCounts[k]||0)+1;
    for(let m=0;m<v.length;m++){check(residual(v,k,m)===0,"template residual");templateChecks++}
  }
  check(templates.length===171&&templateChecks===8361,"template cardinality");
  const damaged=[1,0,0,0];check(damaged.some((_,m)=>residual(damaged,2,m)!==0),"template perturbation control");
  return {status:"SURVIVED_FINITE_TESTS",support:seed.size,normSquared:8072064,planes,sharedTemplates:templates.length,templateCounts,templateChecks,templateResidualFailures:0,templatePerturbationDetected:true};
}
console.log(JSON.stringify({seedBlob:blob,...audit(source.toString("utf8"))},null,2));
