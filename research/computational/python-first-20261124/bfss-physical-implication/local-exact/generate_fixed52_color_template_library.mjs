// Deterministic generation of source-bound candidate template library; every emitted root requires Lean verification.
import {readFileSync,mkdirSync,writeFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {join} from "node:path";
function generate(source) {
 const check=(x,msg)=>{if(!x)throw Error(msg)};
 const blocks=[...source.matchAll(/"([0-9a-f]+)"/g)].map(m=>m[1]);
 check(blocks.length===256,"block count");
 const seed=new Map();
 for(let b=0;b<blocks.length;b++){check(blocks[b].length%6===0,"alignment");let prev=-1;for(let j=0;j<blocks[b].length;j+=6){const n=parseInt(blocks[b].slice(j,j+4),16),v=parseInt(blocks[b].slice(j+4,j+6),16)-128;check(n>prev&&v!==0,"record order/value");prev=n;seed.set(65536*b+n,v)}}
 check(seed.size===19136&&[...seed.values()].reduce((s,v)=>s+v*v,0)===8072064,"seed binding");
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 const residual=(v,k,m)=>{let z=0;for(let j=0;j<k;j++)z+=((m>>j)&1?-1:1)*v[m^(1<<j)];return z};
 let common=null;
 for(const [a,b] of [[0,1],[0,2],[1,2]]){
  const groups=new Map(),patterns=new Set();
  for(const [m,v] of seed){
   let key=m,u=0,k=0,sg=1;
   for(let j=0;j<8;j++){const p=3*j+a,q=3*j+b,mask=(1<<p)|(1<<q),bits=m&mask;if(bits===0||bits===mask)continue;key=(key&~mask)|(1<<p);if(bits===(1<<q)){u|=1<<k;if(q-p===2&&(m&(1<<(p+1))))sg=-sg}k++}
   if(!groups.has(key))groups.set(key,{k,vs:new Map()});const g=groups.get(key);check(g.k===k&&!g.vs.has(u),"sector collision");g.vs.set(u,sg*v)
  }
  check(groups.size===2392,"sector count");let count=0,coords=0;
  for(const {k,vs} of groups.values()){const v=Array.from({length:2**k},(_,i)=>vs.get(i)||0),d=v.reduce(gcd,0),sg=Math.sign(v.find(Boolean));check(d>0&&sg!==0,"nonzero sector");const t=v.map(x=>sg*x/d);check(t.every(Number.isSafeInteger),"normalization");for(let m=0;m<t.length;m++)check(residual(t,k,m)===0,"template residual");patterns.add(k+":"+t.join(","));count+=vs.size;coords+=v.length}
  check(count===19136&&coords===39856&&patterns.size===171,"sector inventory");
  if(common)check(patterns.size===common.size&&[...patterns].every(x=>common.has(x)),"plane template mismatch");else common=patterns;
 }
 const ts=[...common].sort().map((p,i)=>{const [k,s]=p.split(":");return {id:i,k:+k,v:s.split(",").map(Number)}});
 const counts={};for(const t of ts)counts[t.k]=(counts[t.k]||0)+1;
 const coord=ts.reduce((s,t)=>s+t.v.length,0);check(JSON.stringify(counts)===JSON.stringify({0:1,2:2,4:66,6:98,8:4})&&coord===8361,"inventory");
 const batches=[];for(const t of ts){let b=batches.at(-1);if(!b||b.k!==t.k||b.entries.length>=8||b.coords+t.v.length>256){b={id:batches.length,k:t.k,coords:0,entries:[]};batches.push(b)}b.entries.push(t);b.coords+=t.v.length}
 const pad=i=>String(i).padStart(3,"0"),tn=t=>"template_"+pad(t.id),bn=b=>"batch_"+pad(b.id);
 const prefix=`set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52ColorTemplates
open FCP.BFSSFixed52 FCP.BFSSMSYPackedMask
open scoped BigOperators

`;
 const files={},manifest=[];
 const add=(name,source,roots)=>{files[name+".lean"]=source;manifest.push({module:"diagnostics.Fixed52ColorTemplates."+name,file:name+".lean",roots:roots.map(r=>"FCP.BFSSFixed52ColorTemplates."+r)})};
 add("Basis",`import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52ColorResidual

${prefix}abbrev Entry := Σ k : ℕ, Fin (2 ^ k) → ℤ

def EntryZero (e : Entry) : Prop :=
  ∀ m : Fin (2 ^ e.1), templateResidual (k := e.1) e.2 m = 0

def chunkIndex (k n : ℕ) (h : 8 * n = 2 ^ k)
    (b : Fin n) (j : Fin 8) : Fin (2 ^ k) :=
  ⟨8 * b.val + j.val, by
    have hb := b.isLt
    have hj := j.isLt
    omega⟩

theorem template_zero_of_chunks (k n : ℕ) (h : 8 * n = 2 ^ k)
    (v : Fin (2 ^ k) → ℤ)
    (hc : ∀ (b : Fin n) (j : Fin 8),
      templateResidual (k := k) v (chunkIndex k n h b j) = 0)
    (m : Fin (2 ^ k)) : templateResidual (k := k) v m = 0 := by
  let b : Fin n := ⟨m.val / 8, by have hm := m.isLt; omega⟩
  let j : Fin 8 := ⟨m.val % 8, Nat.mod_lt _ (by decide)⟩
  have he : chunkIndex k n h b j = m := by
    apply Fin.ext
    change 8 * (m.val / 8) + m.val % 8 = m.val
    omega
  exact (congrArg (fun z => templateResidual (k := k) v z) he).symm.trans (hc b j)

#print axioms template_zero_of_chunks

theorem template_negative_control :
    templateResidual (k := 2) (fun m : Fin 4 => if m = 0 then 1 else 0) 1 ≠ 0 := by
  decide +kernel

#print axioms template_negative_control

end FCP.BFSSFixed52ColorTemplates
`,["template_zero_of_chunks","template_negative_control"]);
 for(const b of batches){
  let s=`import diagnostics.Fixed52ColorTemplates.Basis\n\n${prefix}`,roots=[];
  for(const t of b.entries){
   const name=tn(t),k=t.k,n=2**k;
   s+=`def ${name} (m : Fin (2 ^ ${k})) : ℤ :=\n  ([${t.v.join(", ")}] : List ℤ)[m.val]?.getD 0\n\n`;
   if(n<8){s+=`theorem ${name}_zero (m : Fin (2 ^ ${k})) :\n    templateResidual (k := ${k}) ${name} m = 0 := by\n  ${n===1?'fin_cases m; decide +kernel':'fin_cases m <;> decide +kernel'}\n\n`;}
   else {
    for(let c=0;c<n/8;c++)s+=`private theorem ${name}_chunk_${c} (j : Fin 8) :\n    templateResidual (k := ${k}) ${name} (chunkIndex ${k} ${n/8} (by decide) ${c} j) = 0 := by\n  fin_cases j <;> decide +kernel\n\n`;
    s+=`section\nattribute [local irreducible] templateResidual ${name} chunkIndex\n\nprivate theorem ${name}_chunks (b : Fin ${n/8}) (j : Fin 8) :\n    templateResidual (k := ${k}) ${name} (chunkIndex ${k} ${n/8} (by decide) b j) = 0 := by\n  fin_cases b\n${Array.from({length:n/8},(_,c)=>`  · exact ${name}_chunk_${c} j`).join("\n")}\n\ntheorem ${name}_zero (m : Fin (2 ^ ${k})) :\n    templateResidual (k := ${k}) ${name} m = 0 :=\n  template_zero_of_chunks ${k} ${n/8} (by decide) ${name} ${name}_chunks m\n\nend\n\n`;
   }
   s+=`#print axioms ${name}_zero\n\n`;roots.push(name+"_zero");
  }
  const name=bn(b);
  s+=`def ${name} : List Entry := [${b.entries.map(t=>`⟨${t.k}, ${tn(t)}⟩`).join(", ")}]\n\nsection\nattribute [local irreducible] templateResidual ${b.entries.map(t=>tn(t)).join(" ")}\n\ntheorem ${name}_zero (e : Entry) (he : e ∈ ${name}) : EntryZero e := by\n  simp only [${name}, List.mem_cons, List.not_mem_nil, or_false] at he\n`;
  if(b.entries.length===1)s+=`  subst e\n  exact ${tn(b.entries[0])}_zero\n`;
  else s+=`  rcases he with ${b.entries.map(()=> "rfl").join(" | ")}\n${b.entries.map(t=>`  · exact ${tn(t)}_zero`).join("\n")}\n`;
  s+=`\nend\n\n#print axioms ${name}_zero\n\nend FCP.BFSSFixed52ColorTemplates\n`;roots.push(name+"_zero");
  add("Batch"+pad(b.id),s,roots);
 }
 let s=batches.map(b=>`import diagnostics.Fixed52ColorTemplates.Batch${pad(b.id)}`).join("\n")+"\n\n"+prefix;
 s+=`def catalog : List Entry :=\n  ${batches.map(b=>bn(b)).join(" ++\n  ")}\n\ntheorem catalog_count : catalog.length = 171 := by\n  decide +kernel\n\n#print axioms catalog_count\n\nsection\nattribute [local irreducible] ${batches.map(b=>bn(b)).join(" ")}\n\ntheorem catalog_all_zero (e : Entry) (he : e ∈ catalog) : EntryZero e := by\n  simp only [catalog, List.mem_append] at he\n${batches.slice(0,-1).map((b,i)=>`  refine Or.elim ${i===0?"he":"h"+i} (${bn(b)}_zero e) ?_\n  intro h${i+1}`).join("\n")}\n  exact ${bn(batches.at(-1))}_zero e h${batches.length-1}\n\nend\n\n#print axioms catalog_all_zero\n\nend FCP.BFSSFixed52ColorTemplates\n`;
 add("Catalog",s,["catalog_count","catalog_all_zero"]);
 return {files,manifest:{templates:171,coordinates:coord,widthCounts:counts,batches:batches.length,entries:ts,modules:manifest}};
}
const [src,out]=process.argv.slice(2);
if(!src||!out)throw Error("usage: node generator.mjs seed.lean output-directory");
const data=readFileSync(src);
const blob=createHash("sha1").update("blob "+data.length+"\0").update(data).digest("hex");
if(blob!=="ea83d318f36e1a2f169169dffc7b5a6efcebda46")throw Error("seed blob mismatch");
const {files,manifest}=generate(data.toString("utf8"));
mkdirSync(out,{recursive:true});
for(const [name,source] of Object.entries(files))writeFileSync(join(out,name),source,{flag:"wx"});
writeFileSync(join(out,"manifest.json"),JSON.stringify({seedBlob:blob,...manifest},null,2)+"\n",{flag:"wx"});
