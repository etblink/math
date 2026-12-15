// Deterministic D2 source-bound exchange certificate expansion.
import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
function generate(seedText,shard){
 const root="diagnostics.Fixed52ExchangeChunks.",ns="FCP.BFSSFixed52ExchangeChunks.",mod="OAI.MathematicalPhysics.BFSS.Contrib.Kotler.";
 const raw=[...seedText.matchAll(/"([0-9a-f]+)"/g)].map(x=>x[1]),assert=(x,msg)=>{if(!x)throw Error(msg)},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),lit=rs=>"["+rs.map(([m,v])=>`(${m}, ${v})`).join(", ")+"]",sort=rs=>[...rs].sort((a,b)=>a[0]-b[0]||a[1]-b[1]),tag=(k,b)=>k+String(b).padStart(3,"0");
 assert(raw.length===256&&raw.every(s=>s.length%6===0),"seed blocks");
 const ex=m=>{const k=(m^(m>>>1))&4793490;return m^k^(k<<1)},sign=m=>{let s=1;for(let j=0;j<8;j++)if(((m>>>(3*j+1))&3)===3)s=-s;return s},map=([m,v])=>[ex(m),sign(m)*v],dest=b=>ex(b<<16)>>>16;
 const records=raw.map((s,b)=>[...s.matchAll(/([0-9a-f]{4})([0-9a-f]{2})/g)].map(x=>[(b<<16)+parseInt(x[1],16),parseInt(x[2],16)-128]));
 assert(records.flat().length===19136&&records.every(rs=>rs.length>0&&rs.every((r,i)=>r[1]!==0&&(i===0||rs[i-1][0]<r[0]))),"record inventory");
 // Independent per-bit permutation, sign and full support audit.
 for(let b=0;b<256;b++){for(const [m,v] of records[b]){let q=0,s=1;for(let j=0;j<8;j++){let a=(m>>>(3*j))&7;q|=((a&1)|((a&2)<<1)|((a&4)>>1))<<(3*j);if((a&6)===6)s=-s}assert(q===ex(m)&&s===sign(m)&&ex(q)===m&&(q>>>16)===dest(b),"independent exchange");}assert(eq(sort(records[b].map(map)),records[dest(b)]),"signed multiset");}
 const orbits=[];for(let b=0;b<256;b++){let c=dest(b);assert(dest(c)===b,"block involution");if(b<=c)orbits.push(b===c?[b]:[b,c])}
 assert(orbits.length===144&&orbits.filter(g=>g.length===1).length===32,"orbit inventory");
 const weight=g=>g.reduce((n,b)=>n+records[b].length,0),ss=Array.from({length:8},(_,i)=>({i,groups:[],n:0}));
 for(const k of [2,1])for(const g of orbits.filter(g=>g.length===k).sort((a,b)=>weight(b)-weight(a)||a[0]-b[0])){const s=ss.filter(s=>s.groups.filter(x=>x.length===k).length<(k===2?14:4)).sort((a,b)=>a.n-b.n||a.i-b.i)[0];s.groups.push(g);s.n+=weight(g)}
 assert(eq(ss.flatMap(s=>s.groups.flat()).sort((a,b)=>a-b),Array.from({length:256},(_,i)=>i)),"complete disjoint cover");assert(ss.every(s=>s.groups.length===18&&s.groups.flat().length===32&&s.n===(s.i<4?2398:2386)),"shard balance");
 assert(Number.isInteger(shard)&&shard>=0&&shard<8,"shard selector");
 const {groups,n}=ss[shard],blocks=groups.flat().sort((a,b)=>a-b),files=[];
 function add(name,imports,body,roots){const p="lean/"+(root+name).replaceAll(".","/")+".lean";const s=imports.map(x=>"import "+x).join("\n")+`\n\nset_option autoImplicit false\nset_option warningAsError true\nset_option maxRecDepth 4096\n\nnamespace ${ns+name}\nopen OAI.BFSSQuantum FCP.BFSSFixed52\n\n`+body+`\nend ${ns+name}\n`;assert(eq([...s.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),roots),"root inventory");files.push({path:p,module:root+name,content:s,roots:roots.map(r=>ns+name+"."+r),reused:/^[BT](036|041|050)$/.test(name)})}
 for(const b of blocks){
  const rs=records[b],mapped=rs.map(map),chunks=[];for(let i=0;i<rs.length;i+=4)chunks.push({rs:rs.slice(i,i+4),text:raw[b].slice(6*i,6*(i+4))});const n=chunks.length;
  let body=`/-! Literal block ${b}, pinned to the exact original six-character records. -/\nprivate def textRecords (b : Fin 256) (s : String) : List (ℕ × ℤ) :=\n  (blockRecords s.toList).map fun r => (65536 * b.val + r.1, r.2)\n\nprivate theorem textRecords_append (b : Fin 256) (s t : String)\n    (h : s.toList.length % 6 = 0) :\n    textRecords b (s ++ t) = textRecords b s ++ textRecords b t := by\n  unfold textRecords\n  rw [String.toList_append, blockRecords_append_aligned _ _ h, List.map_append]\n\n`;
  for(let j=0;j<n;j++){const c=chunks[j];body+=`private def src${j} : List (ℕ × ℤ) := ${lit(c.rs)}\nprivate def dst${j} : List (ℕ × ℤ) := ${lit(c.rs.map(map))}\n\nprivate theorem decode${j} : textRecords ${b} "${c.text}" = src${j} := by\n  decide +kernel\n\nprivate theorem transform${j} : src${j}.map exchangeRecord = dst${j} := by\n  decide +kernel\n\n`}
  const suffix=(j,kind)=>j===n?(kind==="text"?'""':"[]"):`(${kind==="text"?`"${chunks[j].text}"`:kind+j} ++ ${suffix(j+1,kind)})`;
  body+=`private theorem decodeTail${n} : textRecords ${b} "" = [] := rfl\nprivate theorem mapTail${n} : ([] : List (ℕ × ℤ)).map exchangeRecord = [] := rfl\n\n`;
  for(let j=n-1;j>=0;j--)body+=`private theorem decodeTail${j} :\n    textRecords ${b} ${suffix(j,"text")} = ${suffix(j,"src")} := by\n  exact (textRecords_append ${b} "${chunks[j].text}" ${suffix(j+1,"text")} (by decide +kernel)).trans\n    (congrArg₂ List.append decode${j} decodeTail${j+1})\n\nprivate theorem mapTail${j} :\n    (${suffix(j,"src")}).map exchangeRecord = ${suffix(j,"dst")} := by\n  rw [List.map_append, transform${j}, mapTail${j+1}]\n\n`;
  body+=`def records : List (ℕ × ℤ) := ${lit(rs)}\ndef mapped : List (ℕ × ℤ) := ${lit(mapped)}\n\ntheorem source_eq : colorSourceBlock ${b} = records := by\n  change textRecords ${b} (seedBlocks[${b}]?.getD "") = records\n  calc\n    _ = textRecords ${b} ${suffix(0,"text")} :=\n      congrArg (textRecords ${b}) (by decide +kernel)\n    _ = ${suffix(0,"src")} := decodeTail0\n    _ = _ := rfl\n\n#print axioms source_eq\n\ntheorem map_eq : records.map exchangeRecord = mapped := by\n  calc\n    _ = (${suffix(0,"src")}).map exchangeRecord := rfl\n    _ = ${suffix(0,"dst")} := mapTail0\n    _ = _ := rfl\n\n#print axioms map_eq\n\nprivate theorem bounded_check : (records.all fun r => decide (r.1 < 2 ^ 24)) = true := by\n  decide +kernel\n\ntheorem source_bounded : ∀ r ∈ records, r.1 < 2 ^ 24 :=\n  fun r hr => of_decide_eq_true ((List.all_eq_true.mp bounded_check) r hr)\n\n#print axioms source_bounded\n`;
  add(tag("B",b),[mod+"BFSSFixed52ExchangeRecordBinding",mod+"BFSSFixed52ChunkDecoder"],body,["source_eq","map_eq","source_bounded"]);
 }
 function leafPerm(lhs,rhs){if(!rhs.length)return "List.Perm.refl ([] : List (ℕ × ℤ))";const a=rhs[0],i=lhs.findIndex(x=>eq(x,a));assert(i>=0,"leaf");const l=lhs.slice(0,i),r=lhs.slice(i+1),x=`(${a[0]}, ${a[1]})`;return `(List.perm_middle (a := (${x} : ℕ × ℤ)) (l₁ := ${lit(l)}) (l₂ := ${lit(r)})).trans (List.Perm.cons ${x} (${leafPerm(l.concat(r),rhs.slice(1))}))`}
 function permTree(tag,lhs,rhs){assert(eq(sort(lhs),rhs),"perm tree "+tag);let s=`private def ${tag}_in : List (ℕ × ℤ) := ${lit(lhs)}\nprivate def ${tag}_out : List (ℕ × ℤ) := ${lit(rhs)}\n\n`;if(rhs.length<=8)return s+`private theorem ${tag}_perm : ${tag}_in.Perm ${tag}_out := by\n  exact ${leafPerm(lhs,rhs)}\n\n`;const mid=Math.floor(rhs.length/2),pivot=rhs[mid][0],left=lhs.filter(r=>r[0]<pivot),right=lhs.filter(r=>r[0]>=pivot),a=tag+"L",z=tag+"R",p=`(fun r : ℕ × ℤ => decide (r.1 < ${pivot}))`,np=`(fun r : ℕ × ℤ => !decide (r.1 < ${pivot}))`;return permTree(a,left,rhs.slice(0,mid))+permTree(z,right,rhs.slice(mid))+s+`private theorem ${tag}_left : ${tag}_in.filter ${p} = ${a}_in := by\n  decide +kernel\n\nprivate theorem ${tag}_right : ${tag}_in.filter ${np} = ${z}_in := by\n  decide +kernel\n\nprivate theorem ${tag}_join : ${tag}_out = ${a}_out ++ ${z}_out := rfl\n\nsection\nattribute [local irreducible] ${tag}_in ${tag}_out ${a}_in ${a}_out ${z}_in ${z}_out\n\nprivate theorem ${tag}_perm : ${tag}_in.Perm ${tag}_out := by\n  have hp := List.filter_append_perm ${p} ${tag}_in\n  rw [${tag}_left, ${tag}_right] at hp\n  rw [${tag}_join]\n  exact hp.symm.trans (${a}_perm.append ${z}_perm)\n\nend\n\n`}
 for(const b of blocks){const d=dest(b),a=ns+tag("B",b),z=ns+tag("B",d);let body=permTree("tree",records[b].map(map),records[d]);
 body+=`theorem mapped_perm : ((colorSourceBlock ${b}).map exchangeRecord).Perm (colorSourceBlock ${d}) := by\n  rw [${a}.source_eq, ${a}.map_eq${d===b?"":", "+z+".source_eq"}]\n  exact tree_perm\n\n#print axioms mapped_perm\n\ntheorem block_transport (m : Occupation) :\n    recordSum (exchangeMask m).val (colorSourceBlock ${d}) =\n      exchangeSign m * recordSum m.val (colorSourceBlock ${b}) := by\n  have hb : ∀ r ∈ colorSourceBlock ${b}, r.1 < 2 ^ 24 := by\n    rw [${a}.source_eq]\n    exact ${a}.source_bounded\n  calc\n    _ = recordSum (exchangeMask m).val ((colorSourceBlock ${b}).map exchangeRecord) :=\n      (recordSum_perm_color _ mapped_perm).symm\n    _ = _ := exchangeRecord_sum _ hb m\n\n#print axioms block_transport\n`;
 add(tag("T",b),[...new Set([root+tag("B",b),root+tag("B",d)])],body,["mapped_perm","block_transport"]);}
 const gl=g=>"["+g.join(", ")+"]", inv=bs=>`∀ m : Occupation, recordSum (exchangeMask m).val (exchangeGroupRecords ${bs}) =\n      exchangeSign m * recordSum m.val (exchangeGroupRecords ${bs})`;
 let body=`private theorem invariant_append (bs cs : List (Fin 256))\n    (hb : ${inv("bs")})\n    (hc : ${inv("cs")}) :\n    ${inv("(bs ++ cs)")} := by\n  intro m\n  unfold exchangeGroupRecords at *\n  rw [List.flatMap_append, recordSum_append_color, recordSum_append_color, hb m, hc m, mul_add]\n\n`;
 for(let i=0;i<groups.length;i++){let g=groups[i];body+=`private theorem orbit${i} : ${inv(gl(g))} := by\n  intro m\n`;if(g.length===1)body+=`  have hp : exchangeGroupRecords ${gl(g)} = colorSourceBlock ${g[0]} := by\n    simp [exchangeGroupRecords]\n  rw [hp]\n  exact ${ns+tag("T",g[0])}.block_transport m\n\n`;else body+=`  have hp : exchangeGroupRecords ${gl(g)} = colorSourceBlock ${g[0]} ++ colorSourceBlock ${g[1]} := by\n    simp [exchangeGroupRecords]\n  rw [hp, recordSum_append_color, recordSum_append_color,\n    ${ns+tag("T",g[1])}.block_transport, ${ns+tag("T",g[0])}.block_transport]\n  ring\n\n`;}
 let expr=gl(groups.at(-1)),proof=`orbit${groups.length-1}`;for(let i=groups.length-2;i>=0;i--){proof=`(invariant_append ${gl(groups[i])} ${expr} orbit${i} ${proof})`;expr=`(${gl(groups[i])} ++ ${expr})`}
 body+=`def blocks : List (Fin 256) := ${gl(groups.flat())}\n\ntheorem shard_exchange : ${inv("blocks")} := by\n  exact ${proof}\n\n#print axioms shard_exchange\n`;
 add("Shard"+shard,blocks.map(b=>root+tag("T",b)),body,["shard_exchange"]);
 return {shard,groups,blocks:groups.flat(),records:n,files};
}
const [shardArg,outArg]=process.argv.slice(2);
if(!/^[0-7]$/.test(shardArg??"")||!outArg)throw Error("usage: node generator.mjs SHARD NEW_OUTPUT_DIR");
const seed=fs.readFileSync("lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/BFSSFixed52SeedData.lean");
const blob=crypto.createHash("sha1").update("blob "+seed.length+"\0").update(seed).digest("hex");
if(blob!=="ea83d318f36e1a2f169169dffc7b5a6efcebda46")throw Error("frozen seed drift");
const result=generate(seed.toString("utf8"),Number(shardArg));
fs.mkdirSync(outArg);
const manifest={shard:result.shard,groups:result.groups,blocks:result.blocks,records:result.records,modules:[]};
for(const f of result.files){
 const bytes=Buffer.from(f.content);
 if(f.reused&&!bytes.equals(fs.readFileSync(f.path)))throw Error("D2 pilot source mismatch "+f.path);
 const dst=path.join(outArg,f.path);fs.mkdirSync(path.dirname(dst),{recursive:true});fs.writeFileSync(dst,bytes);
 manifest.modules.push({path:f.path,module:f.module,roots:f.roots,reused:f.reused,sha256:crypto.createHash("sha256").update(bytes).digest("hex")});
}
fs.writeFileSync(path.join(outArg,"manifest.json"),JSON.stringify(manifest,null,2)+"\n");
console.log("BA GENERATED",manifest.shard,manifest.records,manifest.modules.length);
