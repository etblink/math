// FPQ-0: external checkout only. No dependency installation or repo writes.
// node fpq0_axiom_audit.mjs --self-test
// node fpq0_axiom_audit.mjs /absolute/external/checkout /absolute/new/receipt-directory
// Requires separately provisioned Lean 4.36.0 and exact pinned dependencies.
// This runner is not itself a theorem qualification. Native replay outstanding.
import {execFileSync,spawnSync} from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
const PIN="91adefe6461210c45db016e24d90cbff62062886";
const groups=[
  {
    "module": "PaperLib.AlgebraicTopology.Sphere.DivisionHopf",
    "blob": "106b7893dedf4c8babe4a04afd1b968a794fe8bd",
    "roots": [
      "PaperLib.AlgebraicTopology.Sphere.euclideanFin16EquivOctonionFin2",
      "PaperLib.AlgebraicTopology.Sphere.octonionicHopfMap_def",
      "PaperLib.AlgebraicTopology.Sphere.octonionicHopfMap_octonionicHopfSection",
      "PaperLib.AlgebraicTopology.Sphere.range_euclideanOctonionicHopfFiber",
      "PaperLib.AlgebraicTopology.Sphere.surjective_euclideanOctonionicHopfMap"
    ]
  },
  {
    "module": "PaperLib.Algebra.Octonion.FanoBasis",
    "blob": "e5ba276b78b96d255c8ebdd85d94a157cc778564",
    "roots": [
      "OctonionModule.tupleLinearEquiv",
      "OctonionModule.fanoBasis_mul_anticomm",
      "OctonionModule.fanoBasis_triple_123",
      "OctonionModule.fanoBasis_triple_145",
      "OctonionModule.fanoBasis_triple_176",
      "OctonionModule.fanoBasis_triple_246",
      "OctonionModule.fanoBasis_triple_257",
      "OctonionModule.fanoBasis_triple_347",
      "OctonionModule.fanoBasis_triple_365"
    ]
  },
  {
    "module": "PaperLib.LinearAlgebra.QuantumInformation.FermionicCAR",
    "blob": "0efd1261235e88323f9656e7212b0b04603c4ba4",
    "roots": [
      "QuantumInformation.majoranaOp_anticomm"
    ]
  },
  {
    "module": "PaperLib.LinearAlgebra.QuantumInformation.MajoranaMonomials",
    "blob": "5896bf5a3483870a1b8b600375939aeaa9ecfe1e",
    "roots": [
      "QuantumInformation.majoranaBasis",
      "QuantumInformation.trace_majoranaMonomial_mul",
      "QuantumInformation.eq_sum_majoranaMonomial",
      "QuantumInformation.fermionParityOp_conj_majoranaMonomial",
      "QuantumInformation.isEvenFockOp_iff_trace_odd_zero"
    ]
  },
  {
    "module": "PaperLib.AlgebraicTopology.Sphere.HopfDegreeObstruction",
    "blob": "e40dcb0d2454dc82a9a6e8714a2ba6f6f0ef5e5d",
    "roots": [
      "PaperLib.AlgebraicTopology.Sphere.octonionicHopf_homotopic_comp_degree_obstruction"
    ],
    "controls": {
      "PaperLib.AlgebraicTopology.Sphere.octonionicHopf_homotopic_comp_degree_obstruction": "PaperLib.AlgebraicTopology.Sphere.euclideanHopfConstruction_homotopic_comp_degree_obstruction"
    }
  },
  {
    "module": "PaperLib.NumberTheory.LSeries.RiemannHypothesis",
    "blob": "c60b4bb899f5263c7b44dc3fa54db0e6c4714b56",
    "roots": [
      "PaperLib.RiemannZeta.re_eq_half_of_eq_zero",
      "PaperLib.RiemannZeta.riemannHypothesis_iff_completedRiemannZeta"
    ],
    "controls": {
      "PaperLib.RiemannZeta.re_eq_half_of_eq_zero": "PaperLib.RiemannZeta.re_eq_half_of_eq_zero"
    }
  }
];
function parseAxioms(s, roots) {
 const out = {};
 const re = /'([^'\r\n]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms\.?)/g;
 for (const m of s.matchAll(re)) {
   if (!roots.includes(m[1]) || Object.hasOwn(out,m[1])) throw Error("unexpected or duplicate root: "+m[1]);
   const a = m[2] ? m[2].split(",").map(x=>x.trim()).filter(Boolean) : [];
   if (new Set(a).size !== a.length) throw Error("duplicate axiom: "+m[1]);
   out[m[1]]=a;
 }
 for(const root of roots) if(!Object.hasOwn(out,root)) throw Error("missing root: "+root);
 return out;
}
function validateAxioms(report, control = {}) {
 const allowed = new Set(["propext","Classical.choice","Quot.sound"]);
 for(const [root, axioms] of Object.entries(report)){
   const extra=axioms.filter(a=>!allowed.has(a));
   if(Object.hasOwn(control,root)){
     if(extra.length!==1||!extra[0].endsWith(control[root]+".megatheoremAx")) throw Error("wrong negative control: "+root+" "+extra);
   }else if(extra.length)throw Error("forbidden axiom: "+root+" "+extra);
 }
}
function selfTest(){
 const root="Example.foo", neg="Example.bar";
 const expectFail=f=>{let failed=false;try{f()}catch{failed=true}if(!failed)throw Error("fixture unexpectedly passed");};
 validateAxioms(parseAxioms("file.lean:3:0: info: 'Example.foo' depends on axioms: [propext,\n Classical.choice, Quot.sound]",[root]));
 validateAxioms(parseAxioms("'Example.foo' does not depend on any axioms",[root]));
 validateAxioms(parseAxioms("'Example.bar' depends on axioms: [propext, _private.Example.0.Example.bar.megatheoremAx]",[neg]),{[neg]:neg});
 expectFail(()=>parseAxioms("",[root]));
 expectFail(()=>parseAxioms("'Example.foo' depends on axioms: []\n'Example.foo' depends on axioms: []",[root]));
 expectFail(()=>parseAxioms("'Example.unexpected' depends on axioms: []",[root]));
 expectFail(()=>validateAxioms(parseAxioms("'Example.foo' depends on axioms: [sorryAx]",[root])));
 expectFail(()=>validateAxioms(parseAxioms("'Example.foo' depends on axioms: [_private.Example.0.Example.foo.megatheoremAx]",[root])));
 expectFail(()=>validateAxioms(parseAxioms("'Example.bar' depends on axioms: [propext]",[neg]),{[neg]:neg}));
 expectFail(()=>validateAxioms(parseAxioms("'Example.bar' depends on axioms: [sorryAx, Example.bar.megatheoremAx]",[neg]),{[neg]:neg}));
 return {fixtures:10,pass:10};
}
if(process.argv[2]==="--self-test"){console.log(JSON.stringify(selfTest()));process.exit(0)}
const [checkoutArg,receiptArg]=process.argv.slice(2);
if(!checkoutArg||!receiptArg)throw Error("supply external checkout and new receipt directory");
const cwd=fs.realpathSync(checkoutArg),receipt=path.resolve(receiptArg);
if(receipt===cwd||receipt.startsWith(cwd+path.sep))throw Error("receipt must be outside checkout");
fs.mkdirSync(receipt,{recursive:false});
const git=(args,dir=cwd)=>execFileSync("git",args,{cwd:dir,encoding:"utf8"}).trim();
function preflight(){
 if(git(["rev-parse","HEAD"])!==PIN)throw Error("wrong checkout");
 if(git(["status","--porcelain","--untracked-files=no"]))throw Error("dirty tracked sources");
 if(fs.readFileSync(path.join(cwd,"lean-toolchain"),"utf8").trim()!=="leanprover/lean4:v4.36.0")throw Error("wrong toolchain pin");
 if(git(["hash-object","lake-manifest.json"])!=="e479ef2b019d18bfda3b7efaea7d97f769c189a6")throw Error("manifest mismatch");
 const manifest=JSON.parse(fs.readFileSync(path.join(cwd,"lake-manifest.json"),"utf8"));
 for(const pkg of manifest.packages){
   const dir=path.join(cwd,".lake","packages",pkg.name.replace(/^«|»$/g,""));
   if(git(["rev-parse","HEAD"],dir)!==pkg.rev||git(["status","--porcelain","--untracked-files=no"],dir))throw Error("dependency pin/cleanliness mismatch "+pkg.name);
 }
 for(const g of groups){
   const p=g.module.replaceAll(".","/")+".lean";
   if(git(["hash-object",p])!==g.blob)throw Error("source blob mismatch "+p);
 }
}
function run(label,cmd,args){
 const r=spawnSync(cmd,args,{cwd,encoding:"utf8",maxBuffer:64*1024*1024});
 fs.writeFileSync(path.join(receipt,label+".stdout"),r.stdout||"");
 fs.writeFileSync(path.join(receipt,label+".stderr"),r.stderr||"");
 if(r.error||r.status!==0)throw Error(label+" failed: "+(r.error||r.status));
 return (r.stdout||"")+"\n"+(r.stderr||"");
}
const results=[];
try{
 selfTest();preflight();
 const version=run("version","lake",["env","lean","--version"]);
 if(!/\b4\.36\.0\b/.test(version))throw Error("unexpected actual Lean version");
 for(const [i,g] of groups.entries()){
   const label="group-"+i;
   run(label+"-build","lake",["build","+"+g.module]);
   const source="import "+g.module+"\nset_option warningAsError true\n"+g.roots.map(r=>"#print axioms "+r).join("\n")+"\n";
   const p=path.join(receipt,label+".lean");
   fs.writeFileSync(p,source);
   const report=parseAxioms(run(label+"-axioms","lake",["env","lean",p]),g.roots);
   validateAxioms(report,g.controls||{});
   results.push({module:g.module,blob:g.blob,report,controls:g.controls||{}});
 }
 preflight();
 fs.writeFileSync(path.join(receipt,"result.json"),JSON.stringify({status:"ROOT_ALLOWLIST_AND_NEGATIVE_CONTROLS_PASSED",pin:PIN,results},null,2));
}catch(e){
 fs.writeFileSync(path.join(receipt,"result.json"),JSON.stringify({status:"INCOMPLETE_OR_FAILED",pin:PIN,reason:String(e),results},null,2));
 throw e;
}
