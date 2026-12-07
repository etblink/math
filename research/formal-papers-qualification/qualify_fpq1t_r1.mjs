// FPQ-1T R1: isolated pinned Mathlib checkout, without unrelated project packages.
// Usage: node research/formal-papers-qualification/qualify_fpq1t_r1.mjs --approved-sha <full HEAD> --evidence <absolute directory outside checkout> --mathlib <absolute provisioned checkout>
// Run with --self-test for pure fixture checks (no Git or Lean).
import {spawnSync} from 'node:child_process';
import {mkdirSync,writeFileSync,readFileSync,existsSync,copyFileSync,statSync,mkdtempSync,realpathSync} from 'node:fs';
import {join,resolve,relative,isAbsolute,dirname} from 'node:path';
import {tmpdir} from 'node:os';
import {createHash} from 'node:crypto';
function requireOk(x,m){if(!x)throw new Error(m)}
function validateReports(log,expected){
  requireOk(!/\b(?:sorryAx|unsolved goals|unknown identifier)\b|(?:^|\n)[^\n]*\b(?:warning|error)(?:\([^)]*\))?:/i.test(log),"forbidden diagnostic");
  const re=/'([^'\r\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/g;
  const found=new Map();
  for(const m of log.matchAll(re)){
    requireOk(expected.includes(m[1]),"unexpected root: "+m[1]);
    requireOk(!found.has(m[1]),"duplicate root: "+m[1]);
    const ax=(m[2]??"").split(",").map(s=>s.trim()).filter(Boolean);
    requireOk(ax.every(a=>["propext","Classical.choice","Quot.sound"].includes(a)),"forbidden axiom");
    found.set(m[1],ax);
  }
  requireOk(found.size===expected.length,"missing report");
  return Object.fromEntries(found);
}
function sourceCheck(src,expected,imports){
  const clean=src.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  requireOk(!/\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide)\b/.test(clean),"forbidden source token");
  requireOk(JSON.stringify([...clean.matchAll(/^import (\S+)$/gm)].map(m=>m[1]))===JSON.stringify(imports),"import drift");
  requireOk(JSON.stringify([...clean.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]))===JSON.stringify(expected),"root drift");
  for(const s of ["set_option autoImplicit false","set_option warningAsError true"])requireOk(clean.includes(s),"missing option "+s);
}
function selfTest(){
  const r=["A.x","A.y"], good="'A.x' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n'A.y' does not depend on any axioms";
  requireOk(Object.keys(validateReports(good,r)).length===2,"allowed reports");
  requireOk(Object.keys(validateReports("'A.x' depends on axioms: [propext]\n'A.y' depends on axioms: []",r)).length===2,"subset");
  let rejected=0;
  for(const log of [good.replace("Quot.sound","sorryAx"),good.replace("Quot.sound","Custom.ax"),good.split("\n'A.y'")[0],good+"\n'A.x' does not depend on any axioms",good+"\n'A.z' does not depend on any axioms",good+"\nfoo.lean:3:2: warning: unused argument",good+"\nfoo.lean:3:2: error: failed",good.replace("'A.y'","'A.z'")]){
    try{validateReports(log,r)}catch{rejected++}
  }
  requireOk(rejected===8,"negative report controls");
  const src="import Mathlib.X\n/- axiom in comment -/\nset_option autoImplicit false\nset_option warningAsError true\n#print axioms A.x\n";
  sourceCheck(src,["A.x"],["Mathlib.X"]);
  let sr=0;
  for(const s of [src+"axiom fake : False",src.replace("Mathlib.X","PaperLib.X"),src.replace("A.x","A.y"),src.replace("autoImplicit false","autoImplicit true")]){
    try{sourceCheck(s,["A.x"],["Mathlib.X"])}catch{sr++}
  }
  requireOk(sr===4,"negative source controls");
  return {positive:3,negative:12};
}
const roots={"core":["FPQPolarCore.sylvester_pair_bound","FPQPolarCore.sylvester_lower_bound","FPQPolarCore.orthogonal_sum_bound","FPQPolarCore.polar_gap_constant"],"consumer":["FPQPolarConsumer.sylvester_kernel_trivial","FPQPolarConsumer.strict_quarter_of_components"]};
const adapterRoots=['FPQRectangular.sylvester_residual','FPQRectangular.perpendicular_residual','FPQRectangular.components_orthogonal','FPQRectangular.components_sum'];
const adapterConsumerRoots=['FPQRectangularConsumer.tangential_residual_bound','FPQRectangularConsumer.rectangular_component_bound'];
const normRoots=['FPQRectangularNorm.isometry_norm_le_one','FPQRectangularNorm.complement_norm_le_one','FPQRectangularNorm.coercive_vector_lower','FPQRectangularNorm.coercive_right_factor_bound'];
const normConsumerRoots=['FPQRectangularNormConsumer.tangential_component_bound','FPQRectangularNormConsumer.perpendicular_component_bound','FPQRectangularNormConsumer.rectangular_polar_error_bound'];
const thresholdRoots=['FPQPolarThreshold.perturbed_factor_vector_lower','FPQPolarThreshold.threshold_ratios'];
const thresholdConsumerRoots=['FPQPolarThresholdConsumer.strict_quarter_at_one_seventh'];
const positiveRoots=['FPQPositiveFactor.quadratic_lower_of_positive_vector_lower'];
const positiveConsumerRoots=['FPQPositiveFactorConsumer.strict_quarter_of_positive_factor'];
const sqrtRoots=['FPQPositiveSqrt.positive_diagonal','FPQPositiveSqrt.diagonal_apply_basis','FPQPositiveSqrt.exists_positive_square_root'];
const sqrtConsumerRoots=['FPQPositiveSqrtConsumer.gram_square_root'];
const existenceRoots=['FPQPolarExistence.input_vector_lower','FPQPolarExistence.exists_polar_isometry','FPQPolarExistence.injective_of_vector_lower'];
const existenceConsumerRoots=['FPQPolarExistenceConsumer.exists_stable_polar_factorization'];
const uniquenessRoots=['FPQPolarUniqueness.square_root_unique','FPQPolarUniqueness.polar_isometry_unique'];
const uniquenessConsumerRoots=['FPQPolarUniquenessConsumer.polar_factors_unique'];
const gapRoots=['FPQGap.vector_lower_of_isometric_reference','FPQGap.interpolation_vector_lower','FPQGap.eigenvalue_abs_lower'];
const gapConsumerRoots=['FPQGapConsumer.exists_gapped_polar_interpolation'];
const readoutRoots=['FPQReadoutNorm.opNorm_le_of_basis_sum','FPQReadoutNorm.realization_norm_le_four','FPQReadoutNorm.readout_norm_le_four'];
const readoutConsumerRoots=['FPQReadoutNormConsumer.exists_gapped_normalized_interpolation'];
const carrierRoots=['FPQMatrixCarrier.realization_column','FPQMatrixCarrier.normalized_column_sum'];
const carrierConsumerRoots=['FPQMatrixCarrierConsumer.concrete_realization_norm','FPQMatrixCarrierConsumer.concrete_readout_norm'];
const gammaRoots=['FPQGammaCoordinates.integer_gram','FPQGammaCoordinates.matrixOf_gamma','FPQGammaCoordinates.gamma_matrix_symmetric','FPQGammaCoordinates.gamma_coords_orthonormal'];
const gammaConsumerRoots=['FPQGammaCoordinatesConsumer.gamma_realization_column','FPQGammaCoordinatesConsumer.gamma_realized_gram'];
const gammaOriginal='lean/OAI/MathematicalPhysics/BFSS/Contrib/Kotler/SU2RealGammaProbe.lean';
const bfssCore='lean/OAI/MathematicalPhysics/BFSS/Core.lean';
const frameRoots=['FPQGammaFrame.frame_apply','FPQGammaFrame.frame_isometry','FPQGammaFrame.frame_matrix','FPQGammaFrame.frame_matrix_symmetric'];
const frameConsumerRoots=['FPQGammaFrameConsumer.frame_column','FPQGammaFrameConsumer.frame_adjoint_comp_self'];
const cliffordRoots=["FPQCliffordSquare.gamma_eq","FPQCliffordSquare.gamma_anticomm","FPQCliffordSquare.frame_square"];
const cliffordConsumerRoots=["FPQCliffordSquareConsumer.unit_reference_matrix_involution"];
const concreteRoots=["FPQConcreteGap.realization_selfadjoint","FPQConcreteGap.realization_involution","FPQConcreteGap.reference_isometry","FPQConcreteGap.polar_symmetry","FPQConcreteGap.interpolation_selfadjoint"];
const concreteConsumerRoots=["FPQConcreteGapConsumer.exists_uniform_gamma_gap"];
const imports=["Mathlib.Analysis.InnerProductSpace.Adjoint","Mathlib.Analysis.Normed.Module.FiniteDimension","Mathlib.Topology.Order.Compact","Mathlib.Tactic.Linarith","Mathlib.Tactic.Ring","Mathlib.Tactic.NormNum"];
const p='research/formal-papers-qualification/';
const pins={
 [p+'native-draft/FPQConcreteGap.lean']:'92d5404604380bc3be8194dad51a27129c25ca60',
 [p+'native-draft/FPQConcreteGapConsumer.lean']:'9aa89c50d4bf01afa42563ee5b5b7ec8dce74386',
 [p+'native-draft/FPQCliffordSquare.lean']:'a5c6ca336fd6f853a7c29f81b12f0cd8ae78e0b1',
 [p+'native-draft/FPQCliffordSquareConsumer.lean']:'8220f87b00d228a6468e9928d50747c93feb6a01',
 [p+'native-draft/FPQGammaFrame.lean']:'255c70480d3ba0254a927ddcc51659171ffb719e',
 [p+'native-draft/FPQGammaFrameConsumer.lean']:'f8782dbec314017276784c4bab9a019dd792799a',
 [gammaOriginal]:'b9b8192055c70f0d001d7982669b9823c55562ed',
 [bfssCore]:'9882359ced78b0a3bd7e2f057974bd0a031b3e60',
 [p+'native-draft/FPQGammaCoordinates.lean']:'6ec43c3f7ae02da58eb00d3f0052faa297e097cd',
 [p+'native-draft/FPQGammaCoordinatesConsumer.lean']:'67820d7cc5cde716cfb0e1e38fe2b1ce872e2539',
 [p+'native-draft/FPQMatrixCarrier.lean']:'62827b6bc9a7ab7156c44f8de7e86c5234eb794a',
 [p+'native-draft/FPQMatrixCarrierConsumer.lean']:'794eda9e4496da9739d281cf9fd03a6a6146f9ad',
 [p+'native-draft/FPQReadoutNorm.lean']:'2e4addad8e8ee912ba1bc42414c6fd7ffc63cf9f',
 [p+'native-draft/FPQReadoutNormConsumer.lean']:'fe12f2c54c7156b9568177211855da1b82b27ad9',
 [p+'native-draft/FPQGap.lean']:'0986d2a06729fca13ef52b2cf35e742e5b914bbb',
 [p+'native-draft/FPQGapConsumer.lean']:'334d54a19e5b2d4d0d3922b9fed3eda13f0b7b34',
 [p+'native-draft/FPQPolarUniqueness.lean']:'77059f56ec1cf34a645e564d6362f9113c3baf9e',
 [p+'native-draft/FPQPolarUniquenessConsumer.lean']:'17f7583150f87b2af52c83ed40527fa620c8ee9a',
 [p+'native-draft/FPQPolarExistence.lean']:'f6cf94970ebd382c5671fac35222311ee5cc2031',
 [p+'native-draft/FPQPolarExistenceConsumer.lean']:'45b6f67016618e22a8dfd43fe595c56ced30d167',
 [p+'native-draft/FPQPositiveSqrt.lean']:'e20bb91d5abe9db4404dbb09127429bf73ef18dd',
 [p+'native-draft/FPQPositiveSqrtConsumer.lean']:'ddfb738418724f15dc997a85734d31a4d87b95ae',
 [p+'native-draft/FPQPositiveFactor.lean']:'d4c58e1c8009dad406702854833ac11099527cd8',
 [p+'native-draft/FPQPositiveFactorConsumer.lean']:'a5912515ecbd142a24aa1ace03d30c88f2bbf660',
 [p+'native-draft/FPQPolarThreshold.lean']:'caa299f3fe38c08844d5f1e8761f8d2211e4d39f',
 [p+'native-draft/FPQPolarThresholdConsumer.lean']:'fe3fb5992109624cc7a9a4c579dbd3a92801728c',
 [p+'native-draft/FPQRectangularNorm.lean']:'3234d2774b16d94513f2d16bf7057f2b0488ff5c',
 [p+'native-draft/FPQRectangularNormConsumer.lean']:'f95cd28b4f244fcef7ef26c34beec7f84f6c4863',
 [p+'native-draft/FPQRectangular.lean']:'92e1f2f9b9ac9d5ae503089123708e286844bccb',
 [p+'native-draft/FPQRectangularConsumer.lean']:'377426e00943616346a8040d2fe1596a36915c0e',
 'lean/lean-toolchain':'ba8ebf2dbaf6a668cd2a0e086186d6d569b69ff5',
 'lean/lake-manifest.json':'67d01d2717d0aaff59fb8814bb53581b961f42b4',
 [p+'native-draft/FPQPolarCore.lean']:'b3d76aa85c65535d19a7297bd38b923252514126',
 [p+'native-draft/FPQPolarConsumer.lean']:'ccc07bfac72a2eeb307c9c6fec762fbed86bf7d3',
 [p+'fpq1e_rectangular_polar_replay.mjs']:'6444afb84f92baec6a811f9409583d94002c73bb',
 [p+'fpq1f_sylvester_pair_replay.mjs']:'48bbce56120392ab2d1d553129f826e5aed2e7ab'
};
const baseline='209fbeb4930fd06426a9a1d3fec2af142042e7f0';
const reviewed='7f9b96dca024e8a2e263dbeac1b7b61720216a16';
const argv=process.argv.slice(2);
if(argv.length===1&&argv[0]==='--self-test'){console.log(JSON.stringify(selfTest()));process.exit(0)}
requireOk(argv.length===6&&argv[0]==='--approved-sha'&&argv[2]==='--evidence'&&argv[4]==='--mathlib'&&isAbsolute(argv[5])&&/^[0-9a-f]{40}$/.test(argv[1])&&isAbsolute(argv[3]),'exact approved SHA and absolute evidence path required');
const approved=argv[1];
function git(args,cwd=process.cwd()){
 const r=spawnSync('git',args,{cwd,encoding:'utf8',maxBuffer:16*1024*1024});
 requireOk(r.status===0,'git '+args.join(' ')+': '+r.stderr);
 return r.stdout.trim();
}
const root=realpathSync(git(['rev-parse','--show-toplevel']));
const evidence=resolve(argv[3]);
requireOk(relative(root,evidence).startsWith('../'),'evidence must be outside repository');
requireOk(!existsSync(evidence),'evidence directory must not already exist');
mkdirSync(evidence,{recursive:true});
const receipt={approved,baseline,reviewed,status:'RED_OR_INCOMPLETE',steps:[]};
const save=()=>writeFileSync(join(evidence,'receipt.json'),JSON.stringify(receipt,null,2)+'\n');
save();
function stage(name,command,args,cwd,timeout=180000){
 const started=Date.now();
 const r=spawnSync(command,args,{cwd,encoding:'utf8',timeout,maxBuffer:32*1024*1024});
 const log=(r.stdout??'')+(r.stderr??'');
 writeFileSync(join(evidence,name+'.log'),log);
 receipt.steps.push({name,command,args,cwd,exit:r.status,signal:r.signal,error:r.error?.message??null,elapsed_ms:Date.now()-started});save();
 if(r.status!==0||r.error) console.error(log);
 requireOk(r.status===0&&!r.error,'failed '+name+'; inspect evidence');
 return log;
}
function sha256(file){return createHash('sha256').update(readFileSync(file)).digest('hex')}
try {
 requireOk(git(['rev-parse','HEAD'],root)===approved,'approved checkout mismatch');
 requireOk(!git(['status','--porcelain','--untracked-files=no'],root),'tracked changes present');
 git(['merge-base','--is-ancestor',reviewed,approved],root);
 const changed=git(['diff','--name-only',baseline,approved],root).split('\n').filter(Boolean);
 requireOk(changed.length>0&&changed.every(f=>f.startsWith(p)||['.github/workflows/fpq-1f-r1-isolated-polar-core-strict.yml','.github/workflows/fpq-1f-r2-isolated-polar-core-strict.yml','.github/workflows/fpq-1f-r3-isolated-polar-core-strict.yml','.github/workflows/fpq-1f-r4-isolated-polar-core-strict.yml','.github/workflows/fpq-1g-r1-rectangular-residual-strict.yml','.github/workflows/fpq-1g-r2-rectangular-residual-strict.yml','.github/workflows/fpq-1h-r1-rectangular-norm-strict.yml','.github/workflows/fpq-1i-r1-polar-threshold-strict.yml','.github/workflows/fpq-1j-r1-positive-factor-strict.yml','.github/workflows/fpq-1j-r2-positive-factor-strict.yml','.github/workflows/fpq-1k-r1-positive-sqrt-strict.yml','.github/workflows/fpq-1k-r2-positive-sqrt-strict.yml','.github/workflows/fpq-1l-r1-polar-existence-strict.yml','.github/workflows/fpq-1m-r1-polar-uniqueness-strict.yml','.github/workflows/fpq-1n-r1-polar-gap-strict.yml','.github/workflows/fpq-1n-r2-polar-gap-strict.yml','.github/workflows/fpq-1o-r1-readout-norm-strict.yml','.github/workflows/fpq-1p-r1-matrix-carrier-strict.yml','.github/workflows/fpq-1q-r1-gamma-coordinates-strict.yml','.github/workflows/fpq-1r-r1-gamma-frame-strict.yml','.github/workflows/fpq-1s-r1-clifford-square-strict.yml','.github/workflows/fpq-1s-r2-clifford-square-strict.yml'].includes(f)),'scope drift outside FPQ');
 for(const [file,pin] of Object.entries(pins)){
   requireOk(git(['hash-object','--no-filters',file],root)===pin,'blob drift: '+file);
   requireOk(git(['rev-parse',approved+':'+file],root)===pin,'commit blob drift: '+file);
 }
 const core=join(root,p,'native-draft/FPQPolarCore.lean'),consumer=join(root,p,'native-draft/FPQPolarConsumer.lean');
 sourceCheck(readFileSync(core,'utf8'),roots.core,imports);
 sourceCheck(readFileSync(consumer,'utf8'),roots.consumer,['FPQPolarCore']);
 const adapter=join(root,p,'native-draft/FPQRectangular.lean'), adapterConsumer=join(root,p,'native-draft/FPQRectangularConsumer.lean');
 sourceCheck(readFileSync(adapter,'utf8'),adapterRoots,['Mathlib.Analysis.InnerProductSpace.Adjoint','Mathlib.Tactic.Abel']);
 sourceCheck(readFileSync(adapterConsumer,'utf8'),adapterConsumerRoots,['FPQRectangular','FPQPolarCore']);
 const normCore=join(root,p,'native-draft/FPQRectangularNorm.lean'), normConsumer=join(root,p,'native-draft/FPQRectangularNormConsumer.lean');
 sourceCheck(readFileSync(normCore,'utf8'),normRoots,['FPQRectangular','FPQPolarCore']);
 sourceCheck(readFileSync(normConsumer,'utf8'),normConsumerRoots,['FPQRectangularNorm','FPQRectangularConsumer']);
 const thresholdCore=join(root,p,'native-draft/FPQPolarThreshold.lean'), thresholdConsumer=join(root,p,'native-draft/FPQPolarThresholdConsumer.lean');
 sourceCheck(readFileSync(thresholdCore,'utf8'),thresholdRoots,['FPQRectangularNorm','FPQRectangularNormConsumer']);
 sourceCheck(readFileSync(thresholdConsumer,'utf8'),thresholdConsumerRoots,['FPQPolarThreshold','FPQPolarConsumer']);
 const positiveCore=join(root,p,'native-draft/FPQPositiveFactor.lean'), positiveConsumer=join(root,p,'native-draft/FPQPositiveFactorConsumer.lean');
 sourceCheck(readFileSync(positiveCore,'utf8'),positiveRoots,['Mathlib.Analysis.InnerProductSpace.Spectrum','FPQPolarThreshold']);
 sourceCheck(readFileSync(positiveConsumer,'utf8'),positiveConsumerRoots,['FPQPositiveFactor','FPQPolarThresholdConsumer']);
 const sqrtCore=join(root,p,'native-draft/FPQPositiveSqrt.lean'), sqrtConsumer=join(root,p,'native-draft/FPQPositiveSqrtConsumer.lean');
 sourceCheck(readFileSync(sqrtCore,'utf8'),sqrtRoots,['Mathlib.Analysis.InnerProductSpace.Positive','FPQPositiveFactor']);
 sourceCheck(readFileSync(sqrtConsumer,'utf8'),sqrtConsumerRoots,['FPQPositiveSqrt','FPQPositiveFactorConsumer']);
 const existenceCore=join(root,p,'native-draft/FPQPolarExistence.lean'), existenceConsumer=join(root,p,'native-draft/FPQPolarExistenceConsumer.lean');
 sourceCheck(readFileSync(existenceCore,'utf8'),existenceRoots,['FPQPositiveSqrtConsumer']);
 sourceCheck(readFileSync(existenceConsumer,'utf8'),existenceConsumerRoots,['FPQPolarExistence','FPQPositiveFactorConsumer']);
 const uniquenessCore=join(root,p,'native-draft/FPQPolarUniqueness.lean'), uniquenessConsumer=join(root,p,'native-draft/FPQPolarUniquenessConsumer.lean');
 sourceCheck(readFileSync(uniquenessCore,'utf8'),uniquenessRoots,['FPQPolarExistence','FPQPolarConsumer']);
 sourceCheck(readFileSync(uniquenessConsumer,'utf8'),uniquenessConsumerRoots,['FPQPolarUniqueness','FPQPolarExistenceConsumer']);
 const gapCore=join(root,p,'native-draft/FPQGap.lean'), gapConsumer=join(root,p,'native-draft/FPQGapConsumer.lean');
 sourceCheck(readFileSync(gapCore,'utf8'),gapRoots,['FPQPolarExistence','Mathlib.Tactic.Abel']);
 sourceCheck(readFileSync(gapConsumer,'utf8'),gapConsumerRoots,['FPQGap','FPQPolarExistenceConsumer']);
 const readoutCore=join(root,p,'native-draft/FPQReadoutNorm.lean'), readoutConsumer=join(root,p,'native-draft/FPQReadoutNormConsumer.lean');
 sourceCheck(readFileSync(readoutCore,'utf8'),readoutRoots,['FPQGap','Mathlib.Analysis.Normed.Operator.Bilinear']);
 sourceCheck(readFileSync(readoutConsumer,'utf8'),readoutConsumerRoots,['FPQReadoutNorm','FPQGapConsumer']);
 const carrierCore=join(root,p,'native-draft/FPQMatrixCarrier.lean'), carrierConsumer=join(root,p,'native-draft/FPQMatrixCarrierConsumer.lean');
 sourceCheck(readFileSync(carrierCore,'utf8'),carrierRoots,['FPQReadoutNorm','Mathlib.Analysis.Normed.Lp.Matrix']);
 sourceCheck(readFileSync(carrierConsumer,'utf8'),carrierConsumerRoots,['FPQMatrixCarrier','FPQReadoutNormConsumer']);
 const gammaCore=join(root,p,'native-draft/FPQGammaCoordinates.lean'), gammaConsumer=join(root,p,'native-draft/FPQGammaCoordinatesConsumer.lean');
 const original=readFileSync(join(root,gammaOriginal),'utf8'), canonicalCore=readFileSync(join(root,bfssCore),'utf8'), extracted=readFileSync(gammaCore,'utf8');
 const start=original.indexOf("/-- Each row's column"),end=original.indexOf("/-- Sparse matrix multiplication");
 const startMark='-- BEGIN EXACT ORIGINAL DATA\n',endMark='-- END EXACT ORIGINAL DATA';
 requireOk(start>=0&&end>start&&extracted.includes(startMark)&&extracted.includes(endMark),'original source boundaries missing');
 requireOk(extracted.split(startMark)[1].split(endMark)[0]===original.slice(start,end),'original table or symmetry certificate changed');
 requireOk(canonicalCore.includes('abbrev SpaceIndex := Fin 9')&&canonicalCore.includes('abbrev SpinIndex := Fin 16')&&canonicalCore.includes('abbrev GammaMatrix := Matrix SpinIndex SpinIndex ℝ'),'original carrier aliases changed');
 requireOk(original.includes('def gamma (a : OAI.BFSSQuantum.SpaceIndex) : OAI.BFSSQuantum.GammaMatrix :=\n  (gammaInt a).map (Int.castRingHom ℝ)')&&extracted.includes('def gammaMatrix (a : Fin 9) : Matrix (Fin 16) (Fin 16) ℝ :=\n  (gammaInt a).map (Int.castRingHom ℝ)'),'original real cast mismatch');
 sourceCheck(extracted,gammaRoots,['FPQMatrixCarrier','Mathlib.Analysis.InnerProductSpace.Orthonormal']);
 sourceCheck(readFileSync(gammaConsumer,'utf8'),gammaConsumerRoots,['FPQGammaCoordinates','FPQMatrixCarrierConsumer']);
 const frameCore=join(root,p,'native-draft/FPQGammaFrame.lean'), frameConsumer=join(root,p,'native-draft/FPQGammaFrameConsumer.lean');
 sourceCheck(readFileSync(frameCore,'utf8'),frameRoots,['FPQGammaCoordinates']);
 sourceCheck(readFileSync(frameConsumer,'utf8'),frameConsumerRoots,['FPQGammaFrame','FPQGammaCoordinatesConsumer']);
 const cliffordCore=join(root,p,'native-draft/FPQCliffordSquare.lean'), cliffordConsumer=join(root,p,'native-draft/FPQCliffordSquareConsumer.lean');
 const cliffordSource=readFileSync(cliffordCore,'utf8');
 const originalData=original.slice(original.indexOf("/-- Each row's column"),original.indexOf("/-- Explicit 16x16 real matrices"));
 const originalProof=original.slice(original.indexOf("/-- Exact real Euclidean Clifford anticommutation"),original.indexOf("/-- A constructed witness")).replaceAll("OAI.BFSSQuantum.SpaceIndex","Fin 9").replaceAll("OAI.BFSSQuantum.GammaMatrix","Matrix (Fin 16) (Fin 16) ℝ");
 requireOk(cliffordSource.split('-- BEGIN EXACT ORIGINAL CLIFFORD DATA\n')[1].split('-- END EXACT ORIGINAL CLIFFORD DATA')[0]===originalData,'Clifford data extraction drift');
 requireOk(cliffordSource.split('-- BEGIN EXPANDED ORIGINAL CLIFFORD PROOF\n')[1].split('-- END EXPANDED ORIGINAL CLIFFORD PROOF')[0]===originalProof,'Clifford proof extraction drift');
 sourceCheck(cliffordSource,cliffordRoots,['FPQGammaFrame']);
 sourceCheck(readFileSync(cliffordConsumer,'utf8'),cliffordConsumerRoots,['FPQCliffordSquare','FPQGammaFrameConsumer']);
 const concreteCore=join(root,p,'native-draft/FPQConcreteGap.lean'), concreteConsumer=join(root,p,'native-draft/FPQConcreteGapConsumer.lean');
 sourceCheck(readFileSync(concreteCore,'utf8'),concreteRoots,['FPQCliffordSquareConsumer','FPQMatrixCarrierConsumer','FPQPolarExistenceConsumer']);
 sourceCheck(readFileSync(concreteConsumer,'utf8'),concreteConsumerRoots,['FPQConcreteGap','FPQGapConsumer']);
 receipt.static={pins,changed,fixtures:selfTest(),cliffordSourceCrosswalk:true,gammaSourceCrosswalk:{exactDataAndSymmetry:true,exactExpandedAliases:true,exactRealCast:true}};save();
 requireOk(readFileSync(join(root,'lean/lean-toolchain'),'utf8').trim()==='leanprover/lean4:v4.34.1','toolchain drift');
 const packages=JSON.parse(readFileSync(join(root,'lean/lake-manifest.json'),'utf8')).packages;
 requireOk(packages.find(x=>x.name==='mathlib')?.rev==='d13f23b723b8a846827a245b89c10fc7d3f11612','Mathlib pin drift');
 const leanDir=realpathSync(argv[5]);
 requireOk(relative(root,leanDir).startsWith('../'),'Mathlib checkout must be outside research checkout');
 const mathlibPin='d13f23b723b8a846827a245b89c10fc7d3f11612';
 requireOk(git(['rev-parse','HEAD'],leanDir)===mathlibPin,'Mathlib checkout revision');
 requireOk(git(['hash-object','--no-filters','lake-manifest.json'],leanDir)==='de612f43de68d2b64dc65f74fc9b37d1f9d20898','Mathlib manifest drift');
 requireOk(git(['hash-object','--no-filters','lean-toolchain'],leanDir)===pins['lean/lean-toolchain'],'Mathlib toolchain drift');
 const mathlibPackages=JSON.parse(readFileSync(join(leanDir,'lake-manifest.json'),'utf8')).packages;
 requireOk(mathlibPackages.length===8&&new Set(mathlibPackages.map(x=>x.name)).size===8,'Mathlib closure size');
 for(const pkg of mathlibPackages){
   const canonical=packages.find(x=>x.name===pkg.name);
   requireOk(canonical?.rev===pkg.rev&&canonical.type===pkg.type,'closure pin differs from canonical: '+pkg.name);
 }
 receipt.mathlib={revision:mathlibPin,manifest:'de612f43de68d2b64dc65f74fc9b37d1f9d20898',closure:mathlibPackages.map(x=>x.name)};save();
 function verifyPackages(){
   requireOk(git(['rev-parse','HEAD'],leanDir)===mathlibPin,'Mathlib HEAD drift');
   requireOk(!git(['status','--porcelain','--untracked-files=no'],leanDir),'tracked Mathlib drift');
   const out={mathlib:mathlibPin};
   for(const pkg of mathlibPackages){
     requireOk(pkg.type==='git'&&/^[0-9a-f]{40}$/.test(pkg.rev),'unrecognized package pin '+pkg.name);
     const name=pkg.name.replace(/^«|»$/g,'');
     const dir=join(leanDir,'.lake/packages',name);
     requireOk(existsSync(dir),'dependency not provisioned: '+name);
     const rev=git(['rev-parse','HEAD'],dir);
     requireOk(rev===pkg.rev,'dependency drift: '+name);
     requireOk(!git(['status','--porcelain','--untracked-files=no'],dir),'tracked dependency drift: '+name);
     out[name]=rev;
   }
   return out;
 }
 // Local provisioning is intentionally separate. No network fetch, lock rewrite, or package update in this runner.
 receipt.dependencies=verifyPackages();save();
 const version=stage('lean-version','lake',['env','lean','--version'],leanDir,60000);
 requireOk(/Lean \(version 4\.34\.1(?:,|\))/.test(version),'Lean version mismatch');
 const e=JSON.parse(stage('rectangular-control','node',[join(root,p,'fpq1e_rectangular_polar_replay.mjs')],root));
 requireOk(e.positive_checks===10&&e.negative_controls===1&&e.exact===true,'rectangular control failure');
 const f=JSON.parse(stage('sylvester-control','node',[join(root,p,'fpq1f_sylvester_pair_replay.mjs')],root));
 requireOk(f.positive_checks===8&&f.negative_controls===2&&f.exact===true,'Sylvester control failure');
 const temp=mkdtempSync(join(tmpdir(),'fpq1t-'));
 for(const src of [core,consumer,adapter,adapterConsumer,normCore,normConsumer,thresholdCore,thresholdConsumer,positiveCore,positiveConsumer,sqrtCore,sqrtConsumer,existenceCore,existenceConsumer,uniquenessCore,uniquenessConsumer,gapCore,gapConsumer,readoutCore,readoutConsumer,carrierCore,carrierConsumer,gammaCore,gammaConsumer,frameCore,frameConsumer,cliffordCore,cliffordConsumer,concreteCore,concreteConsumer])copyFileSync(src,join(temp,src.split('/').pop()));
 const olean=join(temp,'FPQPolarCore.olean');
 const opts=['-R',temp,'-DElab.async=false','-DautoImplicit=false','-DwarningAsError=true'];
 // Lake constructs its own search path; prepend the isolated module directory inside lake env.
 const shell='export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; shift; exec lean "$@"';
 function compile(name,args){return stage(name,'lake',['env','bash','-c',shell,'fpq',temp,...opts,...args],leanDir,180000)}
 const coreLog=compile('native',['-o',olean,join(temp,'FPQPolarCore.lean')]);
 requireOk(existsSync(olean)&&statSync(olean).size>0,'missing native olean');
 const oleanHash=sha256(olean);
 receipt.native=validateReports(coreLog,roots.core);receipt.native_olean_sha256=oleanHash;save();
 const consumerLog=compile('consumer',['-o',join(temp,'FPQPolarConsumer.olean'),join(temp,'FPQPolarConsumer.lean')]);
 requireOk(existsSync(join(temp,'FPQPolarConsumer.olean'))&&statSync(join(temp,'FPQPolarConsumer.olean')).size>0,'missing consumer olean');
 requireOk(sha256(olean)===oleanHash,'consumer changed core artifact');
 receipt.consumer=validateReports(consumerLog,roots.consumer);save();
 const adapterOlean=join(temp,'FPQRectangular.olean');
 const adapterLog=compile('adapter',['-o',adapterOlean,join(temp,'FPQRectangular.lean')]);
 requireOk(existsSync(adapterOlean)&&statSync(adapterOlean).size>0,'missing adapter olean');
 const adapterHash=sha256(adapterOlean);
 receipt.adapter=validateReports(adapterLog,adapterRoots);receipt.adapter_olean_sha256=adapterHash;save();
 const adapterConsumerOlean=join(temp,'FPQRectangularConsumer.olean');
 const adapterConsumerLog=compile('adapter-consumer',['-o',adapterConsumerOlean,join(temp,'FPQRectangularConsumer.lean')]);
 requireOk(existsSync(adapterConsumerOlean)&&statSync(adapterConsumerOlean).size>0,'missing adapter consumer olean');
 requireOk(sha256(adapterOlean)===adapterHash&&sha256(olean)===oleanHash,'donor or adapter artifact changed');
 receipt.adapterConsumer=validateReports(adapterConsumerLog,adapterConsumerRoots);save();
 const normOlean=join(temp,'FPQRectangularNorm.olean'), normConsumerOlean=join(temp,'FPQRectangularNormConsumer.olean');
 const adapterConsumerHash=sha256(adapterConsumerOlean);
 const normLog=compile('norm-core',['-o',normOlean,join(temp,'FPQRectangularNorm.lean')]);
 requireOk(existsSync(normOlean)&&statSync(normOlean).size>0,'missing norm core olean');
 const normHash=sha256(normOlean);
 receipt.normCore=validateReports(normLog,normRoots);receipt.norm_olean_sha256=normHash;save();
 const normConsumerLog=compile('norm-consumer',['-o',normConsumerOlean,join(temp,'FPQRectangularNormConsumer.lean')]);
 requireOk(existsSync(normConsumerOlean)&&statSync(normConsumerOlean).size>0,'missing norm consumer olean');
 requireOk(sha256(normOlean)===normHash&&sha256(adapterOlean)===adapterHash&&sha256(adapterConsumerOlean)===adapterConsumerHash&&sha256(olean)===oleanHash,'donor or norm artifact changed');
 receipt.normConsumer=validateReports(normConsumerLog,normConsumerRoots);save();
 const thresholdOlean=join(temp,'FPQPolarThreshold.olean'), thresholdConsumerOlean=join(temp,'FPQPolarThresholdConsumer.olean');
 const normConsumerHash=sha256(normConsumerOlean);
 const thresholdLog=compile('threshold-core',['-o',thresholdOlean,join(temp,'FPQPolarThreshold.lean')]);
 requireOk(existsSync(thresholdOlean)&&statSync(thresholdOlean).size>0,'missing threshold core olean');
 const thresholdHash=sha256(thresholdOlean);
 receipt.thresholdCore=validateReports(thresholdLog,thresholdRoots);receipt.threshold_olean_sha256=thresholdHash;save();
 const thresholdConsumerLog=compile('threshold-consumer',['-o',thresholdConsumerOlean,join(temp,'FPQPolarThresholdConsumer.lean')]);
 requireOk(existsSync(thresholdConsumerOlean)&&statSync(thresholdConsumerOlean).size>0,'missing threshold consumer olean');
 requireOk(sha256(thresholdOlean)===thresholdHash&&sha256(normConsumerOlean)===normConsumerHash&&sha256(normOlean)===normHash&&sha256(adapterOlean)===adapterHash&&sha256(adapterConsumerOlean)===adapterConsumerHash&&sha256(olean)===oleanHash,'donor or threshold artifact changed');
 receipt.thresholdConsumer=validateReports(thresholdConsumerLog,thresholdConsumerRoots);save();
 const positiveOlean=join(temp,'FPQPositiveFactor.olean'), positiveConsumerOlean=join(temp,'FPQPositiveFactorConsumer.olean');
 const thresholdConsumerHash=sha256(thresholdConsumerOlean);
 const positiveLog=compile('positive-core',['-o',positiveOlean,join(temp,'FPQPositiveFactor.lean')]);
 requireOk(existsSync(positiveOlean)&&statSync(positiveOlean).size>0,'missing positive core olean');
 const positiveHash=sha256(positiveOlean);
 receipt.positiveCore=validateReports(positiveLog,positiveRoots);receipt.positive_olean_sha256=positiveHash;save();
 const positiveConsumerLog=compile('positive-consumer',['-o',positiveConsumerOlean,join(temp,'FPQPositiveFactorConsumer.lean')]);
 requireOk(existsSync(positiveConsumerOlean)&&statSync(positiveConsumerOlean).size>0,'missing positive consumer olean');
 requireOk(sha256(positiveOlean)===positiveHash&&sha256(thresholdConsumerOlean)===thresholdConsumerHash&&sha256(thresholdOlean)===thresholdHash&&sha256(normConsumerOlean)===normConsumerHash&&sha256(normOlean)===normHash&&sha256(adapterOlean)===adapterHash&&sha256(adapterConsumerOlean)===adapterConsumerHash&&sha256(olean)===oleanHash,'donor or positive artifact changed');
 receipt.positiveConsumer=validateReports(positiveConsumerLog,positiveConsumerRoots);save();
 const sqrtOlean=join(temp,'FPQPositiveSqrt.olean'), sqrtConsumerOlean=join(temp,'FPQPositiveSqrtConsumer.olean');
 const positiveConsumerHash=sha256(positiveConsumerOlean);
 const sqrtLog=compile('sqrt-core',['-o',sqrtOlean,join(temp,'FPQPositiveSqrt.lean')]);
 requireOk(existsSync(sqrtOlean)&&statSync(sqrtOlean).size>0,'missing sqrt core olean');
 const sqrtHash=sha256(sqrtOlean);
 receipt.sqrtCore=validateReports(sqrtLog,sqrtRoots);receipt.sqrt_olean_sha256=sqrtHash;save();
 const sqrtConsumerLog=compile('sqrt-consumer',['-o',sqrtConsumerOlean,join(temp,'FPQPositiveSqrtConsumer.lean')]);
 requireOk(existsSync(sqrtConsumerOlean)&&statSync(sqrtConsumerOlean).size>0,'missing sqrt consumer olean');
 requireOk(sha256(sqrtOlean)===sqrtHash&&sha256(positiveConsumerOlean)===positiveConsumerHash&&sha256(positiveOlean)===positiveHash&&sha256(thresholdConsumerOlean)===thresholdConsumerHash&&sha256(thresholdOlean)===thresholdHash&&sha256(normConsumerOlean)===normConsumerHash&&sha256(normOlean)===normHash&&sha256(adapterOlean)===adapterHash&&sha256(adapterConsumerOlean)===adapterConsumerHash&&sha256(olean)===oleanHash,'donor or sqrt artifact changed');
 receipt.sqrtConsumer=validateReports(sqrtConsumerLog,sqrtConsumerRoots);save();
 const existenceOlean=join(temp,'FPQPolarExistence.olean'), existenceConsumerOlean=join(temp,'FPQPolarExistenceConsumer.olean');
 const sqrtConsumerHash=sha256(sqrtConsumerOlean);
 const existenceLog=compile('existence-core',['-o',existenceOlean,join(temp,'FPQPolarExistence.lean')]);
 requireOk(existsSync(existenceOlean)&&statSync(existenceOlean).size>0,'missing existence core olean');
 const existenceHash=sha256(existenceOlean);
 receipt.existenceCore=validateReports(existenceLog,existenceRoots);receipt.existence_olean_sha256=existenceHash;save();
 const existenceConsumerLog=compile('existence-consumer',['-o',existenceConsumerOlean,join(temp,'FPQPolarExistenceConsumer.lean')]);
 requireOk(existsSync(existenceConsumerOlean)&&statSync(existenceConsumerOlean).size>0,'missing existence consumer olean');
 requireOk(sha256(existenceOlean)===existenceHash&&sha256(sqrtConsumerOlean)===sqrtConsumerHash&&sha256(sqrtOlean)===sqrtHash&&sha256(positiveConsumerOlean)===positiveConsumerHash&&sha256(positiveOlean)===positiveHash&&sha256(thresholdConsumerOlean)===thresholdConsumerHash&&sha256(thresholdOlean)===thresholdHash&&sha256(normConsumerOlean)===normConsumerHash&&sha256(normOlean)===normHash&&sha256(adapterOlean)===adapterHash&&sha256(adapterConsumerOlean)===adapterConsumerHash&&sha256(olean)===oleanHash,'donor or existence artifact changed');
 receipt.existenceConsumer=validateReports(existenceConsumerLog,existenceConsumerRoots);save();
 const uniquenessOlean=join(temp,'FPQPolarUniqueness.olean'), uniquenessConsumerOlean=join(temp,'FPQPolarUniquenessConsumer.olean');
 const existenceConsumerHash=sha256(existenceConsumerOlean);
 const uniquenessLog=compile('uniqueness-core',['-o',uniquenessOlean,join(temp,'FPQPolarUniqueness.lean')]);
 requireOk(existsSync(uniquenessOlean)&&statSync(uniquenessOlean).size>0,'missing uniqueness core olean');
 const uniquenessHash=sha256(uniquenessOlean);
 receipt.uniquenessCore=validateReports(uniquenessLog,uniquenessRoots);receipt.uniqueness_olean_sha256=uniquenessHash;save();
 const uniquenessConsumerLog=compile('uniqueness-consumer',['-o',uniquenessConsumerOlean,join(temp,'FPQPolarUniquenessConsumer.lean')]);
 requireOk(existsSync(uniquenessConsumerOlean)&&statSync(uniquenessConsumerOlean).size>0,'missing uniqueness consumer olean');
 requireOk(sha256(uniquenessOlean)===uniquenessHash&&sha256(existenceConsumerOlean)===existenceConsumerHash&&sha256(existenceOlean)===existenceHash&&sha256(sqrtConsumerOlean)===sqrtConsumerHash&&sha256(sqrtOlean)===sqrtHash&&sha256(positiveConsumerOlean)===positiveConsumerHash&&sha256(positiveOlean)===positiveHash&&sha256(thresholdConsumerOlean)===thresholdConsumerHash&&sha256(thresholdOlean)===thresholdHash&&sha256(normConsumerOlean)===normConsumerHash&&sha256(normOlean)===normHash&&sha256(adapterOlean)===adapterHash&&sha256(adapterConsumerOlean)===adapterConsumerHash&&sha256(olean)===oleanHash,'donor or uniqueness artifact changed');
 receipt.uniquenessConsumer=validateReports(uniquenessConsumerLog,uniquenessConsumerRoots);save();
 const gapOlean=join(temp,'FPQGap.olean'), gapConsumerOlean=join(temp,'FPQGapConsumer.olean');
 const uniquenessConsumerHash=sha256(uniquenessConsumerOlean);
 const gapLog=compile('gap-core',['-o',gapOlean,join(temp,'FPQGap.lean')]);
 requireOk(existsSync(gapOlean)&&statSync(gapOlean).size>0,'missing gap core olean');
 const gapHash=sha256(gapOlean);
 receipt.gapCore=validateReports(gapLog,gapRoots);receipt.gap_olean_sha256=gapHash;save();
 const gapConsumerLog=compile('gap-consumer',['-o',gapConsumerOlean,join(temp,'FPQGapConsumer.lean')]);
 requireOk(existsSync(gapConsumerOlean)&&statSync(gapConsumerOlean).size>0,'missing gap consumer olean');
 requireOk(sha256(gapOlean)===gapHash&&sha256(uniquenessConsumerOlean)===uniquenessConsumerHash&&sha256(uniquenessOlean)===uniquenessHash&&sha256(existenceConsumerOlean)===existenceConsumerHash&&sha256(existenceOlean)===existenceHash&&sha256(sqrtConsumerOlean)===sqrtConsumerHash&&sha256(sqrtOlean)===sqrtHash&&sha256(positiveConsumerOlean)===positiveConsumerHash&&sha256(positiveOlean)===positiveHash&&sha256(thresholdConsumerOlean)===thresholdConsumerHash&&sha256(thresholdOlean)===thresholdHash&&sha256(normConsumerOlean)===normConsumerHash&&sha256(normOlean)===normHash&&sha256(adapterOlean)===adapterHash&&sha256(adapterConsumerOlean)===adapterConsumerHash&&sha256(olean)===oleanHash,'donor or gap artifact changed');
 receipt.gapConsumer=validateReports(gapConsumerLog,gapConsumerRoots);save();
 const readoutOlean=join(temp,'FPQReadoutNorm.olean'), readoutConsumerOlean=join(temp,'FPQReadoutNormConsumer.olean');
 const gapConsumerHash=sha256(gapConsumerOlean);
 const readoutLog=compile('readout-core',['-o',readoutOlean,join(temp,'FPQReadoutNorm.lean')]);
 requireOk(existsSync(readoutOlean)&&statSync(readoutOlean).size>0,'missing readout core olean');
 const readoutHash=sha256(readoutOlean);
 receipt.readoutCore=validateReports(readoutLog,readoutRoots);receipt.readout_olean_sha256=readoutHash;save();
 const readoutConsumerLog=compile('readout-consumer',['-o',readoutConsumerOlean,join(temp,'FPQReadoutNormConsumer.lean')]);
 requireOk(existsSync(readoutConsumerOlean)&&statSync(readoutConsumerOlean).size>0,'missing readout consumer olean');
 requireOk(sha256(readoutOlean)===readoutHash&&sha256(gapConsumerOlean)===gapConsumerHash&&sha256(gapOlean)===gapHash&&sha256(uniquenessConsumerOlean)===uniquenessConsumerHash&&sha256(uniquenessOlean)===uniquenessHash&&sha256(existenceConsumerOlean)===existenceConsumerHash&&sha256(existenceOlean)===existenceHash&&sha256(sqrtConsumerOlean)===sqrtConsumerHash&&sha256(sqrtOlean)===sqrtHash&&sha256(positiveConsumerOlean)===positiveConsumerHash&&sha256(positiveOlean)===positiveHash&&sha256(thresholdConsumerOlean)===thresholdConsumerHash&&sha256(thresholdOlean)===thresholdHash&&sha256(normConsumerOlean)===normConsumerHash&&sha256(normOlean)===normHash&&sha256(adapterOlean)===adapterHash&&sha256(adapterConsumerOlean)===adapterConsumerHash&&sha256(olean)===oleanHash,'donor or readout artifact changed');
 receipt.readoutConsumer=validateReports(readoutConsumerLog,readoutConsumerRoots);save();
 const carrierOlean=join(temp,'FPQMatrixCarrier.olean'), carrierConsumerOlean=join(temp,'FPQMatrixCarrierConsumer.olean');
 const readoutConsumerHash=sha256(readoutConsumerOlean);
 const carrierLog=compile('carrier-core',['-o',carrierOlean,join(temp,'FPQMatrixCarrier.lean')]);
 requireOk(existsSync(carrierOlean)&&statSync(carrierOlean).size>0,'missing carrier core olean');
 const carrierHash=sha256(carrierOlean);
 receipt.carrierCore=validateReports(carrierLog,carrierRoots);receipt.carrier_olean_sha256=carrierHash;save();
 const carrierConsumerLog=compile('carrier-consumer',['-o',carrierConsumerOlean,join(temp,'FPQMatrixCarrierConsumer.lean')]);
 requireOk(existsSync(carrierConsumerOlean)&&statSync(carrierConsumerOlean).size>0,'missing carrier consumer olean');
 requireOk(sha256(carrierOlean)===carrierHash&&sha256(readoutConsumerOlean)===readoutConsumerHash&&sha256(readoutOlean)===readoutHash&&sha256(gapConsumerOlean)===gapConsumerHash&&sha256(gapOlean)===gapHash&&sha256(uniquenessConsumerOlean)===uniquenessConsumerHash&&sha256(uniquenessOlean)===uniquenessHash&&sha256(existenceConsumerOlean)===existenceConsumerHash&&sha256(existenceOlean)===existenceHash&&sha256(sqrtConsumerOlean)===sqrtConsumerHash&&sha256(sqrtOlean)===sqrtHash&&sha256(positiveConsumerOlean)===positiveConsumerHash&&sha256(positiveOlean)===positiveHash&&sha256(thresholdConsumerOlean)===thresholdConsumerHash&&sha256(thresholdOlean)===thresholdHash&&sha256(normConsumerOlean)===normConsumerHash&&sha256(normOlean)===normHash&&sha256(adapterOlean)===adapterHash&&sha256(adapterConsumerOlean)===adapterConsumerHash&&sha256(olean)===oleanHash,'donor or carrier artifact changed');
 receipt.carrierConsumer=validateReports(carrierConsumerLog,carrierConsumerRoots);save();
 const gammaOlean=join(temp,'FPQGammaCoordinates.olean'), gammaConsumerOlean=join(temp,'FPQGammaCoordinatesConsumer.olean');
 const carrierConsumerHash=sha256(carrierConsumerOlean);
 const gammaLog=compile('gamma-core',['-o',gammaOlean,join(temp,'FPQGammaCoordinates.lean')]);
 requireOk(existsSync(gammaOlean)&&statSync(gammaOlean).size>0,'missing gamma core olean');
 const gammaHash=sha256(gammaOlean);
 receipt.gammaCore=validateReports(gammaLog,gammaRoots);receipt.gamma_olean_sha256=gammaHash;save();
 const gammaConsumerLog=compile('gamma-consumer',['-o',gammaConsumerOlean,join(temp,'FPQGammaCoordinatesConsumer.lean')]);
 requireOk(existsSync(gammaConsumerOlean)&&statSync(gammaConsumerOlean).size>0,'missing gamma consumer olean');
 requireOk(sha256(gammaOlean)===gammaHash&&sha256(carrierConsumerOlean)===carrierConsumerHash&&sha256(carrierOlean)===carrierHash&&sha256(readoutConsumerOlean)===readoutConsumerHash&&sha256(readoutOlean)===readoutHash&&sha256(gapConsumerOlean)===gapConsumerHash&&sha256(gapOlean)===gapHash&&sha256(uniquenessConsumerOlean)===uniquenessConsumerHash&&sha256(uniquenessOlean)===uniquenessHash&&sha256(existenceConsumerOlean)===existenceConsumerHash&&sha256(existenceOlean)===existenceHash&&sha256(sqrtConsumerOlean)===sqrtConsumerHash&&sha256(sqrtOlean)===sqrtHash&&sha256(positiveConsumerOlean)===positiveConsumerHash&&sha256(positiveOlean)===positiveHash&&sha256(thresholdConsumerOlean)===thresholdConsumerHash&&sha256(thresholdOlean)===thresholdHash&&sha256(normConsumerOlean)===normConsumerHash&&sha256(normOlean)===normHash&&sha256(adapterOlean)===adapterHash&&sha256(adapterConsumerOlean)===adapterConsumerHash&&sha256(olean)===oleanHash,'donor or gamma artifact changed');
 receipt.gammaConsumer=validateReports(gammaConsumerLog,gammaConsumerRoots);save();
 const frameOlean=join(temp,'FPQGammaFrame.olean'), frameConsumerOlean=join(temp,'FPQGammaFrameConsumer.olean');
 const gammaConsumerHash=sha256(gammaConsumerOlean);
 const frameLog=compile('frame-core',['-o',frameOlean,join(temp,'FPQGammaFrame.lean')]);
 requireOk(existsSync(frameOlean)&&statSync(frameOlean).size>0,'missing frame core olean');
 const frameHash=sha256(frameOlean);
 receipt.frameCore=validateReports(frameLog,frameRoots);receipt.frame_olean_sha256=frameHash;save();
 const frameConsumerLog=compile('frame-consumer',['-o',frameConsumerOlean,join(temp,'FPQGammaFrameConsumer.lean')]);
 requireOk(existsSync(frameConsumerOlean)&&statSync(frameConsumerOlean).size>0,'missing frame consumer olean');
 requireOk(sha256(frameOlean)===frameHash&&sha256(gammaConsumerOlean)===gammaConsumerHash&&sha256(gammaOlean)===gammaHash&&sha256(carrierConsumerOlean)===carrierConsumerHash&&sha256(carrierOlean)===carrierHash&&sha256(readoutConsumerOlean)===readoutConsumerHash&&sha256(readoutOlean)===readoutHash&&sha256(gapConsumerOlean)===gapConsumerHash&&sha256(gapOlean)===gapHash&&sha256(uniquenessConsumerOlean)===uniquenessConsumerHash&&sha256(uniquenessOlean)===uniquenessHash&&sha256(existenceConsumerOlean)===existenceConsumerHash&&sha256(existenceOlean)===existenceHash&&sha256(sqrtConsumerOlean)===sqrtConsumerHash&&sha256(sqrtOlean)===sqrtHash&&sha256(positiveConsumerOlean)===positiveConsumerHash&&sha256(positiveOlean)===positiveHash&&sha256(thresholdConsumerOlean)===thresholdConsumerHash&&sha256(thresholdOlean)===thresholdHash&&sha256(normConsumerOlean)===normConsumerHash&&sha256(normOlean)===normHash&&sha256(adapterOlean)===adapterHash&&sha256(adapterConsumerOlean)===adapterConsumerHash&&sha256(olean)===oleanHash,'donor or frame artifact changed');
 receipt.frameConsumer=validateReports(frameConsumerLog,frameConsumerRoots);save();
 const cliffordOlean=join(temp,'FPQCliffordSquare.olean'), cliffordConsumerOlean=join(temp,'FPQCliffordSquareConsumer.olean');
 const frameConsumerHash=sha256(frameConsumerOlean);
 const cliffordLog=compile('clifford-core',['-o',cliffordOlean,join(temp,'FPQCliffordSquare.lean')]);
 requireOk(existsSync(cliffordOlean)&&statSync(cliffordOlean).size>0,'missing clifford core olean');
 const cliffordHash=sha256(cliffordOlean);
 receipt.cliffordCore=validateReports(cliffordLog,cliffordRoots);receipt.clifford_olean_sha256=cliffordHash;save();
 const cliffordConsumerLog=compile('clifford-consumer',['-o',cliffordConsumerOlean,join(temp,'FPQCliffordSquareConsumer.lean')]);
 requireOk(existsSync(cliffordConsumerOlean)&&statSync(cliffordConsumerOlean).size>0,'missing clifford consumer olean');
 requireOk(sha256(cliffordOlean)===cliffordHash&&sha256(frameConsumerOlean)===frameConsumerHash&&sha256(frameOlean)===frameHash&&sha256(gammaConsumerOlean)===gammaConsumerHash&&sha256(gammaOlean)===gammaHash&&sha256(carrierConsumerOlean)===carrierConsumerHash&&sha256(carrierOlean)===carrierHash&&sha256(readoutConsumerOlean)===readoutConsumerHash&&sha256(readoutOlean)===readoutHash&&sha256(gapConsumerOlean)===gapConsumerHash&&sha256(gapOlean)===gapHash&&sha256(uniquenessConsumerOlean)===uniquenessConsumerHash&&sha256(uniquenessOlean)===uniquenessHash&&sha256(existenceConsumerOlean)===existenceConsumerHash&&sha256(existenceOlean)===existenceHash&&sha256(sqrtConsumerOlean)===sqrtConsumerHash&&sha256(sqrtOlean)===sqrtHash&&sha256(positiveConsumerOlean)===positiveConsumerHash&&sha256(positiveOlean)===positiveHash&&sha256(thresholdConsumerOlean)===thresholdConsumerHash&&sha256(thresholdOlean)===thresholdHash&&sha256(normConsumerOlean)===normConsumerHash&&sha256(normOlean)===normHash&&sha256(adapterOlean)===adapterHash&&sha256(adapterConsumerOlean)===adapterConsumerHash&&sha256(olean)===oleanHash,'donor or clifford artifact changed');
 receipt.cliffordConsumer=validateReports(cliffordConsumerLog,cliffordConsumerRoots);save();
 const concreteOlean=join(temp,'FPQConcreteGap.olean'), concreteConsumerOlean=join(temp,'FPQConcreteGapConsumer.olean');
 const cliffordConsumerHash=sha256(cliffordConsumerOlean);
 const concreteLog=compile('concrete-core',['-o',concreteOlean,join(temp,'FPQConcreteGap.lean')]);
 requireOk(existsSync(concreteOlean)&&statSync(concreteOlean).size>0,'missing concrete core olean');
 const concreteHash=sha256(concreteOlean);
 receipt.concreteCore=validateReports(concreteLog,concreteRoots);receipt.concrete_olean_sha256=concreteHash;save();
 const concreteConsumerLog=compile('concrete-consumer',['-o',concreteConsumerOlean,join(temp,'FPQConcreteGapConsumer.lean')]);
 requireOk(existsSync(concreteConsumerOlean)&&statSync(concreteConsumerOlean).size>0,'missing concrete consumer olean');
 requireOk(sha256(concreteOlean)===concreteHash&&sha256(cliffordConsumerOlean)===cliffordConsumerHash&&sha256(cliffordOlean)===cliffordHash&&sha256(frameConsumerOlean)===frameConsumerHash&&sha256(frameOlean)===frameHash&&sha256(gammaConsumerOlean)===gammaConsumerHash&&sha256(gammaOlean)===gammaHash&&sha256(carrierConsumerOlean)===carrierConsumerHash&&sha256(carrierOlean)===carrierHash&&sha256(readoutConsumerOlean)===readoutConsumerHash&&sha256(readoutOlean)===readoutHash&&sha256(gapConsumerOlean)===gapConsumerHash&&sha256(gapOlean)===gapHash&&sha256(uniquenessConsumerOlean)===uniquenessConsumerHash&&sha256(uniquenessOlean)===uniquenessHash&&sha256(existenceConsumerOlean)===existenceConsumerHash&&sha256(existenceOlean)===existenceHash&&sha256(sqrtConsumerOlean)===sqrtConsumerHash&&sha256(sqrtOlean)===sqrtHash&&sha256(positiveConsumerOlean)===positiveConsumerHash&&sha256(positiveOlean)===positiveHash&&sha256(thresholdConsumerOlean)===thresholdConsumerHash&&sha256(thresholdOlean)===thresholdHash&&sha256(normConsumerOlean)===normConsumerHash&&sha256(normOlean)===normHash&&sha256(adapterOlean)===adapterHash&&sha256(adapterConsumerOlean)===adapterConsumerHash&&sha256(olean)===oleanHash,'donor or concrete gap artifact changed');
 receipt.concreteConsumer=validateReports(concreteConsumerLog,concreteConsumerRoots);save();
 verifyPackages();
 requireOk(!git(['status','--porcelain','--untracked-files=no'],root),'tracked checkout changed');
 requireOk(git(['rev-parse','HEAD'],root)===approved,'HEAD changed during replay');
 receipt.status='NATIVE_STRICT_REPLAY_PASS';save();
 console.log('FPQ_1T_R1_NATIVE_SOURCE_INDEPENDENT_STRICT_GREEN');
} catch(e) {
 receipt.error=String(e);save();console.error(receipt.error);process.exitCode=1;
}
