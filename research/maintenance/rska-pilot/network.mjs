import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { execFileSync } from "node:child_process";
import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";
function network(v,s,o,f,c){
 const assert=(ok,msg)=>{if(!ok)throw Error(msg)}, map=new Map(), origin=new Map();
 const add=(r,from)=>{assert(r.id&&!map.has(r.id)&&r.scope&&r.status,"invalid/duplicate record "+r.id);map.set(r.id,r);origin.set(r.id,from)};
 for(const r of v.records)add(r,"atlas-v7");for(const r of s.records)add(r,"physical-supplement");for(const r of o.records)add(r,"rska-overlay");for(const r of f.refinements)add(r,"rska-refinement");for(const r of c.records)add(r,"network-extension");
 const deps=id=>{const r=map.get(id);assert(r,"unknown ID "+id);return r.prerequisites||r.requires||[]};
 for(const [id,r] of map)for(const d of deps(id))assert(map.has(d),"missing prerequisite "+id+" "+d);
 for(const r of f.refinements)assert(map.has(r.parent),"missing refinement parent "+r.id);
 const edges=[...o.relations,...c.relations,...f.refinements.flatMap(r=>[{from:r.id,to:r.parent,kind:"refines",scope:r.scope,evidence:r.evidence},...(r.candidate_support||[]).map(x=>({from:r.id,to:x.target,kind:"applicable_to",scope:x.scope,evidence:r.evidence}))])];
 for(const e of edges)assert(map.has(e.from)&&map.has(e.to)&&e.scope&&e.evidence&&["limits","supports","replacement_for","scope_update","supersedes","applicable_to","refines","donor_for"].includes(e.kind),"invalid relation "+JSON.stringify(e));
 for(const e of c.relations)assert(typeof e.evidence==="string"&&c.pins[e.evidence],"missing relation evidence pin "+e.from+" "+e.to);
 for(const r of c.records){assert(c.pins[r.evidence_record],"missing receipt pin "+r.id);for(const path of r.source_paths||[])assert(c.pins[path],"missing source pin "+r.id);for(const x of r.red_history||[])assert(c.pins[x.evidence_record],"missing RED receipt pin "+r.id)}
 function closure(id,alt=null){const visited=new Set(),active=new Set();function visit(x){assert(map.has(x),"unknown route node "+x);if(visited.has(x))return;assert(!active.has(x),"cycle "+x);active.add(x);for(const d of alt&&x===id?alt.requires:deps(x))visit(d);active.delete(x);visited.add(x)}visit(id);return [...visited].sort()}
 const alternatives=[...o.alternatives,...(c.alternatives||[])];
 const altIds=new Set();for(const a of alternatives){assert(a.id&&!altIds.has(a.id)&&a.status==="PROPOSED_ANALYTICAL_ROUTE"&&a.scope,"invalid or duplicate alternative");altIds.add(a.id)}
 for(const a of c.alternatives||[])assert(Array.isArray(a.evidence)&&a.evidence.length&&a.evidence.every(p=>c.pins[p]),"missing route evidence pin");
 for(const id of map.keys())closure(id);for(const alt of alternatives){assert(map.has(alt.target),"unknown alternative target");closure(alt.target,alt)}
 const frontier=c.frontier||[],seenFrontier=new Set();
 for(const f of frontier){assert(map.has(f.id)&&!seenFrontier.has(f.id)&&["ESTABLISHED","INTEGRATION_REQUIRED","IMPLEMENTATION_BLOCKED","SCIENTIFICALLY_OPEN"].includes(f.classification)&&f.role&&f.note,"invalid frontier item");seenFrontier.add(f.id);if(f.classification==="ESTABLISHED")assert(map.get(f.id).status==="INTEGRATED_STRICT","unqualified established frontier item");if(f.classification==="SCIENTIFICALLY_OPEN")assert(map.get(f.id).status==="OPEN_PROOF_OBLIGATION","invalid open endpoint");}
 const keys=new Map();const index=(k,id)=>{if(k===null||k===undefined||k==="")return;const a=keys.get(String(k))||new Set();a.add(id);keys.set(String(k),a)};
 for(const [k,ids] of Object.entries(v.reverse_declaration_index))for(const id of ids){assert(map.has(id),"legacy key lost");index(k,id)}
 for(const [id,r] of map){index(id,id);index(r.run_id||r.source_run,id);for(const a of r.aliases||[])index(a,id);for(const path of r.source_paths||[])index(path,id);for(const k of r.named_roots||[]){index(k,id);index(k.split(".").at(-1),id)}for(const x of r.red_history||[])index(x.run_id,id)}
 function show(id){assert(map.has(id),"unknown ID "+id);const r=map.get(id);return {origin:origin.get(id),record:r,editorial_prerequisites:deps(id),incoming_relations:edges.filter(e=>e.to===id),outgoing_relations:edges.filter(e=>e.from===id)}}
 const lookup=k=>[...(keys.get(String(k))||[])].sort().map(show);
 const reuse=id=>{show(id);return {donor:show(id),direct_dependents:[...map.keys()].filter(x=>deps(x).includes(id)).sort().map(show),related:edges.filter(e=>e.from===id||e.to===id)}};
 const route=(id,a)=>{let alt=null;if(a){alt=alternatives.find(x=>x.id===a&&x.target===id);assert(alt,"unknown alternative")}return {target:id,alternative:alt,records:closure(id,alt).map(show)}};
 const search=q=>{const terms=q.toLowerCase().trim().split(/\s+/).filter(Boolean);assert(terms.length,"empty query");return [...map.keys()].filter(id=>terms.every(t=>JSON.stringify(map.get(id)).toLowerCase().includes(t))).sort().map(show)};
 const negative=id=>{const r=show(id);return {record:r,red_history:r.record.red_history||[],negative_relations:edges.filter(e=>(e.from===id||e.to===id)&&["limits","replacement_for","supersedes"].includes(e.kind))}};
 assert(Object.entries(v.reverse_declaration_index).every(([k,ids])=>ids.every(id=>keys.get(k).has(id))),"legacy lookup loss");
 return {map,origin,edges,keys,closure,lookup,reuse,route,search,negative,show,frontier:()=>frontier.map(x=>({...x,detail:show(x.id)})),stats:{records:map.size,editorial_edges:[...map.keys()].reduce((n,id)=>n+deps(id).length,0),typed_relations:edges.length,lookup_keys:keys.size,legacy_lookup_keys:Object.keys(v.reverse_declaration_index).length,record_counts:Object.fromEntries([...new Set(origin.values())].map(x=>[x,[...origin.values()].filter(y=>x===y).length]))}};
}
function suite(v,s,o,f,c){
 const g=network(v,s,o,f,c),assert=(ok,m)=>{if(!ok)throw Error(m)},ids=x=>x.map(y=>y.record.id);
 const tests=[
 ["exact Fock derivative declaration",ids(g.lookup("FCP.BFSSP3AuxHardyG18HBD62D2.original_fock_exp_hasDerivAt_zero")).includes("PE-G18HBD62-D2")],
 ["exact spinor scalar commutant",ids(g.lookup("FCP.BFSSP3AuxHardyG18B.complex_star_commutant_scalar")).includes("PE-G18B")],
 ["reverse reuse spinor commutant",ids(g.reuse("PE-G18B").direct_dependents).includes("KN-SCALAR-COMPRESSION")],
 ["moving column prerequisite route",g.closure("KN-MOVING-COLUMN").includes("PE-G18HBD62-D1")],
 ["negative scalar-instance history",g.negative("PE-G18HBD62").red_history.some(r=>r.run_id===47539196224)],
 ["same native source RED vs GREEN",ids(g.lookup("47557166989")).includes("PE-G18HBD62-R5-RED")&&g.map.get("PE-G18HBD62-R5-RED").status==="RED_BLOCKED"&&g.map.get("PE-G18HBD62").status==="INTEGRATED_STRICT"],
 ["QIT cross-track relation non-entailing",g.reuse("SPIN-W0C1").related.some(e=>e.to==="KN-SCALAR-COMPRESSION"&&e.kind==="applicable_to")],
 ["SM/JUNO holdout",g.closure("SM-JUNO").includes("SCC-PRIVATE")],
 ["IBI exact refinement holdout",ids(g.lookup("FCP.BFSSIBIG0CSO3Hom.originalAdjointSO3Hom_surjective")).includes("IBI-SO3-HOM")],
 ["historical alternative retained",g.route("PE-EXIST","compact-reduced52").alternative.status==="PROPOSED_ANALYTICAL_ROUTE"],
 ["W0C1 exact donor recovery",["QIT-W0B2B","QIT-W0C0"].every(id=>g.reuse(id).related.some(e=>e.to==="SPIN-W0C1"&&e.kind==="donor_for"))],
 ["Fock versus spinor commutant",ids(g.search("scalar commutant")).includes("QIT-W0B2B")&&ids(g.search("scalar commutant")).includes("PE-G18B")&&g.map.get("QIT-W0B2B").scope.includes("Not the 16-dimensional spinor commutant")],
 ["IBI to ART exact donor",g.closure("HOPF-ART-L0B2A").includes("IBI-DET")&&g.reuse("IBI-DET").related.some(e=>e.to==="HOPF-ART-L0B2A"&&e.kind==="donor_for")],
 ["Hopf all-time alias and evidence ceiling",ids(g.lookup("HPC-ART v0.3")).includes("HOPF-ART-V03")&&g.map.get("HOPF-ART-V03").status==="ANALYTICAL_DERIVATION"&&g.closure("HOPF-ART-V03").includes("PE-SQUARE")],
 ["Hopf analytical route not physical existence",!g.closure("HOPF-ART-V03").includes("PE-EXIST")&&g.map.get("PE-EXIST").status==="OPEN_PROOF_OBLIGATION"],
 ["source path recovery",ids(g.lookup(g.map.get("QIT-W0B2B").source_paths[0])).includes("QIT-W0B2B")],
 ["core energy exact donor",ids(g.lookup("FCP.BFSSICDC0.paired_core_charge_norm")).includes("PE-ICDC")&&g.reuse("PE-ICDC").related.some(e=>e.to==="KN-CORE-ENERGY"&&e.kind==="donor_for")],
 ["highest weight finite evidence not native",g.map.get("KN-CARTAN-PROJECTOR").status==="SURVIVED_FINITE_TESTS"],
 ["mixed predicate",g.closure("KN-INDIVIDUAL-GRAPH-LIMIT").includes("KN-INDIVIDUAL-CORE-MIXED")&&g.map.get("KN-INDIVIDUAL-CORE-MIXED").scope.includes("A mere Hardy estimate is not enough")],
 ["current two-branch route",["KN-INDIVIDUAL-GRAPH-LIMIT","KN-FIXED52-BOUND","PE-RD1B","PE-G18HBD33"].every(id=>g.route("PE-EXIST","fixed52-range-duality-dec05").alternative.requires.includes(id))],
 ["arithmetic confidence separate",g.map.get("KN-INDEPENDENT-ARITH").status==="OPEN_PROOF_OBLIGATION"&&!g.route("PE-EXIST","fixed52-range-duality-dec05").records.some(x=>x.record.id==="KN-INDEPENDENT-ARITH")],
 ["historical RED retained",g.map.get("PE-G18HBD60").status==="RED_BLOCKED"&&g.map.get("PE-G18HBD42").status==="RED_BLOCKED"],
 ["frontier classification",g.frontier().some(x=>x.id==="KN-MOVING-COLUMN"&&x.role==="next gate")&&g.frontier().some(x=>x.id==="PE-EXIST"&&x.classification==="SCIENTIFICALLY_OPEN")],
 ["exotic conditional vs external premise",ids(g.lookup("exotic Hopf")).includes("HOPF-EXOTIC-01")&&g.map.get("HOPF-EXOTIC-01").status==="ANALYTICAL_CONDITIONAL"&&g.map.get("HOPF-EXOTIC-EXTERNAL").status==="EXTERNAL_BUILD_REPORTED"],
 ["exact symmetry restriction",g.negative("HOPF-EXOTIC-01").negative_relations.some(e=>e.from==="HOPF-EXOTIC-SP2"&&e.kind==="limits")],
 ["octonionic nonsplitting not ART contradiction",g.negative("HOPF-ART-V03").negative_relations.some(e=>e.from==="HOPF-EULER-NOSPLIT"&&e.kind==="limits")&&g.map.get("HOPF-ART-V03").status==="ANALYTICAL_DERIVATION"],
 ["all four cases",["real","complex","quaternionic","octonionic"].every(x=>ids(g.lookup(x+" Hopf fibration")).includes("HOPF-FOUR-CASES"))],
 ["exotic not physical existence dependency",!g.route("PE-EXIST","fixed52-range-duality-dec05").records.some(x=>x.record.id.startsWith("HOPF-EXOTIC")||x.record.id==="HOPF-EULER-NOSPLIT")]
 ];for(const [n,ok] of tests)assert(ok,n);
 const features={qualified:r=>r.status==="INTEGRATED_STRICT",original_fock_carrier:r=>(r.tags||[]).includes("original-fock-carrier"),plane_factor:r=>(r.tags||[]).includes("plane-factor")};
 const pairs=[["PE-G18HBD62-D1","PE-G18HBD62-D2"],["PE-G18HBD62-D2","PE-G18HBD62"],["PE-G18HBD62-R5-RED","PE-G18HBD62"]];
 const incidence=pairs.map(([a,b])=>({a,b,witnesses:Object.keys(features).filter(k=>features[k](g.map.get(a))!==features[k](g.map.get(b)))}));
 assert(incidence.every(p=>p.witnesses.length),"uncovered task pair");
 const ablation=Object.keys(features).map(k=>({removed:k,uncovered:incidence.filter(p=>p.witnesses.every(w=>w===k)).map(p=>[p.a,p.b])}));
 assert(ablation.every(x=>x.uncovered.length),"not deletion minimal");
 const mutations=[["duplicate",x=>x.records[0].id=v.records[0].id],["dangling prerequisite",x=>x.records[0].prerequisites=["MISSING"]],["cycle",x=>x.records[0].prerequisites=["PE-G18HBD62-D2"]],["untyped relation",x=>x.relations[0].kind="proves"],["missing receipt pin",x=>delete x.pins[x.records[0].evidence_record]],["missing relation evidence pin",x=>x.relations[0].evidence="missing"],["dangling cross-track donor",x=>x.relations.at(-1).from="MISSING"],["unqualified frontier promotion",x=>x.frontier.find(f=>f.id==="KN-MOVING-COLUMN").classification="ESTABLISHED"],["route evidence drift",x=>x.alternatives[0].evidence=["missing"]],["cyclic alternative",x=>x.alternatives[0].requires=["PE-EXIST"]]];
 const negative_controls=mutations.map(([name,mut])=>{let x=JSON.parse(JSON.stringify(c));mut(x);try{network(v,s,o,f,x)}catch(e){return {name,rejected:true,reason:e.message}}throw Error("accepted mutation "+name)});
 return {schema:"rska-network-pilot-report-v4",baseline:c.baseline,counts:g.stats,tests:tests.map(([name,pass])=>({name,pass})),witness_incidence:incidence,ablation,negative_controls,limits:["Finite curated separation tasks only; not global semantic injectivity or minimality, no quantum computation.","Inherited and v1/v2/v3 rows read without editing; legacy lookup keys retained; full historical source and artifact custody not re-audited.","Pure engine and checks executed against connector-fetched JSON and recorded blob identities. Native Node checkout wrapper not independently executed. No CI or Lean."]};
}
const here=dirname(fileURLToPath(import.meta.url)),base=resolve(here,"../../..");
const read=p=>JSON.parse(readFileSync(resolve(base,p),"utf8"));
const cfg=read("research/maintenance/rska-pilot/network-extension.json");
const digest=bytes=>createHash("sha1").update("blob "+bytes.length+"\0").update(bytes).digest("hex");
const snapshot=new Map(),drift=[];
if(!/^[0-9a-f]{40}$/.test(cfg.baseline))throw Error("invalid baseline");
for(const [p,pin] of Object.entries(cfg.pins)){
 if(p.startsWith("/")||p.split("/").includes("..")||!(/^[0-9a-f]{40}$/.test(pin)))throw Error("invalid pin "+p);
 const bytes=execFileSync("git",["show",cfg.baseline+":"+p],{cwd:base,maxBuffer:16*1024*1024});
 if(digest(bytes)!==pin)throw Error("snapshot pin drift "+p);
 snapshot.set(p,bytes);
 let current=null;try{current=digest(readFileSync(resolve(base,p)))}catch(e){if(e.code!=="ENOENT")throw e}
 if(current!==pin)drift.push({path:p,expected:pin,current,mutable:(cfg.mutable_paths||[]).includes(p)});
}
const [cmd,arg,alt]=process.argv.slice(2);
const meta={baseline:cfg.baseline,view:"pinned historical snapshot",working_tree_drift:drift};
if(cmd==="drift"){console.log(JSON.stringify(meta,null,2));}
else{
 if(drift.some(x=>!x.mutable))throw Error("current immutable pin drift; inspect drift and rebind explicitly");
 const data=cfg.inputs.map(p=>JSON.parse(snapshot.get(p).toString("utf8"))),g=network(...data,cfg),r=suite(...data,cfg);
 const saved=read("research/maintenance/rska-pilot/network-results.json");
 if(cmd==="check"){const {practical_queries,preserved_v1,preserved_v2,preserved_v3,route_review,...core}=saved;if(JSON.stringify(core)!==JSON.stringify(r))throw Error("core report drift");console.log(JSON.stringify({...meta,result:"PASS: unified snapshot, pinned files, finite witness tests, negative controls"},null,2));}
 else{let result;
 if(cmd==="lookup")result=g.lookup(arg);else if(cmd==="search")result=g.search(arg);else if(cmd==="reuse")result=g.reuse(arg);else if(cmd==="route")result=g.route(arg,alt);else if(cmd==="negative")result=g.negative(arg);else if(cmd==="show")result=g.show(arg);else if(cmd==="frontier")result=g.frontier();else if(!cmd||cmd==="report")result=r;else throw Error("usage: network.mjs [check|drift|report|frontier|lookup TERM|search TERMS|reuse ID|route ID [ALT]|negative ID|show ID]");
 console.log(JSON.stringify({...meta,result},null,2));}
}
