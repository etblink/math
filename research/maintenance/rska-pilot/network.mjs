import { readFileSync, readdirSync } from "node:fs";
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
const here = dirname(fileURLToPath(import.meta.url));
const base = resolve(here, "../../..");
const read = name => JSON.parse(readFileSync(resolve(here, name), "utf8"));
const legacy = read("network-extension.json");
const v6 = read("network-current.json");
const v7 = read("network-v7.json");
const recovery = read("network-recovery-candidate.json");
const [cmd = "report", arg, alt] = process.argv.slice(2);
const drift = [];

function digest(bytes) {
  return createHash("sha1").update("blob " + bytes.length + "\0").update(bytes).digest("hex");
}

// Read the exact Git objects in a single batch per snapshot. A checked-out
// edited file can signal drift, but cannot supply historical proof evidence.
function snapshot(cfg, compareCheckout = true) {
  if (!/^[0-9a-f]{40}$/.test(cfg.baseline)) throw Error("invalid baseline");
  const paths = Object.keys(cfg.pins);
  for (const path of paths) {
    if (path.startsWith("/") || path.split("/").includes("..") || /[\r\n]/.test(path)
        || !/^[0-9a-f]{40}$/.test(cfg.pins[path])) throw Error("invalid pin " + path);
  }
  const input = paths.map(p => cfg.baseline + ":" + p + "\n").join("");
  const batch = execFileSync("git", ["cat-file", "--batch"], {cwd: base, input, maxBuffer: 64 * 1024 * 1024});
  let offset = 0;
  const files = new Map();
  for (const path of paths) {
    const end = batch.indexOf(10, offset);
    const header = batch.toString("utf8", offset, end).match(/^([0-9a-f]{40}) blob (\d+)$/);
    const expected = cfg.pins[path];
    if (!header || header[1] !== expected) throw Error("missing or changed snapshot object " + path);
    offset = end + 1;
    const bytes = batch.subarray(offset, offset + Number(header[2]));
    offset += bytes.length;
    if (batch[offset++] !== 10 || digest(bytes) !== expected) throw Error("snapshot pin drift " + path);
    files.set(path, bytes);
    if (!compareCheckout) continue;
    let actual = null;
    try {
      actual = digest(readFileSync(resolve(base, path)));
    } catch (error) {
      if (error.code !== "ENOENT") throw error;
    }
    if (actual !== expected) {
      drift.push({path, expected, current: actual, mutable: (cfg.mutable_paths || []).includes(path)});
    }
  }
  return files;
}

// Join original filename and body references to provider metadata. The
// immutable census is independent of subsequent edits to the working tree.
function census(query) {
  const supplement = read("../ci-run-index/REFERENCED_RUNS_2026_12_11.json");
  const baseline = supplement.baseline;
  if (!/^[0-9a-f]{40}$/.test(baseline)) throw Error("invalid census baseline");
  const listing = execFileSync("git",
    ["ls-tree", "-rz", baseline, "--", "research", "contributions"],
    {cwd: base, encoding: "utf8", maxBuffer: 8 * 1024 * 1024});
  const pins = {};
  for (const entry of listing.split("\0")) {
    if (!entry) continue;
    const [header, path] = entry.split("\t");
    if ((path.endsWith(".md") && path !== "research/README.md")
        || /^research\/maintenance\/ci-run-index\/runs-0[1-6]\.json$/.test(path)) {
      pins[path] = header.split(" ")[2];
    }
  }
  const providers = new Map(), refs = new Map();
  function provider(id, repo, conclusion, tested_commit) {
    id = String(id);
    if (providers.has(id) || !/^\d+$/.test(id) || !/^[a-f0-9]{40}$/.test(tested_commit)
        || !["math", "Foundational-Convergence-Program"].includes(repo)
        || !["success", "failure", "cancelled", null].includes(conclusion)) {
      throw Error("invalid or duplicate provider record " + id);
    }
    providers.set(id, {repo, conclusion, tested_commit});
  }
  let documents = 0;
  for (const [path, bytes] of snapshot({baseline, pins}, false)) {
    const body = bytes.toString("utf8");
    if (path.endsWith(".json")) {
      for (const r of JSON.parse(body).rows) provider(r.id, "math", r.conclusion, r.head_sha);
      continue;
    }
    documents++;
    const ids = new Set([
      ...Array.from(path.matchAll(/(?<!\d)([34]\d{10})(?!\d)/g), m => m[1]),
      ...Array.from(body.matchAll(/(?:actions\/runs\/|#|\b[Rr]un\s+#?)([34]\d{10})\b/g), m => m[1])
    ]);
    for (const id of ids) {
      if (!refs.has(id)) refs.set(id, []);
      refs.get(id).push(path);
    }
  }
  for (const row of supplement.rows) provider(...row);
  const conclusions = {};
  for (const id of refs.keys()) {
    if (!providers.has(id)) throw Error("no provider metadata for " + id);
    const key = providers.get(id).conclusion ?? "unresolved";
    conclusions[key] = (conclusions[key] ?? 0) + 1;
  }
  if (providers.size !== 2723 || documents !== 2251 || refs.size !== 2091
      || conclusions.success !== 1214 || conclusions.failure !== 858
      || conclusions.cancelled !== 18 || conclusions.unresolved !== 1) {
    throw Error("census drift");
  }
  function detail(id) {
    if (!refs.has(id)) throw Error("no citation in the reviewed corpus for " + id);
    const r = providers.get(id);
    return {id, ...r, url: "https://github.com/etblink/" + r.repo + "/actions/runs/" + id,
      paths: refs.get(id)};
  }
  const summary = {baseline, view: "provider metadata only", documents, runs: refs.size, conclusions};
  if (!query) return summary;
  return {...summary, result: query === "all" ? [...refs.keys()].sort().map(detail) : detail(query)};
}

// Literal discovery across the working tree, including records outside the
// editorial graph. Return the first matching line per file without assigning status.
function evidence(term) {
  if (!term?.trim()) throw Error("supply a literal search term");
  const needle = term.toLowerCase();
  const matches = [];
  function visit(dir) {
    for (const entry of readdirSync(resolve(base, dir), {withFileTypes: true})) {
      const path = dir + "/" + entry.name;
      if (entry.isDirectory()) visit(path);
      if (!entry.isFile() || !entry.name.endsWith(".md")) continue;
      const lines = readFileSync(resolve(base, path), "utf8").split("\n");
      const line = lines.findIndex(s => s.toLowerCase().includes(needle));
      if (line >= 0 || entry.name.toLowerCase().includes(needle)) {
        matches.push({path, line: line >= 0 ? line + 1 : null});
      }
    }
  }
  visit("research");
  visit("contributions");
  return matches.sort((a, b) => a.path.localeCompare(b.path));
}

// Case-insensitive substring search over every declaration whose standard-axiom report was seen in an accepted run's own
// evidence, plus the curated records. `lookup` needs an exact name; this finds a result whose name you do not know.
function find(term, records) {
  if (!term?.trim()) throw Error("supply part of a declaration name or phrase");
  const words = term.toLowerCase().split(/\s+/).filter(Boolean);
  const hit = s => words.every(w => s.includes(w));
  const rows = readFileSync(resolve(here, "../housekeeping-20261223/data/QUALIFIED_DECLARATION_INDEX.tsv"), "utf8")
    .split("\n").filter(l => l && !l.startsWith("#")).slice(1).map(l => l.split("\t"));
  const found = rows.filter(([name]) => hit(name.toLowerCase()));
  return {scope: "Discovery only. first_run is the earliest run whose evidence reports the declaration. record \"cited\" means no acceptance record was matched. Read the receipt.",
    declarations_found: found.length,
    declarations: found.slice(0, 60).map(([declaration, first_run, receipt, record]) => ({declaration, first_run, receipt, record})),
    records: records.filter(r => hit(JSON.stringify(r).toLowerCase())).map(r => ({id: r.id, status: r.status, title: r.title}))};
}

function verifyReceipts(files, layer, runs) {
  for (const r of layer.records) {
    const attempts = r.status === "INTEGRATED_STRICT" ? [r] : [];
    for (const item of [...attempts, ...(r.red_history || [])]) {
      const doc = files.get(item.evidence_record)?.toString("utf8");
      if (!Number.isSafeInteger(item.run_id) || runs.has(item.run_id)
          || !/^[a-f0-9]{40}$/.test(item.tested_commit) || !doc?.includes(String(item.run_id))) {
        throw Error("invalid receipt " + r.id);
      }
      runs.add(item.run_id);
    }
  }
  return runs;
}

// Each layer adds records, relations and alternatives. Only the newest layer supplies the frontier.
function merge(below, layer) {
  for (const path of Object.keys(layer.pins)) {
    if (below.pins[path] && layer.pins[path] !== below.pins[path]) throw Error("conflicting pin " + path);
  }
  return {
    ...layer, pins: {...below.pins, ...layer.pins},
    records: [...below.records, ...layer.records],
    relations: [...below.relations, ...layer.relations],
    alternatives: [...below.alternatives, ...layer.alternatives]
  };
}

function run() {
  if (cmd === "census") return census(arg);
  if (cmd === "evidence") return {view: "working tree, discovery only", result: evidence(arg)};
  const history = snapshot(legacy);
  const added = snapshot(v6);
  const newest = snapshot(v7);
  snapshot(recovery);
  const meta = {baseline: v7.baseline, previous_baseline: v6.baseline, historical_baseline: legacy.baseline,
    view: "pinned snapshots", working_tree_drift: drift};
  if (cmd === "drift") return meta;
  if (drift.some(x => !x.mutable)) throw Error("immutable pin drift, inspect drift and rebind explicitly");
  const data = legacy.inputs.map(p => JSON.parse(history.get(p).toString("utf8")));
  verifyReceipts(newest, v7, verifyReceipts(added, v6, new Set()));
  const combined6 = merge(legacy, v6);
  const combined = merge(combined6, v7);
  const g = network(...data, merge(combined, {...recovery, frontier: v7.frontier}));
  const queries = {
    lookup: () => g.lookup(arg), search: () => g.search(arg), reuse: () => g.reuse(arg),
    find: () => find(arg, [...g.map.values()]),
    route: () => g.route(arg, alt), negative: () => g.negative(arg), show: () => g.show(arg),
    frontier: () => g.frontier(),
    report: () => ({
      ...suite(...data, legacy), schema: "rska-network-pilot-report-v7",
      baseline: v7.baseline, counts: g.stats, frontier: v7.frontier,
      validation_baseline: legacy.baseline,
      limits: [
        "Tests, witness incidence, ablation and negative controls describe the historical validation baseline.",
        "Use check for current associations, route and scope checks. Curated dependencies are editorial.",
        "Use history for the original report and its validation limits."
      ]
    }),
    history: () => suite(...data, legacy)
  };
  if (cmd === "check") {
    const beforeRecovery = network(...data, combined);
    for (const [key, ids] of beforeRecovery.keys) for (const id of ids) if (!g.keys.get(key)?.has(id)) throw Error("recovery lookup regression " + key);
    for (const [id, record] of beforeRecovery.map) {
      if (JSON.stringify(record) !== JSON.stringify(g.map.get(id)) || JSON.stringify(beforeRecovery.closure(id)) !== JSON.stringify(g.closure(id))) throw Error("recovery scope or dependency regression " + id);
    }
    for (const r of recovery.records) for (const alias of r.aliases || []) if (!g.lookup(alias).some(x => x.record.id === r.id)) throw Error("recovery alias missing " + alias);
    const previous = network(...data, legacy);
    const report = suite(...data, legacy);
    const {practical_queries, preserved_v1, preserved_v2, preserved_v3, route_review, ...core} = read("network-results.json");
    if (JSON.stringify(core) !== JSON.stringify(report)) throw Error("historical report drift");
    for (const [key, ids] of previous.keys) {
      for (const id of ids) if (!g.keys.get(key)?.has(id)) throw Error("lost association " + key);
    }
    // V6 invariants are checked on the V6 graph, exactly as before.
    const g6 = network(...data, combined6);
    for (const [key, ids] of g6.keys) {
      for (const id of ids) if (!g.keys.get(key)?.has(id)) throw Error("lost association " + key);
    }
    const route = g6.closure("PE-EXIST", v6.alternatives.find(a => a.id === "fixed52-range-duality-dec11"));
    for (const id of ["PE-G18HBD68E", "PE-FIXED52-AL", "PE-FIXED52-AO", "PE-FIXED52-AR", "KN-WEIGHTED52"]) {
      if (!route.includes(id)) throw Error("missing donor or premise " + id);
    }
    if (route.includes("HOPF-ART-L0B3B") || route.includes("KN-INDEPENDENT-ARITH")
        || g6.frontier().find(x => x.role === "next gate")?.id !== "KN-COLOR-BIND"
        || !g.lookup("canonical_sector_global_criterion").some(x => x.record.id === "PE-FIXED52-AR")
        || !g.negative("PE-FIXED52-AR").red_history.some(x => x.run_id === 48903874362)
        || !g.reuse("HOPF-ART-L0B3B").related.some(x => x.kind === "applicable_to" && x.to === "KN-COLOR-CORES")) {
      throw Error("V6 route, evidence or scope regression");
    }
    // V7: closed obligations carry a closing receipt, and nothing unassessed or analytical is presented as strict.
    const closedBy = id => g.reuse(id).related.filter(x => x.to === id && x.kind === "scope_update").map(x => x.from);
    for (const id of ["KN-COLOR-BIND", "KN-COLOR-FIX", "KN-COLOR-CORES", "KN-COLOR-PROFILE", "KN-PHYSICAL52", "KN-WEIGHTED52", "KN-ENERGY52", "KN-APPLY68E", "O-02"]) {
      if (!closedBy(id).some(x => g.map.get(x).status === "INTEGRATED_STRICT")) throw Error("no closing receipt for " + id);
      if (g.frontier().some(x => x.id === id)) throw Error("closed obligation on the frontier " + id);
    }
    const route7 = g.closure("PE-EXIST", v7.alternatives.find(a => a.id === "fixed52-o5-dec23"));
    for (const id of ["PE-FIXED52-BW", "PE-FIXED52-BB", "PE-FIXED52-AL", "PE-G18HBD68E", "KN-O5-NATIVE"]) {
      if (!route7.includes(id)) throw Error("missing donor or premise " + id);
    }
    const status = id => g.map.get(id).status;
    if (route7.includes("AN-CONFINE-NOV23") || route7.includes("KN-CLAIMA")
        || status("AN-CONFINE-NOV23") !== "ANALYTICAL_DERIVATION" || status("LOC-ESCAPE") !== "LOCAL_LEAN_REPLAY"
        || status("PE-EXIST") !== "OPEN_PROOF_OBLIGATION"
        || !g.negative("PE-FIXED52-BY").red_history.some(x => x.run_id === 51170827078)
        || !find("linear_moment", []).declarations.some(x => x.first_run === "42318037096")) {
      throw Error("V7 route, evidence or scope regression");
    }
    return {...meta, result: "PASS", counts: g.stats, previous_keys: previous.keys.size,
      v6_keys: g6.keys.size, pins: {historical: history.size, v6: added.size, v7: newest.size}, route_records: {v6: route.length, v7: route7.length}};
  }
  if (!Object.hasOwn(queries, cmd)) throw Error("usage: network.mjs [check|drift|report|history|frontier|lookup NAME|find PART|search TERMS|reuse ID|route ID [ALT]|negative ID|show ID|evidence TERM|census [RUN|all]]");
  return {...meta, result: queries[cmd]()};
}
console.log(JSON.stringify(run(), null, 2));
