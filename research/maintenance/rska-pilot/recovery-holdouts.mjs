import {execFileSync} from 'node:child_process';
import assert from 'node:assert/strict';
import {fileURLToPath} from 'node:url';
const cli=fileURLToPath(new URL('./network.mjs',import.meta.url));
const query=(cmd,arg)=>JSON.parse(execFileSync(process.execPath,[cli,cmd,arg],{encoding:'utf8',maxBuffer:16*1024*1024})).result;
const cases=[
 ['lookup','ABC-INTAKE-01','INT-ABC-ABSOLUTE-SHTUKA','DEFERRED_RESEARCH_INTENT'],
 ['lookup','RH-CI','INT-ARITHMETIC-QUANTITATIVE-CLOSURE','DEFERRED_RESEARCH_INTENT'],
 ['lookup','FND-09','INT-CUBIC-VOLUME-STATE-GENERATOR','DEFERRED_RESEARCH_INTENT'],
 ['lookup','VID-M09','AN-THRESHOLD-NOKERNEL','ANALYTICAL_DERIVATION'],
 ['lookup','CF-023','AN-GRAM-ORIENTATION-BOUNDARY','ANALYTICAL_DERIVATION'],
 ['search','dynamic witness','AN-DYNAMIC-WITNESS','ANALYTICAL_DERIVATION'],
 ['search','real tomography','AN-REAL-LOCAL-TOMOGRAPHY-BOUNDARY','ANALYTICAL_DERIVATION'],
 ['search','conservation persistence','AN-CONSERVATION-PERSISTENCE-BOUNDARY','ANALYTICAL_DERIVATION'],
 ['search','emergent geometry','INT-EMERGENT-METRIC-TRANSFER','DEFERRED_RESEARCH_INTENT'],
 ['search','Fock implementer','AN-STAR-VECTOR-ACTION-BOUNDARY','ANALYTICAL_DERIVATION']
];
for(const [cmd,term,id,status] of cases){
 const hits=query(cmd,term);
 assert(hits.some(x=>x.record.id===id&&x.record.status===status),JSON.stringify({cmd,term,id,status}));
 console.log('PASS',cmd,term,id,status);
}
const joint=query('lookup','FND-04').map(x=>x.record.id);
assert(joint.includes('AN-COMPOSITION-WITNESS-BOUNDARY')&&joint.includes('AN-REAL-LOCAL-TOMOGRAPHY-BOUNDARY'));
const rel=query('reuse','AN-REAL-LOCAL-TOMOGRAPHY-BOUNDARY').related;
assert(rel.some(e=>e.to==='AN-COMPOSITION-WITNESS-BOUNDARY'&&e.kind==='applicable_to'));
console.log('PASS shared alias retains distinct related scopes');
