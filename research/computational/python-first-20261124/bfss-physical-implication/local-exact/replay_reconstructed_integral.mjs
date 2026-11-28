// Execute only from complete, validated occupation-derived reconstruction and its audit inputs.
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {integrateGroupedSections} from './integrate_grouped_sections.mjs';
import {validateReconstruction} from './validate_complete_reconstruction.mjs';
const D=path.dirname(fileURLToPath(import.meta.url));
function blob(b){return createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex')}
function read(rel,expected){const b=fs.readFileSync(path.join(D,rel)),sha=blob(b);if(expected&&sha!==expected)throw Error('blob pin mismatch '+rel);return {sha,data:JSON.parse(b.toString('utf8'))}}
function pin(rel,expected){if(blob(fs.readFileSync(path.join(D,rel)))!==expected)throw Error('engine pin mismatch '+rel)}
pin('integrate_grouped_sections.mjs','f6bacf677efff14ef52e2b24905c4b58a8b07e47');
pin('validate_complete_reconstruction.mjs','3a1b6639a65550019faaa2488a11bfebead8125b');
const {sha:reconstructionBlob,data:x}=read(process.argv[2]||'reconstruction_13fit_2hold.json');
const validation=validateReconstruction(x);
for(let [tag,hash] of Object.entries(x.inputs)){const {data:a}=read('full_audit_'+tag+'.json',hash);if(a.errors.length||a.diag.join('')!==tag)throw Error('invalid audit '+tag);
 for(let [key,h] of Object.entries({static:a.static_sha,aggregate:a.aggregate_sha,...a.diagonal_sha}))read('canonical_'+tag+'_'+key+'.json',h);
}
const {sha:manifestBlob,data:manifest}=read('../LITERAL_FIXED52_TRIAL_001.json','1737fd8df46d561530ccc7b8cd3d7f3bc223148d');
const result=integrateGroupedSections(manifest,x.records);
const output={scope:'Grouped integration from complete validated reconstruction and pinned audit/canonical inputs; not by itself final analytical premise audit.',reconstructionBlob,manifestBlob,validation,result};
console.log(JSON.stringify(output,null,2));
if(Object.values(result.checks).some(v=>Array.isArray(v)?v.some(x=>!x):!v))process.exitCode=1;
