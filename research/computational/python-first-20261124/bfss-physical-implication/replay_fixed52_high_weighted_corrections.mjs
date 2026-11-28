// Local reproducibility wrapper for completed high weighted correction pilots. The calculation functions and decoder ran in isolated JS; this wrapper has not separately run.
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {highSectionCV} from './fixed52_high_cv_engine_2026_11_28.mjs';
import {highSectionT} from './fixed52_high_t_engine_2026_11_28.mjs';
import {highSectionBeta} from './fixed52_high_beta_engine_2026_11_28.mjs';
import {highSectionBetaTangent} from './fixed52_high_beta_tangent_engine_2026_11_28.mjs';
import {cyclicCoefficients} from './rank3_cyclic_h3_derivative_coefficients_2026_11_27.mjs';
const D=path.dirname(fileURLToPath(import.meta.url));
function read(rel,sha){const b=fs.readFileSync(path.join(D,rel));if(createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex')!==sha)throw Error('pin mismatch '+rel);return b;}
function decode64(s){const abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",t=new Int16Array(128).fill(-1);for(let i=0;i<64;i++)t[abc.charCodeAt(i)]=i;let a=[],v=0,n=0;for(let c of s){let x=t[c.charCodeAt(0)];if(x===undefined||x<0)continue;v=(v<<6)|x;n+=6;if(n>=8){n-=8;a.push((v>>n)&255)}}return Uint8Array.from(a)}
function inflate(data,size){
 let bit=0,idx=0,out=new Uint8Array(size);
 function read(n){let v=0;for(let i=0;i<n;i++,bit++)v|=((data[bit>>3]>>(bit&7))&1)<<i;return v}
 function tree(lens){let count=Array(16).fill(0),next=Array(16).fill(0),max=0;for(let l of lens)if(l){count[l]++;max=Math.max(max,l)}let code=0;for(let l=1;l<=15;l++){code=(code+count[l-1])<<1;next[l]=code}let map=new Map;for(let i=0;i<lens.length;i++){let l=lens[i];if(l)map.set((1<<l)|next[l]++,i)}return {map,max}}
 function sym(t){let c=1;for(let i=1;i<=t.max;i++){c=c*2+read(1);if(t.map.has(c))return t.map.get(c)}throw Error("bad huffman "+bit)}
 const lb=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258],le=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0],db=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577],de=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
 let final;do{final=read(1);let type=read(2),L,D;if(type===0){bit=(bit+7)&~7;let n=read(16),c=read(16);if((n^c)!==65535)throw Error("bad stored");for(let i=0;i<n;i++)out[idx++]=read(8);continue}if(type===1){L=tree(Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8));D=tree(Array(32).fill(5))}else if(type===2){let nl=read(5)+257,nd=read(5)+1,nc=read(4)+4,ord=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15],cl=Array(19).fill(0);for(let i=0;i<nc;i++)cl[ord[i]]=read(3);let C=tree(cl),ls=[];while(ls.length<nl+nd){let s=sym(C);if(s<16)ls.push(s);else{let count=read(s===16?2:s===17?3:7)+(s===18?11:3),v=s===16?ls.at(-1):0;while(count--)ls.push(v)}}L=tree(ls.slice(0,nl));D=tree(ls.slice(nl))}else throw Error("bad type");for(;;){let s=sym(L);if(s<256){out[idx++]=s;continue}if(s===256)break;let n=lb[s-257]+read(le[s-257]),d=sym(D),dist=db[d]+read(de[d]);if(dist>idx)throw Error("bad distance");while(n--){out[idx]=out[idx-dist];idx++}}}while(!final);if(idx!==size)throw Error("bad size "+idx+" "+size);return out
}
function npz(s){let a=decode64(s),v=new DataView(a.buffer),o={},pos=0,ascii=x=>String.fromCharCode(...x);while(v.getUint32(pos,true)===0x04034b50){let crc=v.getUint32(pos+14,true),cs=v.getUint32(pos+18,true),us=v.getUint32(pos+22,true),nl=v.getUint16(pos+26,true),el=v.getUint16(pos+28,true),name=ascii(a.slice(pos+30,pos+30+nl)),off=pos+30+nl+el;if(cs===4294967295){let e=pos+30+nl;while(e<off){let id=v.getUint16(e,true),n=v.getUint16(e+2,true);if(id===1){us=Number(v.getBigUint64(e+4,true));cs=Number(v.getBigUint64(e+12,true));break}e+=4+n}}let d=inflate(a.subarray(off,off+cs),us),check=0xffffffff;for(let x of d){check^=x;for(let i=0;i<8;i++)check=(check>>>1)^((check&1)?0xedb88320:0)}if(((check^0xffffffff)>>>0)!==crc)throw Error("CRC "+name);let w=new DataView(d.buffer),hl=w.getUint16(8,true),h=ascii(d.slice(10,10+hl)),m=h.match(/'descr':\s*'([^']+)'/),ty=m[1],width=Number(ty.slice(2)),arr=[];for(let i=10+hl;i<d.length;i+=width){let q=width===8?(ty[1]==="u"?w.getBigUint64(i,true):w.getBigInt64(i,true)):width===4?BigInt(ty[1]==="u"?w.getUint32(i,true):w.getInt32(i,true)):width===2?BigInt(w.getInt16(i,true)):BigInt(w.getInt8(i));arr.push(q)}o[name.replace(".npy","")]=arr;pos=off+cs}return o}

const pins={"fixed52_high_cv_engine_2026_11_28.mjs":"3ef9b13302b88652f00139801f004629fdfebf02","fixed52_high_t_engine_2026_11_28.mjs":"6e49ddb8b2528cbb2eaa746041e140e2f859cd8f","fixed52_high_beta_engine_2026_11_28.mjs":"246e0436ce5f77f91e83cf95be530999659df325","fixed52_high_beta_tangent_engine_2026_11_28.mjs":"9377565b8bfd4f1df0ac5835f75feb235aa29da5","replay_fixed52_section_mass.mjs":"febda39f32eca9ea9285ff2dffc2f2f7a527e52e","fixed52_mixed_section_high_rank3_E01_2026_11_28.json":"ee202744af1a0bb4c77c099d3f33dd444e215960","fixed52_mixed_section_high_rank3_E03_2026_11_28.json":"e43eac0b74f9259f6ccc9191ef403cc59f6cc32b"};
for(const [n,h] of Object.entries(pins))read(n,h);
read('rank3_cyclic_h3_derivative_coefficients_2026_11_27.mjs','557528d5f86ed5daf62e09fa9f545570d2b1fd30');
const s=npz(read('../bfss-seed-transport/source_seed_integer.npz','91c57e1f3f1e856a51bbc11dbb5a01ee9099ecc0').toString('base64')),h=npz(read('../bfss-h3-tensor/rank3_vector.npz','54fcedb9dadb9ea5d5c76bb3d10615943c877955').toString('base64'));
if(h.denominator[0]!==55n)throw Error('anchor denominator');
const map=o=>new Map(o.masks.map((m,i)=>[Number(m),[Number(o.real[i]),Number(o.imag[i])]]));
const manifest=JSON.parse(read('LITERAL_FIXED52_TRIAL_001.json','1737fd8df46d561530ccc7b8cd3d7f3bc223148d'));
const [mode='cv',coord='00']=process.argv.slice(2);
if(!['cv','t','beta7','tangent'].includes(mode))throw Error('usage: node replay_fixed52_high_weighted_corrections.mjs cv|t|beta7|tangent 00');
const trial={...manifest,rows:manifest.rows.filter(r=>mode==='beta7'?r.degree===7:[7,8].includes(r.degree))};
const active=[...new Set(trial.rows.map(r=>r.seed==='S'?r.power:(r.seed==='Phi'?9:10)+2*r.power))].sort((a,b)=>a-b);
const J=mode==='tangent'?{}:JSON.parse(read('../bfss-mixed104/jet_polynomials.json','f1a0bbb2ba7b585d706e6c56e11fbfb44e167306'));
let report;
if(mode==='cv')report=highSectionCV(map(s),map(h),[1,2,3],active,active,trial,J);
if(mode==='t'){if(!['00','11','22'].includes(coord))throw Error('diagonal direction');report=highSectionT(map(s),map(h),[1,2,3],active,active,trial,J,Number(coord[0]));}
if(mode==='beta7'){if(coord!=='00')throw Error('only completed degree7 E00 replay');const r=npz(read('../bfss-h3-tensor/rank1_vector.npz','fd48a584ad72683ab1aa4b974a8e3dfcc9fa15c7').toString('base64'));if(r.denominator[0]!==55n)throw Error('rank1 denominator');report=highSectionBeta(map(s),map(h),[1,2,3],Array.from(coord,Number),active,active,map(r),cyclicCoefficients,trial,J);}
if(mode==='tangent'){if(!['01','03'].includes(coord))throw Error('only completed tangent holdouts');let name='fixed52_mixed_section_high_rank3_E'+coord+'_2026_11_28.json',prior=JSON.parse(read(name,pins[name]));report=highSectionBetaTangent(map(s),map(h),[1,2,3],Array.from(coord,Number),active,active,trial,prior.tau);}
console.log(JSON.stringify(report,null,2));if(report.errors.length||report.tauErrors?.length||report.multiplierControl?.match===false||report.signControl===false||report.normalizationControl===false)process.exitCode=1;
