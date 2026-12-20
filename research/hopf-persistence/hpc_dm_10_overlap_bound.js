// HPC-DM-10: exact rational checks; receipt blob 894428bd70d41e695447816ebc91b4cd91ef19d4.
const receipt={
  "totals": {
    "mass": "353361761469770952048034955101861314317019894832640890777443109532699057703298080440320000/62444510348188809411668892530031145348540041",
    "H": "111888798692581447430837482921142946048880751023348079243123030531258191100509218171099545600/472642498825441098436921847559805739143099570329",
    "aux": "29046496703058388802687014931973216494564308185604774048223881148342358847302002661165472153600/13706632465937791854670733579234366435149887539541"
  },
  "q_delta": "43584846184683878237240624233734291917499757627896357241052451195091403005527966647/115578264004552653052651465952118725111931836509197217474191695430184864796596217088",
  "squared_kernel_projection_rational_lower_bound": "2142791987446727109734241562750810207218651548128476490888434479764836925009938083/481576100018969387719381108133828021299715985454988406142465397625770269985817571200"
};
const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
function R(n,d=1n){if(d<0n){n=-n;d=-d;}const g=gcd(n,d);return [n/g,d/g];}
const parse=s=>R(...s.split("/").map(BigInt));
const add=(a,b)=>R(a[0]*b[1]+a[1]*b[0],a[1]*b[1]);
const neg=a=>R(-a[0],a[1]);
const sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>R(a[0]*b[0],a[1]*b[1]);
const div=(a,b)=>R(a[0]*b[1],a[1]*b[0]);
const lt=(a,b)=>a[0]*b[1]<b[0]*a[1];
const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const assert=(b,msg)=>{if(!b)throw Error(msg);};
const M=parse(receipt.totals.mass),H=parse(receipt.totals.H),A=parse(receipt.totals.aux);
const q0=div(A,M), h=div(H,M), q=add(q0,div(h,R(16n)));
assert(eq(q,parse(receipt.q_delta)),"quarter ratio");
const pQuarter=sub(R(1n),mul(R(66n,25n),q));
assert(eq(pQuarter,parse(receipt.squared_kernel_projection_rational_lower_bound)),"quarter floor");
const kUpper=R(13187n,5000n); // 2.6374
const sqrtUpper=div(sub(mul(R(25n),kUpper),R(36n)),R(8n));
assert(lt(R(0n),sqrtUpper)&&lt(R(14n),mul(sqrtUpper,sqrtUpper)),"strict upper Hardy constant");
const p0=sub(R(1n),mul(kUpper,q0));
assert(lt(R(123n,10000n),p0),"limit floor > 0.0123");
assert(lt(p0,R(1n,2n)),"certificate below 1/2");
const eps=R(1n,32n);
const pSmall=sub(R(1n),mul(kUpper,add(q0,mul(mul(eps,eps),h))));
assert(lt(R(12n,1000n),pSmall),"positive regulator 1/32 floor > 0.012");
const n=a=>Number(a[0])/Number(a[1]);
const k=(36+8*Math.sqrt(14))/25;
console.log("Quarter replay ratio and floor: exact match");
console.log("Exact rational Hardy upper bound: 13187/5000");
console.log("Regulator limit rational floor > 123/10000:",n(p0));
console.log("Regulator 1/32 rational floor > 12/1000:",n(pSmall));
console.log("Illustrative actual-k lower bound at regulator limit:",1-k*n(q0));
console.log("Necessary q for >1/2 via this inequality:",0.5/k);
console.log("PASS");
