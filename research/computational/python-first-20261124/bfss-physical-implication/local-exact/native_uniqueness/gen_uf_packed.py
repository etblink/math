"""Write the native union-find certificate as one compact hex literal per step, decoded in the kernel (decStep).
The first version (one literal per 200-step chunk, decSteps) exceeded 4 GiB within 32 s: see the receipt.
Usage: gen_uf_packed.py CERT_JSON OUT_LEAN [STEPS_PER_DEF] [STEPS_PER_LITERAL]
History: 200 steps per literal exceeded 4 GiB in the kernel (32 s); 1 step per literal exceeded 4 GiB in the
front end (data alone, 74 s). Default: 16 steps per literal, 3,200 steps per definition."""
import json, sys, hashlib
cert = json.load(open(sys.argv[1])); out = sys.argv[2]; CH = int(sys.argv[3]) if len(sys.argv) > 3 else 3200
GR = int(sys.argv[4]) if len(sys.argv) > 4 else 16   # steps per literal (balances front-end literal count against kernel intermediate size)
rows, steps, n, r0 = cert['rows'], cert['steps'], cert['n'], cert['root']
def enc(k):
    inv, flip = steps[k]; row = rows[k]; assert len(row) < 16 and inv >= 1
    v = flip | (inv << 1) | (len(row) << 32); off = 36
    for j, a in row:
        assert j < 2 ** 17 and a < 2 ** 31; v |= (j | (a << 17)) << off; off += 48
    return v, off
L = ['import NativeUFChecker', '', 'set_option autoImplicit false', '', 'namespace FCP.SeedUFNative', 'open FCP.SeedUF', '']
names = []
for c0 in range(0, len(steps), CH):
    lits = []
    for g0 in range(c0, min(c0 + CH, len(steps)), GR):
        x = 0; off = 0
        for k in range(g0, min(g0 + GR, c0 + CH, len(steps))):
            v, w = enc(k); x |= v << off; off += w
        lits.append(f'0x{x:x}')
    nm = f'k{c0 // CH}'; names.append(nm)
    L += [f'def {nm} : List ℕ := [' + ', '.join(lits) + ']', '']
L += [f'def steps : List Step := (' + ' ++ '.join(names) + f').flatMap (decSteps {GR + 1})', '',
      f'theorem native_check : check steps {n} {r0} = true := by decide +kernel', '',
      f'/-- Every `ZMod P` solution of the certificate rows lies on the line through unknown {r0}. -/',
      f'theorem native_line (c : ℕ → R) (h : ∀ st ∈ steps, dotN c st.row = 0) :',
      f'    ∃ s : BT, ∀ j < {n}, c j = 0 ∨ c j = ((find 40 s j).2.1 : R) * c {r0} :=',
      f'  check_sound c steps {n} {r0} native_check h', '', '#print axioms native_check', '#print axioms native_line', '',
      'end FCP.SeedUFNative', '']
open(out, 'w').write('\n'.join(L))
print(json.dumps({'steps': len(steps), 'chunks': len(names), 'bytes': sum(len(l) + 1 for l in L), 'sha256': hashlib.sha256(open(out, 'rb').read()).hexdigest()}))
