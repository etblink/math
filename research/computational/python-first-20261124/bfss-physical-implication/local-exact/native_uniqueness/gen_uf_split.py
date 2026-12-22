"""Split the native union-find certificate into K data modules plus one check module (bounded elaboration memory).
Usage: gen_uf_split.py CERT_JSON OUT_DIR K"""
import json, sys, hashlib, os
cert = json.load(open(sys.argv[1])); out = sys.argv[2]; K = int(sys.argv[3])
rows, steps, n, r0 = cert['rows'], cert['steps'], cert['n'], cert['root']
def vec(v): return '[' + ', '.join(f'({k}, {a})' for k, a in v) + ']'
per = -(-len(steps) // K); shas = {}; CH = 200
for p in range(K):
    lo, hi = p * per, min((p + 1) * per, len(steps))
    L = ['import NativeUFChecker', '', 'set_option autoImplicit false', '', f'namespace FCP.SeedUFNative.D{p}', 'open FCP.SeedUF', '']
    names = []
    for c0 in range(lo, hi, CH):
        nm = f'c{(c0 - lo) // CH}'; names.append(nm)
        body = [f"  ⟨{vec(rows[k])}, {steps[k][0]}, {'true' if steps[k][1] else 'false'}⟩" for k in range(c0, min(c0 + CH, hi))]
        L += [f'def {nm} : List Step := [', ',\n'.join(body), ']', '']
    L += ['def part : List Step := ' + ' ++ '.join(names), '', f'end FCP.SeedUFNative.D{p}', '']
    fn = os.path.join(out, f'SeedUFData{p}.lean'); open(fn, 'w').write('\n'.join(L))
    shas[f'SeedUFData{p}'] = hashlib.sha256(open(fn, 'rb').read()).hexdigest()
L = [f'import SeedUFData{p}' for p in range(K)] + ['', 'set_option autoImplicit false', '', 'namespace FCP.SeedUFNative', 'open FCP.SeedUF', '',
     'def steps : List Step := ' + ' ++ '.join(f'FCP.SeedUFNative.D{p}.part' for p in range(K)), '',
     f'theorem native_check : check steps {n} {r0} = true := by decide +kernel', '',
     f'/-- Every `ZMod P` solution of the certificate rows lies on the line through unknown {r0}. -/',
     f'theorem native_line (c : ℕ → R) (h : ∀ st ∈ steps, dotN c st.row = 0) :',
     f'    ∃ s : BT, ∀ j < {n}, c j = 0 ∨ c j = ((find 40 s j).2.1 : R) * c {r0} :=',
     f'  check_sound c steps {n} {r0} native_check h', '', '#print axioms native_check', '#print axioms native_line', '',
     'end FCP.SeedUFNative', '']
fn = os.path.join(out, 'SeedUFNative.lean'); open(fn, 'w').write('\n'.join(L)); shas['SeedUFNative'] = hashlib.sha256(open(fn, 'rb').read()).hexdigest()
json.dump({'K': K, 'steps': len(steps), 'per_module': per, 'sha256': shas}, open(os.path.join(out, 'split_manifest.json'), 'w'), indent=1)
print(json.dumps(shas))
