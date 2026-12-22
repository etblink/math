"""Write the Lean data module for the native union-find certificate.
Usage: gen_uf_lean.py CERT_JSON OUT_LEAN [PREFIX]
Without PREFIX: full certificate, theorem `native_check : check steps n root = true` and its soundness corollary.
With PREFIX k: first k steps only, theorem `(run .nil steps).isSome = true` (calibration; no final claim)."""
import json, sys, hashlib
cert = json.load(open(sys.argv[1])); out = sys.argv[2]; pre = int(sys.argv[3]) if len(sys.argv) > 3 else None
rows, steps = cert['rows'], cert['steps']
if pre: rows, steps = rows[:pre], steps[:pre]
def vec(v): return '[' + ', '.join(f'({k}, {a})' for k, a in v) + ']'
L = ['import NativeUFChecker', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000', '',
     'namespace FCP.SeedUFNative', 'open FCP.SeedUF', '']
CH = 200; names = []
for c0 in range(0, len(steps), CH):
    nm = f'c{c0 // CH}'; names.append(nm)
    body = [f"  ⟨{vec(rows[k])}, {steps[k][0]}, {'true' if steps[k][1] else 'false'}⟩" for k in range(c0, min(c0 + CH, len(steps)))]
    L += [f'def {nm} : List Step := [', ',\n'.join(body), ']', '']
L += ['def steps : List Step := ' + ' ++ '.join(names), '']
if pre:
    L += ['theorem native_prefix_runs : (run .nil steps).isSome = true := by decide +kernel', '', '#print axioms native_prefix_runs']
else:
    n, r0 = cert['n'], cert['root']
    L += [f'theorem native_check : check steps {n} {r0} = true := by decide +kernel', '',
          '/-- Every `ZMod P` solution of the certificate rows lies on the line through unknown ' + str(r0) + '. -/',
          f'theorem native_line (c : ℕ → R) (h : ∀ st ∈ steps, dotN c st.row = 0) :',
          f'    ∃ s : BT, ∀ j < {n}, c j = 0 ∨ c j = ((find 40 s j).2.1 : R) * c {r0} :=',
          f'  check_sound c steps {n} {r0} native_check h', '',
          '#print axioms native_check', '#print axioms native_line']
L += ['', 'end FCP.SeedUFNative', '']
open(out, 'w').write('\n'.join(L))
print(json.dumps({'steps': len(steps), 'row_terms': sum(len(r) for r in rows), 'bytes': sum(len(x) + 1 for x in L),
                  'sha256': hashlib.sha256(open(out, 'rb').read()).hexdigest()}))
