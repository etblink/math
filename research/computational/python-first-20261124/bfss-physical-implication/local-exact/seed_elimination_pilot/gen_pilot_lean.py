"""Write the Lean data module for a prefix of the exported elimination certificate.
Usage: gen_pilot_lean.py CERT_JSON L OUT_LEAN   (first L facts; rows inlined in their steps)."""
import json, sys, hashlib
cert = json.load(open(sys.argv[1])); L = int(sys.argv[2]); out = sys.argv[3]
steps = cert['steps'][:L]; rows = cert['rows']
def vec(v): return '[' + ', '.join(f'({k}, {a})' for k, a in v) + ']'
lines = ['import SeedElimChecker', '', 'set_option autoImplicit false', 'set_option maxRecDepth 100000',
         '', 'namespace FCP.SeedElimPilot', 'open FCP.SeedElim', '']
CH = 100; names = []
for c0 in range(0, len(steps), CH):
    nm = f'c{c0 // CH}'; names.append(nm); body = []
    for s in steps[c0:c0 + CH]:
        row = rows[s['row']] if s['row'] is not None else []
        body.append(f"  ⟨{s['alpha']}, {vec(row)}, {vec(s['uses'])}, {vec(s['fact'])}⟩")
    lines += [f'def {nm} : List Step := [', ',\n'.join(body), ']', '']
lines += ['def steps : List Step := ' + ' ++ '.join(names), '',
          'theorem pilot_check : checkAux 0 .nil steps = true := by decide +kernel', '',
          '/-- Every certified fact vanishes on every coefficient vector satisfying the inlined rows. -/',
          'theorem pilot_facts (c : ℕ → R) (h : ∀ s ∈ steps, dot c s.row = 0) : ∀ s ∈ steps, dot c s.fact = 0 :=',
          '  check_sound c steps pilot_check h', '',
          '#print axioms pilot_check', '#print axioms pilot_facts', '', 'end FCP.SeedElimPilot', '']
open(out, 'w').write('\n'.join(lines))
st = {'L': len(steps), 'row_facts': sum(1 for s in steps if s['row'] is not None),
      'fact_terms': sum(len(s['fact']) for s in steps), 'use_terms': sum(len(s['uses']) for s in steps),
      'row_terms': sum(len(rows[s['row']]) for s in steps if s['row'] is not None),
      'kill_facts': sum(1 for s in steps if s['row'] is not None and len(s['fact']) == 1),
      'sha256': hashlib.sha256(open(out, 'rb').read()).hexdigest()}
print(json.dumps(st))
