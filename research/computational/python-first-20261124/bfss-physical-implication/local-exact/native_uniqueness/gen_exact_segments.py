"""Write the segment modules and gluing module for the exact native certificate check."""
import sys, os
D = sys.argv[1]; n = 79712
# 2026-12-22: segments 0..9 were checked at 500 records (5.6-7.2 GB each); the rest use 250 records so that a
# segment stays near 4 GB and can run beside other work.
segs = [(a, 500) for a in range(0, 5000, 500)] + [(a, min(250, n - a)) for a in range(5000, n, 250)]
for k, (a, c) in enumerate(segs):
    open(os.path.join(D, f'ExactSeg{k}.lean'), 'w').write(f'''import NativeCertData
import NativeTermData

set_option autoImplicit false

namespace FCP.ExactSeg{k}
open FCP.NativeExact FCP.NativeCertData FCP.NativeTermData FCP.NativeCompute

theorem seg : checkRange cert n genRow inZ T r0 {a} {c} = true := by decide +kernel

#print axioms seg

end FCP.ExactSeg{k}
''')
imports = '\n'.join(f'import ExactSeg{k}' for k in range(len(segs)))
cases = '\n'.join(f'  · exact checkRange_spec cert n genRow inZ T r0 {a} {c} FCP.ExactSeg{k}.seg j (by omega) (by omega)'
                  for k, (a, c) in enumerate(segs))
conds = ' ∨ '.join(f'j < {a + c}' for a, c in segs)
open(os.path.join(D, 'ExactLine.lean'), 'w').write(f'''{imports}

/-! GENERATED (not staged, not qualified). Gluing of the {len(segs)} exact certificate segments. -/
set_option autoImplicit false
set_option maxRecDepth 100000

namespace FCP.ExactLine
open FCP.NativeExact FCP.NativeCertData FCP.NativeTermData FCP.NativeCompute

theorem all_checks : ∀ j < n, checkEntry cert n genRow inZ j = true ∧ finalEntry cert n T r0 j = true := by
  intro j hj
  have hn : n = {n} := rfl
  rw [hn] at hj
  rcases (by omega : {conds}) with {' | '.join('h' for _ in segs)}
{cases}

#print axioms all_checks

end FCP.ExactLine
''')
print(len(segs), 'segments')
