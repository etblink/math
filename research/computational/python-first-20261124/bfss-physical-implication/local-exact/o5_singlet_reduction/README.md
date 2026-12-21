# O5 singlet reduction scripts (2026-12-20)

Exact, Lean-free computations for [the analysis memo](../../FIXED52_O5_SINGLET_REDUCTION_ANALYSIS_2026_12_20.md). Evidence level C. They import `../o5_mass_native_check/ops.py` (native θ and γ convention). The seed archive path is an argument; it is the November 28 archive `replay/source_seed_integer.npz`, blob-pinned in `ops.load_seed`.

| Script | Result file | Content |
|---|---|---|
| `lie_algebras.py` | `lie_algebras_result.json` | dims 8 (su(3)) and 35 (su(6)⊗1₄), commutants, J |
| `singlet_counts.py` | `singlet_counts_result.json` | Spin(9)×SO(3) singlets = 1; Spin(6) 7,898; +color 142; +Spin(3) 16; K₄ count 2,066 |
| `graded_counts.py` | `graded_counts_result.json` | the counts above per adapted fermion number n = 4k |
| `seed_invariance.py` | `seed_invariance_result.json` | seed annihilated by 36 so(9) and 3 color generators |
| `seed_sectors.py`, `sector_weights.py` | `seed_sectors_raw.json`, `seed_sectors_result.json` | exact sector norms of the seed |
| `binding_facts.py` | `binding_facts_result.json` | vector-sector dims, native/adapted pairing cycles, vacuum coefficient |

Run sequentially, never alongside native Lean. Usage: `python3 -I SCRIPT ../o5_mass_native_check [seed.npz]`.
