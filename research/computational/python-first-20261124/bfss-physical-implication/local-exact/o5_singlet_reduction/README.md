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
| `adapted_modes.py` | `adapted_modes_result.json` | adapted weight modes (not block-local) |
| `howe_model.py` | (library) | Sym⁴(Λᵏℂ⁶) sector model, adapted su(6) matrices, invariants I_k |
| `native_moments.py` | `native_moments_result.json` | exact native P_k seed norms and 81 quadratic K-moments per sector (193 s) |
| `model_fit_and_gram.py` | `model_fit_and_gram_result.json` | quadratic-moment fit (rank 2 for k = 2, 3, 4; superseded by `bind_seed.py`) |
| `fock_sim.py`, `test_phi.py` | (library, test) | vectorized adapted Fock simulator; Φ′ singlet test |
| `bind_seed.py` | `bind_seed_result.json` | singlet from G₀₃ S = 0; sector norms reproduced |
| `check_moments.py` | `check_moments_result.json` | 567 native moments reproduced |
| `gram_fock.py` | `gram_fock_result.json` | native mass core Gram reproduced at 001, 135, 234 |

`bind_seed.py` writes the adapted singlet to `/tmp/S_adapted.npy`, which `gram_fock.py` reads.

| `exact_uniqueness_certificate.py` | `exact_uniqueness_certificate_result.json`, `exact_uniqueness_control_*.json` | exact F_p seed uniqueness ([memo](../../FIXED52_SEED_EXACT_UNIQUENESS_2026_12_21.md)) |
| `baryon_test.py` | `baryon_test_result.json` | baryon creation map on the model, κ = 24 (env `O5_KS`) |
| `transverse_quartic.py` | (library) | exact normal ordering and classification of Q_bc = Σ_t K_bt K_ct |
| `quartic_model.py` | `quartic_model_result.json` | model Q_bc (baryon maps + u(6) words + constant) validated against Fock |
| `model_mass_gram.py` | `model_mass_gram_result.json` | native mass core Gram computed entirely in the model at 001, 135, 234 ([memo](../../FIXED52_O5_MODEL_MASS_GRAM_2026_12_21.md)) |
| `model_y_pairs.py` | `model_y_pairs_result.json` | O5 y: model Re⟨core, Z core′⟩ assembled into the 256 Lean-row pairs, against native `out_y_*.json` |
| `model_tau_nu.py` | `model_tau_nu_<fx>_result.json` | first-order jets in the model: τ and β at 001 (native direction classes avoid transverse directions), ν at 001, 135, 234 |
| `model_vt.py` | `model_vt_<fx>_result.json` | v and t: CV and B2 as u(6) elements plus constants, at 001 (identically zero), 135, 234 |
| `model_vector_tau_beta.py` | `model_vector_tau_beta_<fx>_result.json`, `..._123_control_drop_triple_result.json` | τ and β at generic fit fixtures: transverse directions through the Spin(6)-vector highest-weight sector (u = (e₃ + i e₄)/√2) |
