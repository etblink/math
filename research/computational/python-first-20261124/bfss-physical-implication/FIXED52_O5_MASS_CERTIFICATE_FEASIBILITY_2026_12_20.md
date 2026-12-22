# O5 feasibility study, representative family: mass (2026-12-20)

**Owner request (2026-12-20, 16:06).** Determine whether three ingredients can replace direct expansion on the full fermionic carrier:
- native polynomial support;
- covariance;
- kernel-checked finite evaluation certificates.

Reuse the December 18 [global polynomial uniqueness argument](FIXED52_GLOBAL_POLYNOMIAL_UNIQUENESS_AND_SOURCE_BOUNDARY_2026_12_18.md), the source inventory, and the full-rank certificates. Start with one family.

**Evidence labels.** A = analytical, C = computation (Python or a non-certifying Lean benchmark), Q/L = none here. This study qualifies nothing and changes no O5 status.

## 1. Mass reduces exactly to a 12×12 core Gram (A)

`MassBridge.rowPair` expands to

> rowPair(l,r)(x) = Σ_{ρ∈l} Σ_{ρ'∈r} c_ρ c_ρ' s^{a+a'} u^{b+b'} · Re⟨core_{f,p}(x), core_{f',p'}(x)⟩.

Every frozen row has `detP = 0` (asserted in `o5_mass_native_check.py`). The 52 rows use 12 cores: S1–S6, Phi2/4/5 and H3 2/4/5. All 256 mass identities `hmass` are therefore rational-linear consequences of the 78 symmetric functions

> G_ij(x) = Re⟨core_i(x), core_j(x)⟩,

and checking that consequence is cheap rational arithmetic. **Mass is the right representative:** its contraction involves no operator between the cores, and the other six families reuse the same cores.

## 2. Covariance and polynomial support: cheap and generic (A, with qualified reuse)

These are the ingredients for the statement "the native G_ij lies in the uniqueness class":

| Step | Status / donor |
|---|---|
| Color covariance: `U_g core(X) = core(g·X)` for every `g : GaugeGroup 2` | **Q** (BK): `originalSeedCore_actualGauge_forward` |
| Spatial covariance on star planes (i,8) | **Q** (AL plus audit): `original_fixed52_all_families_plane_of_seed_fixed`, `original_fixed52_core_rotation_covariant` |
| Unitarity, so G_ij is invariant | generic, a few lines |
| Polynomial support: on the diagonal slice, core is Σ_α x^α w_α with deg ≤ grading | generic induction over `familyOperator` and K-linearity, stated for an arbitrary inner-product space, so the carrier is never unfolded (BV/BW negative knowledge) |
| Orbit reduction: every 3×9 X lies in the orbit of a diagonal | **missing, one-time cost.** Needs three pieces: SVD in Lean, SU(2)→SO(3) Givens surjectivity via `actualColor`, and generation of SO(9) from star planes by quarter-turn conjugation. Estimate 1–2k lines, reused by all seven families. |
| Diagonal restriction is a polynomial p(s,u,v) of weighted degree n | evenness and symmetry from signed permutations (finite), plus Mathlib `MvPolynomial.esymmAlgEquiv` (fundamental theorem); tensor families additionally need the Σ p_j G^j form |
| Uniqueness from 13 values | Dec 18 full-rank designs (19 keys, mod-prime minors). In Lean, use an explicit rational left inverse for each design (≤ 12×12 scalar, ≤ 30 tensor), checked with `decide +kernel` on rationals. Cheap. |

**Conclusion of §2.** Covariance plus polynomial support turns the universal identity into **13 fixture evaluations per family** (fit set 123, 001, 012, 011, 111, 013, 112, 023, 113, 122, 134, 125, 114). The Lean cost is moderate and generic. The obligation does not disappear; it moves entirely to those evaluations.

## 3. The fixture evaluations are the bottleneck (C, measured)

The seed `originalFixed52Seed` is a frozen numeric table (19,136 integer records, `BFSSFixed52PackedSeedAudit`). No symbolic construction is available. Cores at a fixture are words in K applied to that table, and each K is 16 two-Majorana toggles.

**Supports (native mass check).**
- At (0,0,1): up to 32,080 entries, 179 s in Python.
- At (1,3,5) and (2,3,4): up to 338,822 entries, about 1,060 s each.
- 8 of the 13 fit fixtures have three nonzero coordinates, which is needed for v ≠ 0 in the s,u,v basis. These are of the expensive kind.

**Kernel benchmark** (`local-exact/o5_feasibility/`, Lean 4.34.1, core only, `decide +kernel`, results in `kernel_benchmark_results_2026_12_20.json`):
- **Encoding.** List literals are unusable: elaborating a 1,000-entry literal took 147 s. Data must be packed as one hex `Nat` (GMP-accelerated `>>>`, `&&&`, `^^^`).
- **Packed toggle.** About 3.4 ms of kernel time and about 0.5 MB of kernel memory per entry. Toggle plus merge sort: about 6 ms per entry. 1,000 entries exceeded a 900 MB watchdog.
- **Extrapolation.** One generic fixture of the mass family needs about 10^9 entry-operations: 12 cores, about 20 K-applications, 32 toggles, about 3×10^5 support. At the measured rate that is about 3×10^6 s (around 5 weeks) of kernel time per fixture. Memory forces chunking into more than 10^5 theorems, and 13 fixtures are needed per family. Even a 100× faster encoding leaves about 8 hours per fixture, or days per family.

  For comparison, the qualified BA exchange certificate used 514 modules for only 19,136 one-pass record checks.

**Verdict.** On the full carrier, kernel-checked finite evaluation **cannot** replace direct expansion: it *is* direct expansion, and kernel arithmetic is about 3,000× slower than Python. This is negative knowledge to preserve. Native qualification of O5 along this route is infeasible at any realistic CI budget.

## 4. A structural lead (C, float estimate only)

Starting from the seed, the cyclic span of Z(1,2,3) = Σ_a d_a K_aa was estimated in floating point (`krylov.py`): **dimension 24**, spread over 676,732 Fock masks. **Correction (2026-12-21):** this estimate is wrong (floating-point power basis). The spectral computation gives dimension 151 at (1,2,3) ([pilot memo](FIXED52_O5_ALGEBRAIC_EXPECTATION_PILOT_2026_12_21.md) §3). The relevant subspace is therefore tiny, but it is dense in the Fock basis.

A native route would need a *symbolic* certificate that the seed lies in a small K-invariant subspace with known matrix elements. Examples are a symmetry characterization of the seed from its qualified gauge and plane invariances together with representation theory, or commuting K_aa with a 24-point joint spectrum. Any certificate that enumerates Fock entries is again ≥ support × operations.

**Analytic hypothesis (A, unverified) explaining the small span.** At diagonal fixtures only γ_0, γ_1 and γ_2 occur. As 48×48 antisymmetric matrices, K_{a,i} = E_a ⊗ γ_i (color so(3) generator ⊗ spin matrix). The real Clifford algebra Cl_{3,0} ≅ M_2(ℂ) acts on ℝ^16 ≅ ℂ^2 ⊗ ℂ^4. The 4-dimensional multiplicity space carries the commutant, which contains the Spin(6) ≅ SU(4) inside Spin(9) that fixes the first three spatial axes.

The seed is Spin(9)- and gauge-invariant (qualified invariances), so it lies in the Spin(6)-singlet sector. A Howe-type duality would make that sector a small module for the algebra generated by the K_{a,i}, i < 3, and the residual Spin(3) × SU(2) invariance might fix the seed up to a few parameters.

If true, the Grams become symbolic computations in a small module. The only seed-dependent inputs would then be a few overlaps, each a single pass over the 19,136 records, which is BA-scale and already proven feasible. The next cheap test, run when no Lean is running, is the dimension of the Spin(6)-singlet ∩ gauge-singlet sector and whether the seed spans its residual-invariant part.

The nine-operator invariant span under all K_{a,i}, a, i < 3, was not determined: the run reached dim ≥ 10 at support 272,000 and was stopped (see §6). Neither commutation of the K_aa nor the size of that span has been checked.

## 5. Options (decision for the owner)

1. **Keep O5 as explicit hypotheses (H).** BW then qualifies conditional existence under exactly these seven identities. This is the current milestone.
2. **Discharge O5-mass at level A+C, without native qualification.** Combine three things: the Dec 18 uniqueness argument (A), covariance from the qualified donors (A), and exact native Python evaluation of all 256 mass pairs at the 12 remaining fit fixtures (001 is done; 135 and 234 are not fit points).
   - **Cost:** about 3 h of exact computation (8 generic fixtures at about 18 min each, 4 two-coordinate fixtures cheaper), run sequentially with no Lean running.
   - **What it gives:** a complete computer-assisted proof of the mass identity. This would discharge an identified obligation; it is not confidence accumulation. The same template then applies to y, τ, ν, β, v and t, whose evaluators already exist (o5_*_native_check.py), at roughly 1–3 h each.
3. **Research a symbolic reduction (§4).** This is the only lead found toward native Q for O5. The first analytic step is cheap and Lean-free: determine the algebra generated by K_aa (i < 3) and whether the seed's qualified symmetries fix its component in the 24-dimensional span.

**Recommendation.** Do (1) now through BW. Then do (2) for mass as the first obligation discharge, and (3)'s first analytic step in parallel on paper. No native O5 qualification effort along the enumeration route.

## 6. Process incident (negative knowledge)

During this session, the float Krylov run for all nine K operators ran concurrently with the local BW build and pushed the session over its memory limit. The kernel OOM-killed `leanchecker` on `BFSSFixed52RequestValues08`. The build was resumed from that module, and its compile peaks at about 12.2 GB locally.

The rule stands: **no Python or second Lean process while a native Lean build runs**, including "small" exploratory scripts.
