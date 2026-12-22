# Can O5 Grams follow from operator algebra, seed invariance and a few expectation values? Mass pilot (2026-12-21)

The owner's question (2026-12-21 15:50): can the required Gram entries be determined exactly from the operator algebra, seed invariances, normalization and a small collection of expectation values, without constructing intermediate fermionic states?

Evidence labels used here:
- **L**: B1, local strict Lean replay.
- **C (exact)**: the invariant-class fit.
- **C (float, exploratory)**: Lie closure and spectral measure.
- **A**: cost comparisons and verdict.

No qualification change.

## 0. B1 is done (local strict replay)

`local-exact/BFSSFixed52AdaptedModeBinding.lean`, with [receipt](local-exact/BFSSFixed52AdaptedModeBinding.receipt.json):
- blob `1b543f46`, `lean_exit=0`, `leanchecker_exit=0`, 633 s;
- axioms `propext`, `Classical.choice`, `Quot.sound` only; no `native_decide`.

**What it proves, for every `AlgebraData 2`.** `trialK_mode_comm`: [`originalTrialK` M a i, `mode` v] = `mode` (`kact` M a i v).

**What it proves on `pairedAlgebraData`,** with 24 Gaussian-integer adapted modes C_P = `mode` g_P:
- CAR (`B1_car_cc`, `B1_car_ca`, norms 8 and 16);
- the diagonal su(6) ⊗ 1₄ action of K₍₀,₀₎ (`B1_diag`);
- the transverse pair action of K₍₀,₃₎ (`B1_trans`).

The finite parts are decided with `decide +kernel` over `GaussianInt`, taking about 4 minutes of the build. Exact coefficient data for all 27 generators are in `o5_singlet_reduction/b1_coefficients_result.json`. They are all Gaussian integers: diagonal block flavour-diagonal, transverse block pure pair.

**Two practical findings for the next proofs.**
1. `simp`/`rw` with `Finset.sum_smul`, `zero_smul` and `star_sum` do not fire on `Fermion 2 →L[ℂ] Fermion 2` (an instance-path mismatch). Explicit terms with named arguments work, as in upstream `thetaMode`.
2. `decide` cannot synthesize decidability through the private `gammaInt`. Supplying `Fintype.decidableForallFintype` explicitly works.

## 1. Operator algebra: no finite closure (C, float)

`lie_closure_K.py`:
- The 9 diagonal-block K generate a Lie algebra of dimension 35 (su(6) ⊗ 1₄).
- **All 27 K generate all of so(48), dimension 1,128.**

So the operator words required by FIXED52 act on each half-spin Fock module as the full spinor representation of so(48). There is no intermediate Lie algebra whose representation theory could close a finite set of expectation values. **Negative knowledge.**

**Correction (same night, after independent review 27e5b357).**
- The dimension 1,128 is now exact: the review's F₁₀₀₉ Pauli-block closure, lifted to characteristic 0.
- The conclusion above is too strong as worded. Full Lie generation rules out only a *Lie-algebraic* closure. It does not rule out a smaller expectation-value computation; see the [scoping record](FIXED52_SEED_UNIQUENESS_SCOPING_AND_CLOSURE_2026_12_21.md) §4.

## 2. What invariance and adjointness do give (exact)

**Adjoint moving.** Z(x) is self-adjoint, and every mass core is Z^p applied to one of three vectors: s, Φ₀ = (160 s − Z² − B) Z s, or H₀ = Σ T K K K s. So all 144 mass Gram entries reduce to six moment sequences ⟨X, Zⁿ Y⟩ with X, Y ∈ {s, Φ₀, H₀}.

**Invariant class (C, exact).** `invariant_class_mass.py` uses the exact core Grams at the 13 fit fixtures plus the native 135 and 234.
- Every even-degree entry is a homogeneous polynomial in s = tr G, u = e₂(G), v = det G. For degree D it has N(D) = #{2a + 4b + 6c = D} ≤ 10 coefficients.
- The 70 odd-degree entries vanish identically.
- **706 exact out-of-sample checks pass.**
- The whole mass family is fixed by **236 distinct numbers**, against 1,014 distinct fixture values.

**Seed invariance.** Every Spin(9) × SU(2)-invariant operator maps s to a multiple of s, because the invariant line is one-dimensional. Each invariant coefficient above is such a scalar of an invariant contraction of K-words. Products of primitive invariants cost nothing once their scalars are known.

## 3. Pilot entry S3|S3 = ⟨s, Z(x)⁶ s⟩: does it reduce proof complexity?

| route | what must be computed | size (multiply-adds over ℚ(i, √2)) |
|---|---|---|
| explicit fixture evaluation, model | Z³ s at the N(6) = 3 fixtures the invariant class needs (Z has 3.1·10⁵ model nonzeros) | ≈ 3·10⁶ in total (≈ 1–7 h at the measured kernel rates) |
| invariant characters | 3 coefficients. Each is the scalar of an invariant contraction of six K's; up to 15 × 15 space/colour pairing patterns, not factorizable into Casimir scalars (reordering produces so(48) commutators outside the K's) | at least the explicit cost, typically much more |
| spectral measure of Z(d) on s | atoms are closed-form weight sums μ·λ(d). Masses: 9 atoms at 001, 15 at 011, **151 at 123 and 135** (all weight values occur; moments checked against direct application) | 151 unknown masses per generic fixture, against 7 needed moments: no reduction |

Status of the 151, updated after review:
- The upper bound 151 at (1, 2, 3) and (1, 3, 5) is exact (review: the characteristic polynomial is a squared cubic).
- The cyclic dimension at (1, 2, 3) is now exactly 151, by an F_p Hankel rank ([S3|S3 pilot](FIXED52_S3S3_KERNEL_PILOT_2026_12_21.md) §4).
- The counts at 001, 011 and 135 remain floating-point.

**Verdict for the mass family.**
- **Genuine but modest gain.** Adjointness and invariance reduce the *number* of independent quantities: six moment sequences, 236 coefficients, and at most 10 fixtures per entry instead of 13.
- **No reduction where it matters.** They do not make computing any one quantity cheaper. The dominant cost is building the vectors Φ₀ and especially H₀ (about 100 operator applications) and the size of the operators.
- **The 2–3 orders of magnitude needed by the kernel budget are not available from this route.**

**Positive finding.** A *single* entry such as S3|S3 is within reach of the kernel budget, at about 3·10⁶ multiply-adds. That makes it the natural G-L5 kernel pilot, if one is wanted.

**Correction.** The December 20 lead that the cyclic span of the seed under Z(1,2,3) has dimension 24 ([feasibility memo](FIXED52_O5_MASS_CERTIFICATE_FEASIBILITY_2026_12_20.md) §4) is **wrong**. It came from a floating-point power basis. The spectral computation gives dimension 151 at (1,2,3). Floating-point Lanczos is also unreliable here: it loses orthogonality and gives Ritz values off the weight set.

## 4. Seed uniqueness: formalizing representation theory versus native rank certificates (A)

| route | theory to formalize | kernel computation |
|---|---|---|
| representation-theoretic (current certificate) | Spin(6)-singlets = Φ′(Cartan components): skew Howe duality / first fundamental theorem for SU(4) on Λ(ℂ⁴⊗ℂ⁶), plus Casimir separation. Not in Mathlib; large. | tiny: 16 candidates, G₀₃ rank 15 |
| direct native rank | only "invariant ⟺ zero weight and annihilated by positive root vectors" (standard, smaller) | rank 14,287 on the 14,288-dimensional zero-weight space (blocks up to 8,232). A determinant or LU certificate needs about 10⁹–10¹² operations: **infeasible** at the measured kernel rates |
| character count (Weyl/Kostant multiplicity) | the Weyl character / multiplicity formula for Spin(9) × SU(2) (not in Mathlib; large) | cheap with Kronecker packing: a product of 24 binomials as one big natural number and 768 coefficient extractions. Packed GMP arithmetic is fast in the kernel (§2 of the [feasibility memo](FIXED52_NATIVE_O5_LEAN_FEASIBILITY_2026_12_21.md)) |

**Conclusion.** Removing the dependence on standard theorems is **not** the efficient path here: the direct native rank certificate is infeasible. The efficient path formalizes one standard theorem and pairs it with a small computation, either:
- Howe-model completeness with the 16-candidate rank; or
- the multiplicity formula with a packed character computation.

Which theorem is cheaper to formalize is an open scoping question. The owner's caution is borne out.

## 5. Bearing on Relational Intelligence (reported as an example, not as validation)

In this system, the *relations* — adjointness, invariance, polynomial class — determine how few numbers suffice: six sequences, 236 coefficients, one invariant line. They do not determine those numbers. Each still requires evaluating the system along specific operator words. Knowing which relations are sufficient compresses the specification of the answer, not the cost of obtaining it.

The exception is relations backed by a small closed algebra, here the 16-dimensional invariant model for uniqueness. The full operator algebra is so(48), so no such closure exists for the Gram entries.

## 6. Next

1. **G-L5 pilot (optional, owner's call):** a kernel-checked certificate of one entry (S3|S3 at one fixture, then at 3), using B1-style binding and a model-level computation. This measures real cost; I estimate hours.
2. Scope the cheaper of the two seed-uniqueness theorems (Howe completeness versus the multiplicity formula) before any formalization.
3. The symmetric vector-sector model continues only where it changes τ/β certificate size; this pilot shows the vector work does not alter the mass conclusion.
