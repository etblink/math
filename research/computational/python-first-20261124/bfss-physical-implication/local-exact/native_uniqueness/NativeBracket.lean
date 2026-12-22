import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3M4LB1C1OriginalSource48SkewKMajoranaCovariance
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3M4W0C2B0NOriginalSource48RealComplexCoefficientAdapter
import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.BigOperators.Field

/-! LOCAL CANDIDATE (not staged, not qualified). Bivector bracket from Majorana covariance.

The historical gate W0C2B2 tried to prove `[K(A), K(B)] = K(AB - BA)` through gamma-centrality of the
defect and stopped after two native REDs (kernel timeout; recursion depth). This file uses a shorter
route: the Leibniz rule `[K, γ_r γ_s] = [K, γ_r] γ_s + γ_r [K, γ_s]` and the QUALIFIED covariance
`[K(A), γ_k] = Σ_p A_{pk} γ_p` (LB1C1, run 43901524171). The algebra is proved once for an arbitrary
finite index type, field and ring (`Kf_bracket`), with scalars entering only through a central ring
homomorphism. Only `A` needs to be skew; `B` is arbitrary.

Engineering note (measured 2026-12-22): a first version with typeclass scalar actions (`[Module S R]`)
failed at instantiation with `whnf`/`isDefEq` timeouts even at 4M heartbeats; diagnostics showed the
elaborator unfolding the Majorana operators themselves (813k `DFunLike.coe` unfoldings) after the
generic and concrete `•` instances failed to unify reducibly. Passing scalars through a plain
function `ψ c = c • 1` with explicit homomorphism laws avoids every such unification. -/
set_option autoImplicit false

namespace FCP.NativeBracket
open scoped BigOperators


theorem leibniz {R : Type*} [Ring R] (K x y : R) :
    K * (x * y) - (x * y) * K = (K * x - x * K) * y + x * (K * y - y * K) := by
  noncomm_ring

/-- Generic bivector bracket. Scalars enter only through a central ring homomorphism `ψ`, so no
scalar-action instance has to be unified with the operator algebra's own instances. -/
theorem Kf_bracket {ι R : Type*} [Fintype ι] [Ring R] (ψ : ℂ → R)
    (hmul : ∀ a b, ψ (a * b) = ψ a * ψ b) (hsub : ∀ a b, ψ (a - b) = ψ a - ψ b)
    (hneg : ∀ a, ψ (-a) = -ψ a) (hsum : ∀ f : ι → ℂ, ψ (∑ r, f r) = ∑ r, ψ (f r))
    (hψ : ∀ c x, ψ c * x = x * ψ c) (γ : ι → R) (K : Matrix ι ι ℂ → R)
    (hK : ∀ M : Matrix ι ι ℂ, K M = ∑ p, ∑ q, ψ (M p q / 4) * (γ p * γ q))
    (A B : Matrix ι ι ℂ)
    (hcov : ∀ k, K A * γ k - γ k * K A = ∑ p, ψ (A p k) * γ p)
    (hA : ∀ p q, A p q = -A q p) :
    K A * K B - K B * K A = K (A * B - B * A) := by
  classical
  have h1 : K A * K B - K B * K A =
      ∑ r, ∑ s, ψ (B r s / 4) * (K A * (γ r * γ s) - (γ r * γ s) * K A) := by
    rw [hK B, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hc : K A * ψ (B r s / 4) = ψ (B r s / 4) * K A := (hψ _ _).symm
    rw [mul_sub]
    congr 1
    · rw [← mul_assoc, hc, mul_assoc]
    · rw [mul_assoc]
  have h2 : ∀ r s, K A * (γ r * γ s) - (γ r * γ s) * K A =
      ∑ p, (ψ (A p r) * (γ p * γ s) + ψ (A p s) * (γ r * γ p)) := by
    intro r s
    rw [leibniz, hcov r, hcov s, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_assoc, ← mul_assoc (γ r), ← hψ, mul_assoc]
  have e1 : (∑ r, ∑ s, ∑ p, ψ (B r s / 4 * A p r) * (γ p * γ s)) =
      ∑ p, ∑ q, ∑ r, ψ (A p r * B r q / 4) * (γ p * γ q) := by
    calc (∑ r, ∑ s, ∑ p, ψ (B r s / 4 * A p r) * (γ p * γ s))
        = ∑ r, ∑ p, ∑ s, ψ (B r s / 4 * A p r) * (γ p * γ s) :=
          Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ p, ∑ r, ∑ s, ψ (B r s / 4 * A p r) * (γ p * γ s) := Finset.sum_comm
      _ = ∑ p, ∑ s, ∑ r, ψ (B r s / 4 * A p r) * (γ p * γ s) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ =>
            Finset.sum_congr rfl fun r _ => ?_
          congr 2; ring
  have e2 : (∑ r, ∑ s, ∑ p, ψ (B r s / 4 * A p s) * (γ r * γ p)) =
      -(∑ p, ∑ q, ∑ r, ψ (B p r * A r q / 4) * (γ p * γ q)) := by
    calc (∑ r, ∑ s, ∑ p, ψ (B r s / 4 * A p s) * (γ r * γ p))
        = ∑ r, ∑ p, ∑ s, ψ (B r s / 4 * A p s) * (γ r * γ p) :=
          Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ r, ∑ p, ∑ s, -(ψ (B r s * A s p / 4) * (γ r * γ p)) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ =>
            Finset.sum_congr rfl fun s _ => ?_
          rw [← neg_mul, ← hneg, hA p s]
          congr 2; ring
      _ = _ := by simp only [Finset.sum_neg_distrib]
  have hR : K (A * B - B * A) =
      (∑ p, ∑ q, ∑ r, ψ (A p r * B r q / 4) * (γ p * γ q)) -
      (∑ p, ∑ q, ∑ r, ψ (B p r * A r q / 4) * (γ p * γ q)) := by
    rw [hK, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_sub_distrib, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
      ← Finset.sum_sub_distrib, Finset.sum_div, hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← sub_mul, ← hsub]; congr 2; ring
  rw [h1, hR]
  simp_rw [h2]
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  simp only [← mul_assoc, ← hmul] at e1 e2 ⊢
  rw [e1, e2, sub_eq_add_neg]

section Original
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSource48NormalizedFockGamma
open FCP.BFSSP3M4LB1SOriginalSource48SkewMatrixFockBivector
open FCP.BFSSP3M4LB1C1OriginalSource48SkewKMajoranaCovariance
open FCP.BFSSP3M4W0C2B0NOriginalSource48RealComplexCoefficientAdapter

abbrev Op := Fermion 2 →L[ℂ] Fermion 2

/-- The central scalar embedding `c ↦ c • 1`, built from the operator algebra's own scalar action. -/
noncomputable def ψ (c : ℂ) : Op := c • (1 : Op)

theorem ψ_mul (c : ℂ) (T : Op) : ψ c * T = c • T := by rw [ψ, smul_mul_assoc, one_mul]

theorem ψ_comm (c : ℂ) (T : Op) : ψ c * T = T * ψ c := by
  rw [ψ_mul, ψ, mul_smul_comm, mul_one]

theorem ψ_hmul (a b : ℂ) : ψ (a * b) = ψ a * ψ b := by rw [ψ_mul, ψ, ψ, mul_smul]
theorem ψ_hadd (a b : ℂ) : ψ (a + b) = ψ a + ψ b := add_smul a b (1 : Op)
theorem ψ_hzero : ψ 0 = 0 := zero_smul ℂ (1 : Op)
theorem ψ_hsub (a b : ℂ) : ψ (a - b) = ψ a - ψ b := by
  refine eq_sub_of_add_eq ?_
  rw [← ψ_hadd, sub_add_cancel]
theorem ψ_hneg (a : ℂ) : ψ (-a) = -ψ a := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← ψ_hadd, neg_add_cancel, ψ_hzero]
/-- `ψ` as an additive homomorphism, for sums. -/
noncomputable def ψAdd : ℂ →+ Op where
  toFun := ψ
  map_zero' := ψ_hzero
  map_add' := ψ_hadd
theorem ψ_hsum (f : Source48Label → ℂ) : ψ (∑ r, f r) = ∑ r, ψ (f r) :=
  map_sum ψAdd f Finset.univ

/-- The generic bracket specialised to the operator type, with every operator-valued datum abstract.
Instance unification therefore cannot fall back on unfolding the Majoranas. -/
theorem op_bracket (φ : ℂ → Op)
    (hmul : ∀ a b, φ (a * b) = φ a * φ b) (hsub : ∀ a b, φ (a - b) = φ a - φ b)
    (hneg : ∀ a, φ (-a) = -φ a) (hsum : ∀ f : Source48Label → ℂ, φ (∑ r, f r) = ∑ r, φ (f r))
    (hφ : ∀ c x, φ c * x = x * φ c) (γ : Source48Label → Op)
    (K : Matrix Source48Label Source48Label ℂ → Op)
    (hK : ∀ M, K M = ∑ p, ∑ q, φ (M p q / 4) * (γ p * γ q))
    (A B : Matrix Source48Label Source48Label ℂ)
    (hcov : ∀ k, K A * γ k - γ k * K A = ∑ p, φ (A p k) * γ p)
    (hA : ∀ p q, A p q = -A q p) :
    K A * K B - K B * K A = K (A * B - B * A) :=
  Kf_bracket φ hmul hsub hneg hsum hφ γ K hK A B hcov hA

/-- Complex-coefficient contraction, scalars through `ψ`. -/
noncomputable def Kc (N : Matrix Source48Label Source48Label ℂ) : Op :=
  ∑ p : Source48Label, ∑ q : Source48Label,
    ψ (N p q / 4) * (sourceNormalizedGamma p * sourceNormalizedGamma q)

theorem real_smul_eq_ψ (a : ℝ) (T : Op) : a • T = ψ (a : ℂ) * T := by
  rw [FCP.BFSSS1V52L9E5B0.originalFockOperator_real_smul_eq_complex_smul, ψ_mul]

theorem bivectorK_eq_Kc (M : Matrix Source48Label Source48Label ℝ) :
    originalSource48BivectorK M = Kc (originalSource48_complexify M) := by
  unfold originalSource48BivectorK Kc
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [real_smul_eq_ψ]
  congr 2
  change ((M p q / 4 : ℝ) : ℂ) = ((M p q : ℝ) : ℂ) / 4
  push_cast; ring

/-- `[K(A), K(B)] = K(AB - BA)` on the original Fermion 2 Fock space, for skew `A` and any `B`. -/
theorem bivectorK_bracket (A B : Matrix Source48Label Source48Label ℝ) (hA : ∀ p q, A p q = -A q p) :
    originalSource48BivectorK A * originalSource48BivectorK B -
      originalSource48BivectorK B * originalSource48BivectorK A =
      originalSource48BivectorK (A * B - B * A) := by
  have hcov : ∀ k, Kc (originalSource48_complexify A) * sourceNormalizedGamma k -
      sourceNormalizedGamma k * Kc (originalSource48_complexify A) =
      ∑ p, ψ ((originalSource48_complexify A) p k) * sourceNormalizedGamma p := by
    intro k
    rw [← bivectorK_eq_Kc, originalSource48BivectorK_skew_commutator_gamma A hA]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [real_smul_eq_ψ]
    rfl
  have hAc : ∀ p q, (originalSource48_complexify A) p q = -(originalSource48_complexify A) q p := by
    intro p q
    change ((A p q : ℝ) : ℂ) = -((A q p : ℝ) : ℂ)
    rw [hA p q]; push_cast; ring
  have hK : ∀ N : Matrix Source48Label Source48Label ℂ, Kc N =
      ∑ p, ∑ q, ψ (N p q / 4) * (sourceNormalizedGamma p * sourceNormalizedGamma q) := fun _ => rfl
  have key := op_bracket ψ ψ_hmul ψ_hsub ψ_hneg ψ_hsum ψ_comm sourceNormalizedGamma Kc hK
    (originalSource48_complexify A) (originalSource48_complexify B) hcov hAc
  rw [bivectorK_eq_Kc, bivectorK_eq_Kc, bivectorK_eq_Kc, map_sub, map_mul, map_mul]
  exact key

/-- Common null vectors of `K(A)` and `K(B)` are null for `K(AB - BA)`. -/
theorem bivectorK_bracket_annihilates (A B : Matrix Source48Label Source48Label ℝ)
    (hA : ∀ p q, A p q = -A q p) (v : Fermion 2)
    (ha : originalSource48BivectorK A v = 0) (hb : originalSource48BivectorK B v = 0) :
    originalSource48BivectorK (A * B - B * A) v = 0 := by
  have h := congrArg (fun T : Op => T v) (bivectorK_bracket A B hA)
  simp only [sub_apply, mul_apply_eq_comp, ha, hb, map_zero, sub_zero] at h
  exact h.symm

end Original

#print axioms Kf_bracket
#print axioms bivectorK_bracket
#print axioms bivectorK_bracket_annihilates

end FCP.NativeBracket
