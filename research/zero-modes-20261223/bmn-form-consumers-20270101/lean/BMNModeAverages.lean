import BMNOddRemainder
import Mathlib.Analysis.InnerProductSpace.Continuous

/-! Symmetry for inverse-paired finite averages, followed by graph-image
limits. No boundedness of the original charge or equality of input/output
mode labels is assumed. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BMNOdd
open scoped BigOperators
open Filter Topology

variable {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem invariant_complex_pairing (D : V →ₗ[ℂ] E) (U : V →ₗ[ℂ] V)
    (h : ∀ f, ‖D (U f)‖ ^ 2 = ‖D f‖ ^ 2) (f g : V) :
    inner ℂ (D (U f)) (D (U g)) = inner ℂ (D f) (D g) := by
  apply Complex.ext (invariant_real_pairing D U h f g)
  have him := invariant_real_pairing D U h f (Complex.I • g)
  simp only [map_smul, inner_smul_right, Complex.mul_re, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_sub, neg_inj] at him
  exact him

/-- A finite weighted average is symmetric for the complex pulled-back
form when inverse group elements have conjugate coefficients. The
coefficients include any real normalization of the sum. -/
theorem finite_average_symm {ι : Type*} [Fintype ι] (D : V →ₗ[ℂ] E)
    (U : ι → V →ₗ[ℂ] V) (inv : ι ≃ ι) (c : ι → ℂ)
    (hc : ∀ i, c (inv i) = starRingEnd ℂ (c i))
    (hinv : ∀ i g, U i (U (inv i) g) = g)
    (henergy : ∀ i f, ‖D (U i f)‖ ^ 2 = ‖D f‖ ^ 2) (f g : V) :
    inner ℂ (D (∑ i, c i • U i f)) (D g) =
      inner ℂ (D f) (D (∑ i, c i • U i g)) := by
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  refine Fintype.sum_equiv inv _ _ (fun i => ?_)
  rw [hc]
  have h := invariant_complex_pairing D (U i) (henergy i) f (U (inv i) g)
  rw [hinv] at h
  rw [h]

/-- Form symmetry survives graph-image convergence of finite approximants.
Only convergence of D applied to the averaged input is required here. -/
theorem limit_average_symm (D : V →ₗ[ℂ] E) (P : V →ₗ[ℂ] V)
    (A : ℕ → V →ₗ[ℂ] V)
    (hsymm : ∀ n f g, inner ℂ (D (A n f)) (D g) = inner ℂ (D f) (D (A n g)))
    (hlim : ∀ f, Tendsto (fun n => D (A n f)) atTop (nhds (D (P f)))) (f g : V) :
    inner ℂ (D (P f)) (D g) = inner ℂ (D f) (D (P g)) := by
  have hl := (hlim f).inner (𝕜 := ℂ) (tendsto_const_nhds (x := D g))
  have hr := (tendsto_const_nhds (x := D f)).inner (𝕜 := ℂ) (hlim g)
  exact tendsto_nhds_unique hl (hr.congr (fun n => (hsymm n f g).symm))

/-- This is an input-only Parseval consumer. Orthogonal mode vectors whose
sum converges in input norm automatically have the squared-norm HasSum. -/
theorem input_parseval_of_hasSum {ι : Type*} (v : ι → E) (f : E)
    (hs : HasSum v f)
    (ho : ∀ i j, i ≠ j → (inner ℂ (v i) (v j)).re = 0) :
    HasSum (fun i => ‖v i‖ ^ 2) (‖f‖ ^ 2) := by
  have h := hs.norm.pow 2
  exact h.congr (fun s => norm_sum_sq_of_re_orth s v (fun i _ j _ hij => ho i j hij))

end FCP.BMNOdd
#print axioms FCP.BMNOdd.invariant_complex_pairing
#print axioms FCP.BMNOdd.finite_average_symm
#print axioms FCP.BMNOdd.limit_average_symm
#print axioms FCP.BMNOdd.input_parseval_of_hasSum
