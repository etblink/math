import BFSSFixed52Trace

/-! Local Lean replay (December 19, 2026): strict elaboration and stock leanchecker replay with
Lean 4.34.1 and Mathlib d13f23b7, receipt fixed52_trace_assembly_receipt_2026_12_19.json.
Not CI-qualified. Staged as a candidate earlier on December 19; first elaborated unchanged
apart from this header. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section
namespace FCP.BFSSFixed52TraceAssembly
open MeasureTheory Real Matrix
open scoped Matrix
open FCP.BFSSFixed52SphereLaw FCP.BFSSFixed52GaussianVolume
open FCP.BFSSFixed52WeightedMoments FCP.BFSSFixed52GramSphere
open FCP.BFSSFixed52OrientationMoment FCP.BFSSFixed52ScalarMargin

/-- The same pointwise profile expansion used by averaged_gram, now exposed
    for transport of integrability as well as equality of integrals. -/
theorem averaged_gram_marginal (a b c : ℝ) (j k : Color) (x : Boson) :
    (∑ i : Fin 9, x (i,j) * x (i,k)) * averaged a b x * averaged c b x =
      ∫ z : Pairs, weighted (gramPoly j k) a b c z x ∂law.prod law := by
  simp only [weighted, gram_value]
  rw [integral_const_mul, mul_assoc]
  congr 1
  unfold averaged
  rw [← integral_prod_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  unfold kernel
  dsimp only
  rw [← Real.exp_add]
  congr 1
  ring

theorem averaged_gram_integrable {a b c : ℝ} (hb : 0 < b) (ha : b ≤ a)
    (hc : b ≤ c) (j k : Color) :
    Integrable (fun x : Boson =>
      (∑ i : Fin 9, x (i,j) * x (i,k)) * averaged a b x * averaged c b x) volume := by
  have hi := (weighted_integrable (gramPoly j k) hb ha hc).integral_prod_right
  exact hi.congr (Filter.Eventually.of_forall
    fun x => (averaged_gram_marginal a b c j k x).symm)

theorem pair_gram_integrable {a b c : ℝ} (hb : 0 < b) (ha : b ≤ a)
    (hc : b ≤ c) (j k : Color) :
    Integrable (fun z : Pairs =>
      (9/2 * (pairMatrix a b c z)⁻¹ j k) *
        ((√π)^27 / (√(pairMatrix a b c z).det)^9)) (law.prod law) := by
  have hi := (weighted_integrable (gramPoly j k) hb ha hc).integral_prod_left
  refine hi.congr (Filter.Eventually.of_forall fun z => ?_)
  have hp : (pairMatrix a b c z).PosDef :=
    precision_pos (by linarith) (by linarith) (by linarith) z.1 z.2
  simpa only [Function.uncurry_def, weighted, gram_value, kernel, profile_pair, pairMatrix] using
    FCP.BFSSFixed52FirstGram.gram _ hp j k

/-- Assemble the finite diagonal sum, keeping all existing width assumptions. -/
theorem averaged_trace {a b c : ℝ} (hb : 0 < b) (ha : b ≤ a) (hc : b ≤ c) :
    (∫ x : Boson, (∑ j : Color, ∑ i : Fin 9, x (i,j)^2) *
        averaged a b x * averaged c b x) =
      (9/2 : ℝ) * (∫ z : Pairs, ((pairMatrix a b c z)⁻¹).trace *
        ((√π)^27 / (√(pairMatrix a b c z).det)^9) ∂law.prod law) := by
  have he (x : Boson) :
      (∑ j : Color, ∑ i : Fin 9, x (i,j)^2) * averaged a b x * averaged c b x =
        ∑ j : Color, (∑ i : Fin 9, x (i,j)*x (i,j)) * averaged a b x * averaged c b x := by
    simp only [pow_two, Finset.sum_mul]
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => averaged_gram_integrable hb ha hc j j)]
  simp_rw [averaged_gram hb ha hc]
  rw [← integral_finsetSum _ (fun j _ => pair_gram_integrable hb ha hc j j)]
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  simp only [Matrix.trace, Matrix.diag, Finset.sum_mul, Finset.mul_sum, mul_assoc]

/-- Rational-width angular evaluation of the assembled trace. -/
theorem averaged_trace_rational {a b c : ℚ} (hb : 0 < b) (ha : b ≤ a) (hc : b ≤ c) :
    let γ : ℝ := ((a : ℝ)+(c : ℝ))/2
    let h : ℝ := ((a : ℝ)-(b : ℝ))/2
    let k : ℝ := ((c : ℝ)-(b : ℝ))/2
    (∫ x : Boson, (∑ j : Color, ∑ i : Fin 9, x (i,j)^2) *
        averaged (a : ℝ) (b : ℝ) x * averaged (c : ℝ) (b : ℝ) x) =
      (9/2 : ℝ) * (gaussianCommonScale b * ((rationalOrientation a b c 0 0 1 : ℝ) +
        (2*γ-h-k)*(rationalOrientation a b c 0 1 0 : ℝ))) := by
  intro γ h k
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have ha' : (b : ℝ) ≤ a := by exact_mod_cast ha
  have hc' : (b : ℝ) ≤ c := by exact_mod_cast hc
  rw [averaged_trace hb' ha' hc']
  simpa only [pairMatrix] using congrArg (fun t : ℝ => (9/2 : ℝ) * t)
    (FCP.BFSSFixed52Trace.trace_gaussian hb ha hc)

#print axioms averaged_gram_marginal
#print axioms averaged_gram_integrable
#print axioms pair_gram_integrable
#print axioms averaged_trace
#print axioms averaged_trace_rational
end FCP.BFSSFixed52TraceAssembly
