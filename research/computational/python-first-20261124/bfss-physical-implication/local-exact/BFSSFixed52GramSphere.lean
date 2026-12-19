import BFSSFixed52FirstGram
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section
namespace FCP.BFSSFixed52GramSphere
open MeasureTheory Real MvPolynomial
open FCP.BFSSFixed52SphereLaw FCP.BFSSFixed52GaussianVolume FCP.BFSSFixed52WeightedMoments

abbrev Pairs := Axis × Axis

def gramPoly (a b : Color) : Weight := ∑ i : Fin 9, X (i,a) * X (i,b)

theorem gram_value (a b : Color) (z : Pairs) (x : Boson) :
    value (gramPoly a b) z x = ∑ i : Fin 9, x (i,a) * x (i,b) := by
  simp [value, gramPoly]

theorem integrated_gram {a b c : ℝ} (hb : 0 < b) (ha : b ≤ a) (hc : b ≤ c) (j k : Color) :
    (∫ x : Boson, ∫ z : Pairs,
      (∑ i : Fin 9, x (i,j) * x (i,k)) * kernel a b c z x ∂law.prod law) =
    ∫ z : Pairs, (9/2 * (pairMatrix a b c z)⁻¹ j k) *
      ((√π)^27 / (√(pairMatrix a b c z).det)^9) ∂law.prod law := by
  have hs := weighted_swap (gramPoly j k) hb ha hc
  simp only [weighted, gram_value] at hs
  rw [hs]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  have hp : (pairMatrix a b c z).PosDef := precision_pos (by linarith) (by linarith) (by linarith) z.1 z.2
  simpa only [kernel, profile_pair, pairMatrix] using FCP.BFSSFixed52FirstGram.gram _ hp j k

theorem averaged_gram {a b c : ℝ} (hb : 0 < b) (ha : b ≤ a) (hc : b ≤ c) (j k : Color) :
    (∫ x : Boson, (∑ i : Fin 9, x (i,j) * x (i,k)) * averaged a b x * averaged c b x) =
    ∫ z : Pairs, (9/2 * (pairMatrix a b c z)⁻¹ j k) *
      ((√π)^27 / (√(pairMatrix a b c z).det)^9) ∂law.prod law := by
  rw [← integrated_gram hb ha hc j k]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  rw [integral_const_mul]
  rw [mul_assoc]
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

#print axioms integrated_gram
#print axioms averaged_gram
end FCP.BFSSFixed52GramSphere
