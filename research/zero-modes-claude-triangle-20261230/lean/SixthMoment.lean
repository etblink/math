import SeedMoments
import PointsSix

/-! LOCAL CANDIDATE, not qualified. The sixth moment of the literal seed.

* `sixth_points`: `‖Y³s‖²` at the diagonal points `(1,0,0)`, `(0,1,1)`, `(1,1,1)`;
* **`sixth_moment`**: `‖Y(x)³ s‖² = (297640960/3003) s³ + (278873520/1001) s u + (24868000/91) v` for every `x`,
  with `s = ‖x‖²`, `u = invariantU`, `v` the determinant of the Gram matrix of the three colour columns. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 4096

namespace FCP.SixthMoment
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.ReducedTrial FCP.InvariantPowers FCP.PointPowers FCP.SeedMoments FCP.PointsSix

/-- A value from a table. -/
theorem mu_table {a b c : ℤ} {n : ℕ} {V : List (List ℤ)} (g : Goods a b c n FCP.TriangleData.reps V) {q : ℕ} (hq : q < n) {N : ℤ}
    (h : (total fun r => (V.getD r []).getD q 0) = N) : mu q (pt ![a, b, c]) = 2 ^ q * (N : ℝ) / 8072064 := by
  rw [← h, ← total_table g hq]; exact mu_point ![a, b, c] q

theorem sixth_points : mu 3 (pt ![1, 0, 0]) = 297640960 / 3003 ∧ mu 3 (pt ![0, 1, 1]) = 4054368800 / 3003 ∧ mu 3 (pt ![1, 1, 1]) = 5462178320 / 1001 := by
  obtain ⟨h1, h2, h3⟩ := sixth_total
  refine ⟨(mu_table goods_100 (by norm_num) h1).trans ?_, (mu_table goods_011 (by norm_num) h2).trans ?_, (mu_table goods_111 (by norm_num) h3).trans ?_⟩ <;> norm_num

theorem idx3 : idx 3 = {(3, 0, 0), (1, 1, 0), (0, 0, 1)} := by decide +kernel

/-- **The sixth moment, every configuration.** -/
theorem sixth_moment (x : Boson 2) : ‖originalTrialCore FCP.BFSSSU2GaugeG1A.pairedAlgebraData FCP.BFSSFixed52Independent.originalFixed52Seed .S 3 x‖ ^ 2 =
    297640960 / 3003 * (‖x‖ ^ 2) ^ 3 + 278873520 / 1001 * (‖x‖ ^ 2 * invariantU (trialCoordinates x)) + 24868000 / 91 * detG x := by
  obtain ⟨c, h⟩ := mu_form 3
  obtain ⟨p1, p2, p3⟩ := sixth_points
  have f (x : Boson 2) : mu 3 x = c (3, 0, 0) * emon (3, 0, 0) x + c (1, 1, 0) * emon (1, 1, 0) x + c (0, 0, 1) * emon (0, 0, 1) x := by
    rw [h x, idx3, sum_insert (by decide), sum_pair (by decide)]; ring
  rw [f, emon_pt, emon_pt, emon_pt] at p1 p2 p3
  norm_num at p1 p2 p3
  change mu 3 x = _
  rw [f]
  have c1 : c (3, 0, 0) = 297640960 / 3003 := p1
  have c2 : c (1, 1, 0) = 278873520 / 1001 := by linarith
  have c3 : c (0, 0, 1) = 24868000 / 91 := by linarith
  rw [c1, c2, c3]; unfold emon; ring

#print axioms sixth_points
#print axioms sixth_moment

end
end FCP.SixthMoment
