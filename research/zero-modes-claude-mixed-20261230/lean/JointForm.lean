import JPhi300
import JPhi210
import JPhi201
import JPhi120
import JPhi111
import JPhi102
import JPhi030
import JPhi021
import JPhi012
import JPhi003
import JH3300
import JH3210
import JH3201
import JH3120
import JH3102
import JH3030
import JH3021
import JH3012
import JH3003

/-! LOCAL CANDIDATE, not qualified. The literal cubic sources on the eighteen representatives of the seed certificate.

`phT m`, `h3T m`: the eighteen tensors of the coefficient `X^m`. **`phi_tensors`**, **`h3_tensors`**: at every integer point the literal
`Φ` and `H₃` vectors are the sums over the ten and nine monomials of the sector families, with the factors `1/(7√2)` and `1/(7 · 2640 √2)`.
The `7` is the common denominator of the scales `(1/den) ε g`. -/

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace FCP.BlockArrays
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.DigitArrays FCP.TensorTree FCP.LiteralGenerators FCP.FieldPackage
open FCP.SeedMoments (pt)
open FCP.TreeRecords (vecG ew')
open Finset

local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed

noncomputable def phT : ℕ × ℕ × ℕ → List T
  | (3, 0, 0) => Phi300.trees
  | (2, 1, 0) => Phi210.trees
  | (2, 0, 1) => Phi201.trees
  | (1, 2, 0) => Phi120.trees
  | (1, 1, 1) => Phi111.trees
  | (1, 0, 2) => Phi102.trees
  | (0, 3, 0) => Phi030.trees
  | (0, 2, 1) => Phi021.trees
  | (0, 1, 2) => Phi012.trees
  | (0, 0, 3) => Phi003.trees
  | _ => []
noncomputable def h3T : ℕ × ℕ × ℕ → List T
  | (3, 0, 0) => H3300.trees
  | (2, 1, 0) => H3210.trees
  | (2, 0, 1) => H3201.trees
  | (1, 2, 0) => H3120.trees
  | (1, 0, 2) => H3102.trees
  | (0, 3, 0) => H3030.trees
  | (0, 2, 1) => H3021.trees
  | (0, 1, 2) => H3012.trees
  | (0, 0, 3) => H3003.trees
  | _ => []
/-- The nine monomials of `H₃`. -/
def monH : List (ℕ × ℕ × ℕ) := [(3, 0, 0), (2, 1, 0), (2, 0, 1), (1, 2, 0), (1, 0, 2), (0, 3, 0), (0, 2, 1), (0, 1, 2), (0, 0, 3)]
def mv (X : Fin 3 → ℤ) (m : ℕ × ℕ × ℕ) : ℤ := X 0 ^ m.1 * X 1 ^ m.2.1 * X 2 ^ m.2.2

/-! ### Generic space -/
section Gen
variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
/-- `t q Σ_{m ∈ L} a_m x_m`. -/
def comb (t : ℝ) (q : ℂ) (a : ℕ × ℕ × ℕ → ℤ) (x : ℕ × ℕ × ℕ → A) (L : List (ℕ × ℕ × ℕ)) : A := t • q • (L.map fun m => (a m : ℂ) • x m).sum

theorem list_exV (B : ℕ → ℕ → A) (a : ℕ × ℕ × ℕ → ℤ) (v : ℕ × ℕ × ℕ → ℕ → ℕ → ℤ) : ∀ L : List (ℕ × ℕ × ℕ),
    (L.map fun m => (a m : ℂ) • exV B (fun _ => 1) (v m)).sum = exV B (fun _ => 1) fun k j => (L.map fun m => a m * v m k j).sum
  | [] => (exV_nil B _).symm
  | m :: L => by
    rw [List.map_cons, List.sum_cons, list_exV B a v L]
    have e : (a m : ℂ) • exV B (fun _ => 1) (v m) = exV B (fun _ => 1) fun k j => a m * v m k j := by
      rw [exV_scale, ← exV_int B (fun _ => 1) (fun _ => a m)]
      exact exV_congr B (fun k _ => by rw [mul_one, one_mul]) fun k _ => rfl
    rw [e]; exact exV_add B _ _ _

/-- A list of families, each a multiple of an array. -/
theorem fam_sum (B : ℕ → ℕ → A) (a : ℕ × ℕ × ℕ → ℤ) (x : ℕ × ℕ × ℕ → A) (v : ℕ × ℕ × ℕ → ℕ → ℕ → ℤ) (c : ℤ) (w : ℕ → ℕ → ℤ) (L : List (ℕ × ℕ × ℕ))
    (h : ∀ m ∈ L, x m = exV B (fun _ => 1) fun k j => c * v m k j) (hw : ∀ k < 7, ∀ j, (L.map fun m => a m * v m k j).sum = w k j)
    (y : A) (t : ℝ) (z q : ℂ) (hy : y = t • exV B (fun _ => z) w) (hz : z = q * (c : ℂ)) : y = comb t q a x L := by
  have e : (L.map fun m => (a m : ℂ) • x m) = L.map fun m => (a m : ℂ) • exV B (fun _ => 1) fun k j => c * v m k j := List.map_congr_left fun m hm => by rw [h m hm]
  unfold comb
  rw [hy, e, list_exV B a fun m k j => c * v m k j, exV_scale]
  refine congrArg _ ?_
  have f : exV B (fun _ => z) w = exV B (fun _ => q) fun k j => c * w k j := by
    rw [← exV_int B (fun _ => q) (fun _ => c)]; exact exV_congr B (fun k _ => hz) fun k _ => rfl
  rw [f]
  refine exV_congr B (fun k _ => (mul_one q).symm) fun k hk => ?_
  funext j
  rw [← hw k hk j, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun m _ => by ring)
end Gen

theorem ph_out : ∀ m ∈ mon3, vecG ew' (fam (secsJ (phT m))) = exV bs (fun _ => 1) fun k j => 56 * sem f₀ (swE (phC m)) k j := by
  intro m hm
  unfold mon3 at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Phi300.out.1
  · exact Phi210.out.1
  · exact Phi201.out.1
  · exact Phi120.out.1
  · exact Phi111.out.1
  · exact Phi102.out.1
  · exact Phi030.out.1
  · exact Phi021.out.1
  · exact Phi012.out.1
  · exact Phi003.out.1
theorem h3_out : ∀ m ∈ monH, vecG ew' (fam (secsJ (h3T m))) = exV bs (fun _ => 1) fun k j => -139776 * h3C m k j := by
  intro m hm
  unfold monH at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H3300.out.1
  · exact H3210.out.1
  · exact H3201.out.1
  · exact H3120.out.1
  · exact H3102.out.1
  · exact H3030.out.1
  · exact H3021.out.1
  · exact H3012.out.1
  · exact H3003.out.1

theorem ph_words (X : Fin 3 → ℤ) (k : ℕ) (hk : k < 7) (j : ℕ) : (mon3.map fun m => mv X m * sem f₀ (swE (phC m)) k j).sum = phiV X seedV k j := by
  have := congrFun (phi_words X f₀ hk) j
  change _ = phiV X (f₀ 0) k j
  rw [this]; unfold mon3 mv
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
theorem h3_words' (X : Fin 3 → ℤ) (k : ℕ) (hk : k < 7) (j : ℕ) : (monH.map fun m => mv X m * h3C m k j).sum = h3V X k j := by
  rw [h3_words X k j]; unfold monH mon3 mv
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show h3C (1, 1, 1) k j = 0 from rfl]; ring

theorem phi_const : ((Real.sqrt 2 ^ 0 * κF .Phi : ℝ) : ℂ) = ((1 / (7 * Real.sqrt 2) : ℝ) : ℂ) * ((56 : ℤ) : ℂ) := by
  have h : Real.sqrt 2 ≠ 0 := by positivity
  unfold κF
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul]
  refine congrArg _ ?_
  push_cast; field_simp; norm_num
theorem h3_const : ((Real.sqrt 2 ^ 0 * κF .H3 : ℝ) : ℂ) = ((1 / (7 * (2640 * Real.sqrt 2)) : ℝ) : ℂ) * ((-139776 : ℤ) : ℂ) := by
  have h : Real.sqrt 2 ≠ 0 := by positivity
  unfold κF
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul]
  refine congrArg _ ?_
  push_cast; field_simp; norm_num

theorem fam_at (X : Fin 3 → ℤ) (f : Family) (v : ℕ → ℕ → ℤ) (h : ∀ k, cA f X k = v k) : originalTrialCore pairedAlgebraData s₀ f 0 (pt X) =
    (1 / Real.sqrt 8072064 : ℝ) • exV bs (fun _ => ((Real.sqrt 2 ^ 0 * κF f : ℝ) : ℂ)) v := by
  have e : (fun k => zp X 0 k (cA f X k)) = v := funext fun k => (zp_zero X k _).trans (h k)
  rw [core_point, e]

/-- **`Φ` on the eighteen representatives:** `(1/√8072064) (1/(7√2)) Σ_m X^m Σ_sectors (7/den) ε g · (tensor of m)`. -/
theorem phi_tensors (X : Fin 3 → ℤ) : originalTrialCore pairedAlgebraData s₀ .Phi 0 (pt X) =
    comb (1 / Real.sqrt 8072064) ((1 / (7 * Real.sqrt 2) : ℝ) : ℂ) (mv X) (fun m => vecG ew' (fam (secsJ (phT m)))) mon3 :=
  fam_sum bs (mv X) (fun m => vecG ew' (fam (secsJ (phT m)))) (fun m => sem f₀ (swE (phC m))) 56 (phiV X seedV) mon3 ph_out (ph_words X) _ _ _ _ (fam_at X .Phi _ fun _ => rfl) phi_const

/-- **`H₃` on the eighteen representatives:** the same with the factor `1/(7 · 2640 √2)`. -/
theorem h3_tensors (X : Fin 3 → ℤ) : originalTrialCore pairedAlgebraData s₀ .H3 0 (pt X) =
    comb (1 / Real.sqrt 8072064) ((1 / (7 * (2640 * Real.sqrt 2)) : ℝ) : ℂ) (mv X) (fun m => vecG ew' (fam (secsJ (h3T m)))) monH :=
  fam_sum bs (mv X) (fun m => vecG ew' (fam (secsJ (h3T m)))) h3C (-139776) (h3V X) monH h3_out (h3_words' X) _ _ _ _ (fam_at X .H3 _ fun _ => rfl) h3_const

#print axioms phi_tensors
#print axioms h3_tensors
end
end FCP.BlockArrays
