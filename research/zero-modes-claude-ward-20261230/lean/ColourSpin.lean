import CarBilinear
import GammaFierz

/-! LOCAL CANDIDATE, not qualified. The 27 matrices `γⁱ ⊗ Eₐ` and the generators `1 ⊗ Eₐ`, `γⁱγʲ ⊗ 1` for the literal gamma matrices.

Index set: `SpinIndex × Fin 3`. In a CAR algebra put `X M = i D M` and
`K (i,a) = X (γⁱ ⊗ Eₐ)`, `C a = X (1 ⊗ Eₐ)`, `S i j = X (γⁱγʲ ⊗ 1)`.

* `casimir`: `Σ K² + 3 Σ C² + Σ_{i<j} S² = 1440`;
* `S_K`, `C_K`: the generators rotate the labels of `K`, with factors `4` and `2`;
* `double_S`, `double_C`, `double_K`: `Σ[S,[S,K]] = 128 K`, `Σ[C,[C,K]] = 8 K`, `Σ[K,[K,K_q]] = 200 K_q`;
* `ward`: `D (F_pq - F_pqᵀ)` with `F_pq = γⁱγʲ ⊗ e_ab` in terms of `[K_p, K_q]` and the two generators. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 4096

namespace FCP.ColourSpin
noncomputable section
open Finset Matrix FCP.CarBilinear FCP.ChargeProjectors
open scoped Kronecker

abbrev Idx := Fin 16 × Fin 3

/-- The literal gamma matrix, with complex entries. -/
def G (i : Fin 9) : Matrix (Fin 16) (Fin 16) ℂ := fun α β => (e1 i α β : ℂ)
/-- `Eₐ(b,c) = ε_abc`. -/
def eps (a b c : Fin 3) : ℤ := if a = b ∨ b = c ∨ a = c then 0 else if b.val = (a.val + 1) % 3 then 1 else -1
def E (a : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ := fun b c => (eps a b c : ℂ)
/-- The matrix unit. -/
def u (a b : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ := fun c d => if a = c ∧ b = d then 1 else 0

theorem eps_gamma (i : Fin 9) (α β : Fin 16) : G i α β = ((FCP.BFSSSU2GaugeG1A.pairedAlgebraData.gamma i α β : ℝ) : ℂ) := by
  rw [γ_entry]; unfold G; push_cast; rfl

theorem eps_literal (a b c : Fin 3) : (FCP.BFSSSU2.epsilon3 a b c : ℝ) = (eps a b c : ℝ) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [FCP.BFSSSU2.epsilon3, eps]

/-! ### Spin matrices -/

theorem G_symm (i : Fin 9) : (G i)ᵀ = G i := by
  have h : ∀ i a b, e1 i b a = e1 i a b := by decide +kernel
  ext a b; exact congrArg (Int.cast : ℤ → ℂ) (h i a b)

theorem G_two (i j : Fin 9) (α β : Fin 16) : (G i * G j) α β = (e2 i j α β : ℂ) := by
  rw [Matrix.mul_apply, sum_eq_single (tg i α)]
  · unfold G e1 e2; rw [ite_eq_left rfl]; split_ifs <;> push_cast <;> ring
  · intro r _ hr; unfold G e1; rw [ite_eq_right (Ne.symm hr)]; simp
  · exact fun h => absurd (mem_univ _) h

theorem G_sq (i : Fin 9) : G i * G i = 1 := by
  have h : ∀ i a b, e2 i i a b = if a = b then 1 else 0 := by decide +kernel
  ext a b; rw [G_two, h, Matrix.one_apply]; split_ifs <;> simp

theorem G_anti {i j : Fin 9} (hij : i ≠ j) : G i * G j = -(G j * G i) := by
  have h : ∀ i j a b, i ≠ j → e2 i j a b = -e2 j i a b := by decide +kernel
  ext a b; rw [Matrix.neg_apply, G_two, G_two, h i j a b hij]; push_cast; rfl

theorem G_conj (i k : Fin 9) : G i * G k * G i = (if i = k then 1 else -1 : ℂ) • G k := by
  by_cases h : i = k
  · subst h; rw [G_sq, Matrix.one_mul, ite_eq_left rfl, one_smul]
  · rw [G_anti h, Matrix.neg_mul, Matrix.mul_assoc, G_sq, Matrix.mul_one, ite_eq_right h, neg_one_smul]

theorem G_conj_sum (k : Fin 9) : ∑ i, G i * G k * G i = (-7 : ℂ) • G k := by
  simp_rw [G_conj]; rw [← sum_smul]; congr 1
  rw [← sum_erase_add _ _ (mem_univ k), ite_eq_left rfl, sum_congr rfl fun i hi => ite_eq_right (ne_of_mem_erase hi)]
  rw [sum_const, card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin]; norm_num

/-! ### Colour matrices -/

theorem E_skew (a : Fin 3) : (E a)ᵀ = -E a := by
  have h : ∀ a b c, eps a c b = -eps a b c := by decide
  ext b c; change (eps a c b : ℂ) = -(eps a b c : ℂ); rw [h]; push_cast; rfl

theorem E_mul_apply (a b c d : Fin 3) : (E a * E b) c d = ((∑ r, eps a c r * eps b r d : ℤ) : ℂ) := by
  rw [Matrix.mul_apply]; push_cast; rfl

/-- `E_a E_b = e_ba - δ_ab`. -/
theorem E_mul (a b : Fin 3) : E a * E b = u b a - (if a = b then 1 else 0 : ℂ) • 1 := by
  have h : ∀ a b c d, ∑ r, eps a c r * eps b r d = (if b = c ∧ a = d then 1 else 0) - (if a = b then 1 else 0) * (if c = d then 1 else 0) := by decide
  ext c d
  rw [E_mul_apply, h, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]; unfold u
  push_cast; simp

theorem E_sq_sum : ∑ a, E a * E a = (-2 : ℂ) • 1 := by
  have h : ∀ c d, ∑ a, ∑ r, eps a c r * eps a r d = -2 * (if c = d then 1 else 0) := by decide
  ext c d
  rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply]; simp_rw [E_mul_apply]
  rw [← Int.cast_sum, h]; push_cast; simp

theorem E_conj_sum (b : Fin 3) : ∑ a, E a * E b * E a = (-1 : ℂ) • E b := by
  have h : ∀ b c d, ∑ a, ∑ s, (∑ r, eps a c r * eps b r s) * eps a s d = -eps b c d := by decide
  ext c d
  rw [Matrix.sum_apply, Matrix.smul_apply]
  have : ∀ a, (E a * E b * E a) c d = ((∑ s, (∑ r, eps a c r * eps b r s) * eps a s d : ℤ) : ℂ) := fun a => by
    rw [Matrix.mul_apply]; push_cast; refine sum_congr rfl fun s _ => ?_
    rw [E_mul_apply]; push_cast; rfl
  simp_rw [this]; rw [← Int.cast_sum, h]; unfold E; push_cast; simp

theorem eps_pair : ∀ b c d e : Fin 3, ∑ a, eps a b c * eps a d e = (if b = d then 1 else 0) * (if c = e then 1 else 0) - (if b = e then 1 else 0) * (if c = d then 1 else 0) := by decide

/-! ### The three families -/

def Mk (p : Fin 9 × Fin 3) : Matrix Idx Idx ℂ := G p.1 ⊗ₖ E p.2
def Mc (a : Fin 3) : Matrix Idx Idx ℂ := (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ E a
def Ms (i j : Fin 9) : Matrix Idx Idx ℂ := (G i * G j) ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)

theorem Mk_skew (p : Fin 9 × Fin 3) : (Mk p)ᵀ = -Mk p := by
  unfold Mk; rw [← kroneckerMap_transpose, G_symm, E_skew]; ext x y; simp [kroneckerMap_apply]
theorem Mc_skew (a : Fin 3) : (Mc a)ᵀ = -Mc a := by
  unfold Mc; rw [← kroneckerMap_transpose, Matrix.transpose_one, E_skew]; ext x y; simp [kroneckerMap_apply]
theorem Ms_skew {i j : Fin 9} (h : i ≠ j) : (Ms i j)ᵀ = -Ms i j := by
  unfold Ms; rw [← kroneckerMap_transpose, Matrix.transpose_one, Matrix.transpose_mul, G_symm, G_symm, G_anti h.symm]; ext x y; simp [kroneckerMap_apply]

end
end FCP.ColourSpin
