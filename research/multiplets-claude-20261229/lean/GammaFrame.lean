import MixedType
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSMSYPythonGammaRows

/-! LOCAL CANDIDATE, not qualified. The completeness certificate for the literal gamma matrices of the source.

On the plus eigenspace of `γ⁸` (the first eight spin labels) the 28 matrices `γ^iγ^j`, `i < j < 8`, satisfy
`Σ_{i,j} (γ^iγ^j)_ab (γ^iγ^j)_cd = 8 (δ_ac δ_bd − δ_ad δ_bc)` (both orders of `i ≠ j` counted). This is the statement `DᵀD = 4` of `anchor_chiral_basis.py`, checked by the kernel
over the integers (`decide +kernel`: no axiom, no compiled evaluation) and moved to the original matrices by `sourceGamma_entry`. -/
set_option autoImplicit false

namespace FCP.GammaFrame
noncomputable section
open OAI.BFSSQuantum FCP.BFSSSU2GaugeG1A FCP.BFSSMSYPythonGammaRows Finset

def tgt (i : Fin 8) (a : Fin 16) : Fin 16 := pythonRowTarget i.castSucc a
def sgn (i : Fin 8) (a : Fin 16) : ℤ := pythonRowSign i.castSucc a
/-- The entry `(a,b)` of `γ^iγ^j`, and zero for `i = j`. -/
def ent (i j : Fin 8) (a b : Fin 16) : ℤ := if i = j then 0 else if tgt j (tgt i a) = b then sgn i a * sgn j (tgt i a) else 0
def em (a : Fin 8) : Fin 16 := Fin.castLE (by decide) a

set_option maxRecDepth 100000 in
/-- The finite certificate. -/
theorem frame_int : ∀ a b e f : Fin 8, ∑ i, ∑ j, ent i j (em a) (em b) * ent i j (em e) (em f) =
    8 * ((if em e = em a then 1 else 0) * (if em f = em b then 1 else 0) - (if em f = em a then 1 else 0) * (if em e = em b then 1 else 0)) := by decide +kernel

set_option maxRecDepth 100000 in
/-- `γ^iγ^j` maps the plus eigenspace to itself. -/
theorem block_int : ∀ (i j a : Fin 8) (b : Fin 16), 8 ≤ b.val → ent i j (em a) b = 0 := by decide +kernel

/-! ### Transfer to the original matrices. -/

/-- The plus eigenspace. -/
def S : Finset (Fin 16) := univ.filter fun a => a.val < 8
theorem S_card : S.card = 8 := by decide
theorem mem_S {a : Fin 16} : a ∈ S ↔ a.val < 8 := by simp [S]
theorem S_em {a : Fin 16} (h : a ∈ S) : ∃ x : Fin 8, em x = a := ⟨⟨a.val, mem_S.mp h⟩, Fin.ext rfl⟩

/-- The signs of `γ⁸`. -/
def ε (s : Fin 16) : ℝ := if s.val < 8 then 1 else -1
theorem ε_sq (s : Fin 16) : ε s * ε s = 1 := by unfold ε; split_ifs <;> norm_num

theorem eight_int : ∀ s : Fin 16, pythonRowTarget 8 s = s ∧ pythonRowSign 8 s = if s.val < 8 then 1 else -1 := by decide

theorem g_entry (k : Fin 9) (a b : Fin 16) : FCP.MixedType.g pairedAlgebraData k a b = if pythonRowTarget k a = b then ((pythonRowSign k a : ℤ) : ℂ) else 0 := by
  change ((pairedAlgebraData.gamma k a b : ℝ) : ℂ) = _
  rw [sourceGamma_entry]; split_ifs <;> simp

theorem g_eight : FCP.MixedType.g pairedAlgebraData 8 = Matrix.diagonal fun s => (ε s : ℂ) := by
  ext a b
  rw [g_entry, (eight_int a).1, (eight_int a).2, Matrix.diagonal_apply]
  unfold ε; split_ifs <;> simp

theorem g_pair (i j : Fin 8) (hij : i ≠ j) (a b : Fin 16) : (FCP.MixedType.g pairedAlgebraData i.castSucc * FCP.MixedType.g pairedAlgebraData j.castSucc) a b = ((ent i j a b : ℤ) : ℂ) := by
  rw [Matrix.mul_apply, sum_eq_single (tgt i a) (fun c _ hc => by rw [g_entry, ite_eq_right (show ¬ pythonRowTarget i.castSucc a = c from Ne.symm hc), zero_mul]) (fun h => absurd (mem_univ _) h), g_entry, g_entry]
  unfold ent tgt sgn
  rw [ite_eq_left rfl, ite_eq_right hij]
  split_ifs <;> simp

/-- The projected pair, entry by entry. -/
theorem proj_entry (i j : Fin 8) (a b : Fin 16) : (if i = j then (0 : Matrix (Fin 16) (Fin 16) ℂ) else (1 / 2 : ℂ) • ((1 + FCP.MixedType.g pairedAlgebraData 8) *
    (FCP.MixedType.g pairedAlgebraData i.castSucc * FCP.MixedType.g pairedAlgebraData j.castSucc))) a b = if a ∈ S then ((ent i j a b : ℤ) : ℂ) else 0 := by
  by_cases hij : i = j
  · rw [ite_eq_left hij]; unfold ent; rw [ite_eq_left hij]; simp
  · rw [ite_eq_right hij, Matrix.smul_apply, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, g_eight, Matrix.diagonal_mul, g_pair i j hij, smul_eq_mul]
    by_cases h : a.val < 8
    · rw [ite_eq_left (mem_S.mpr h)]; unfold ε; rw [ite_eq_left h]; push_cast; ring
    · rw [ite_eq_right (fun k => h (mem_S.mp k))]; unfold ε; rw [ite_eq_right h]; push_cast; ring

/-- **The completeness identity for the original matrices.** -/
theorem frame (a b e f : Fin 16) : ∑ p : Fin 8 × Fin 8, (if p.1 = p.2 then (0 : Matrix (Fin 16) (Fin 16) ℂ) else (1 / 2 : ℂ) • ((1 + FCP.MixedType.g pairedAlgebraData 8) *
      (FCP.MixedType.g pairedAlgebraData p.1.castSucc * FCP.MixedType.g pairedAlgebraData p.2.castSucc))) a b *
      (if p.1 = p.2 then (0 : Matrix (Fin 16) (Fin 16) ℂ) else (1 / 2 : ℂ) • ((1 + FCP.MixedType.g pairedAlgebraData 8) *
      (FCP.MixedType.g pairedAlgebraData p.1.castSucc * FCP.MixedType.g pairedAlgebraData p.2.castSucc))) e f =
    if a ∈ S ∧ b ∈ S then 8 * ((if e = a then 1 else 0) * (if f = b then 1 else 0) - (if f = a then 1 else 0) * (if e = b then 1 else 0)) else 0 := by
  have out : ∀ (i j : Fin 8) {x y : Fin 16}, x ∈ S → y ∉ S → ent i j x y = 0 := fun i j x y hx hy => by
    obtain ⟨x', rfl⟩ := S_em hx
    exact block_int i j x' y (Nat.le_of_not_lt fun k => hy (mem_S.mpr k))
  simp only [proj_entry]
  by_cases ha : a ∈ S
  swap
  · rw [ite_eq_right fun k => ha k.1]; exact sum_eq_zero fun p _ => by rw [ite_eq_right ha, zero_mul]
  by_cases hb : b ∈ S
  swap
  · rw [ite_eq_right fun k => hb k.2]; exact sum_eq_zero fun p _ => by rw [out _ _ ha hb]; simp
  rw [ite_eq_left ⟨ha, hb⟩]
  by_cases he : e ∈ S
  swap
  · rw [ite_eq_right fun k => he (by rw [k]; exact ha), ite_eq_right (c := e = b) fun k => he (by rw [k]; exact hb), zero_mul, mul_zero, sub_zero, mul_zero]
    exact sum_eq_zero fun p _ => by rw [ite_eq_right (c := e ∈ S) he, mul_zero]
  by_cases hf : f ∈ S
  swap
  · rw [ite_eq_right (c := f = b) fun k => hf (by rw [k]; exact hb), ite_eq_right (c := f = a) fun k => hf (by rw [k]; exact ha), zero_mul, mul_zero, sub_zero, mul_zero]
    exact sum_eq_zero fun p _ => by rw [out _ _ he hf]; simp
  obtain ⟨a', rfl⟩ := S_em ha
  obtain ⟨b', rfl⟩ := S_em hb
  obtain ⟨e', rfl⟩ := S_em he
  obtain ⟨f', rfl⟩ := S_em hf
  have k := congrArg (fun z : ℤ => (z : ℂ)) (frame_int a' b' e' f')
  rw [Fintype.sum_prod_type]
  simp only [ite_eq_left ha, ite_eq_left he]
  push_cast at k
  exact k

#print axioms frame_int
#print axioms block_int
#print axioms frame
end
end FCP.GammaFrame
