import MixedAlgebra

/-! LOCAL CANDIDATE, not qualified. The highest-weight equations of `(2m,1,0,0)` for the mixed-type multiplier, abstractly: any `J_ij` that act on space
components, Majoranas and gamma matrices as in the source, and any vector `f` killed by all `J_ij`.

Conventions of the source (`RotationAlgebra.x_vector`, `spin_t`): `[J_ij, X_k] = i(δ_ki X_j − δ_kj X_i)`, `[J_ij, θ_a] = (i/2) Σ_b (γ^iγ^j)_ab θ_b`.
Cartan pairs `(8,7), (6,5), (4,3), (2,1)`; axis `0` is left over. `z = e₈ + i e₇`, `w = e₆ + i e₅`. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace FCP.MixedAlgebra
noncomputable section
open Matrix Finset Complex

/-- The matrix of `J_ij` on vectors. -/
def dm (i j : Fin 9) : Matrix (Fin 9) (Fin 9) ℂ := fun l k => (if k = i ∧ l = j then I else 0) - (if k = j ∧ l = i then I else 0)

theorem dm_mulVec (i j : Fin 9) (u : Fin 9 → ℂ) (l : Fin 9) : (dm i j *ᵥ u) l = (if l = j then I * u i else 0) - (if l = i then I * u j else 0) := by
  simp only [Matrix.mulVec, dotProduct, dm, sub_mul, sum_sub_distrib, ite_and, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

theorem dm_skew (i j : Fin 9) : (dm i j)ᵀ = -dm i j := by
  ext l k; simp only [transpose_apply, Matrix.neg_apply, dm, neg_sub, and_comm]

def zv : Fin 9 → ℂ := fun k => if k = 8 then 1 else if k = 7 then I else 0
def wv : Fin 9 → ℂ := fun k => if k = 6 then 1 else if k = 5 then I else 0

/-- The highest-weight equations of `(a,b,0,0)`: two weights, all raising operators of the first two planes, and the whole algebra of the other five axes. -/
def HW2 {V : Type*} [AddCommGroup V] [Module ℂ V] (J : Fin 9 → Fin 9 → Module.End ℂ V) (a b : ℂ) (v : V) : Prop :=
  J 8 7 v = a • v ∧ J 6 5 v = b • v ∧ (∀ k, k ≠ 8 → k ≠ 7 → J 8 k v = (-I) • J 7 k v) ∧ (∀ k, k ≠ 8 → k ≠ 7 → k ≠ 6 → k ≠ 5 → J 6 k v = (-I) • J 5 k v) ∧
    ∀ i j, i ≠ 8 → i ≠ 7 → i ≠ 6 → i ≠ 5 → j ≠ 8 → j ≠ 7 → j ≠ 6 → j ≠ 5 → J i j v = 0

theorem z87 : dm 8 7 *ᵥ zv = (1 : ℂ) • zv := by
  ext l; rw [dm_mulVec]; fin_cases l <;> simp [zv]
theorem w87 : dm 8 7 *ᵥ wv = (0 : ℂ) • wv + (0 : ℂ) • zv := by
  ext l; rw [dm_mulVec]; fin_cases l <;> simp [zv, wv]
theorem z65 : dm 6 5 *ᵥ zv = (0 : ℂ) • zv := by
  ext l; rw [dm_mulVec]; fin_cases l <;> simp [zv]
theorem w65 : dm 6 5 *ᵥ wv = (1 : ℂ) • wv + (0 : ℂ) • zv := by
  ext l; rw [dm_mulVec]; fin_cases l <;> simp [zv, wv]
theorem zup1 {k : Fin 9} (h8 : k ≠ 8) (h7 : k ≠ 7) : (dm 8 k + I • dm 7 k) *ᵥ zv = (0 : ℂ) • zv := by
  ext l; rw [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, dm_mulVec, dm_mulVec]
  revert h8 h7; fin_cases k <;> fin_cases l <;> simp [zv]
theorem wup1 {k : Fin 9} (h8 : k ≠ 8) (h7 : k ≠ 7) : (dm 8 k + I • dm 7 k) *ᵥ wv = (0 : ℂ) • wv + (-I * wv k) • zv := by
  ext l; rw [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, dm_mulVec, dm_mulVec]
  revert h8 h7; fin_cases k <;> fin_cases l <;> simp [zv, wv]
theorem zup2 {k : Fin 9} (h8 : k ≠ 8) (h7 : k ≠ 7) : (dm 6 k + I • dm 5 k) *ᵥ zv = (0 : ℂ) • zv := by
  ext l; rw [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, dm_mulVec, dm_mulVec]
  revert h8 h7; fin_cases k <;> fin_cases l <;> simp [zv]
theorem wup2 {k : Fin 9} (h6 : k ≠ 6) (h5 : k ≠ 5) : (dm 6 k + I • dm 5 k) *ᵥ wv = (0 : ℂ) • wv + (0 : ℂ) • zv := by
  ext l; rw [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, dm_mulVec, dm_mulVec]
  revert h6 h5; fin_cases k <;> fin_cases l <;> simp [zv, wv]
theorem zfar {i j : Fin 9} (i8 : i ≠ 8) (i7 : i ≠ 7) (j8 : j ≠ 8) (j7 : j ≠ 7) : dm i j *ᵥ zv = (0 : ℂ) • zv := by
  ext l; rw [dm_mulVec]; simp [zv, i8, i7, j8, j7]
theorem wfar {i j : Fin 9} (i6 : i ≠ 6) (i5 : i ≠ 5) (j6 : j ≠ 6) (j5 : j ≠ 5) : dm i j *ᵥ wv = (0 : ℂ) • wv + (0 : ℂ) • zv := by
  ext l; rw [dm_mulVec]; simp [zv, wv, i6, i5, j6, j5]

variable {κ n V : Type*} [Fintype κ] [Fintype n] [DecidableEq n] [AddCommGroup V] [Module ℂ V]
variable {g : Fin 9 → Matrix n n ℂ} {X : Fin 9 → κ → Module.End ℂ V} {θ : n → κ → Module.End ℂ V} {J : Fin 9 → Fin 9 → Module.End ℂ V} {σ : Fin 9 → Fin 9 → Matrix n n ℂ}

/-- An eigenvector equation from the infinitesimal law. -/
theorem Der.eigen {T : Module.End ℂ V} {D : Matrix (Fin 9) (Fin 9) ℂ} {s : Matrix n n ℂ} (h : Der g X θ T D s) {z w : Fin 9 → ℂ} {a μ ν : ℂ} (hz : D *ᵥ z = a • z) (hw : D *ᵥ w = μ • w + ν • z)
    (N : ℕ) {f : V} (hf : T f = 0) : T (mixed g X (slash g X θ) N z w f) = ((2 * N + 2) * a + μ) • mixed g X (slash g X θ) N z w f := by
  have e := congrArg (fun A : Module.End ℂ V => A f) (h.mixed_law hz hw N)
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, hf, map_zero, zero_add] at e
  exact e

/-- **`mixed (m-1) z w f` has the highest-weight equations of `(2m,1,0,0)`**, `N = m - 1`. -/
theorem mixed_hw2 (hJ : ∀ i j, i ≠ j → Der g X θ (J i j) (dm i j) (σ i j)) (hd : ∀ i, J i i = 0) {f : V} (hf : ∀ i j, J i j f = 0) (N : ℕ) :
    HW2 J (2 * (N + 1 : ℕ)) 1 (mixed g X (slash g X θ) N zv wv f) := by
  have up : ∀ {p q k : Fin 9}, p ≠ k → q ≠ k → Der g X θ (J p k + I • J q k) (dm p k + I • dm q k) (σ p k + I • σ q k) := fun h1 h2 => (hJ _ _ h1).add ((hJ _ _ h2).smul I)
  have z0 : ∀ p q k, (J p k + I • J q k) f = 0 := fun p q k => by rw [LinearMap.add_apply, LinearMap.smul_apply, hf, hf, smul_zero, add_zero]
  refine ⟨?_, ?_, fun k h8 h7 => ?_, fun k h8 h7 h6 h5 => ?_, fun i j i8 i7 i6 i5 j8 j7 j6 j5 => ?_⟩
  · rw [(hJ 8 7 (by decide)).eigen z87 w87 N (hf _ _)]; congr 1; push_cast; ring
  · rw [(hJ 6 5 (by decide)).eigen z65 w65 N (hf _ _)]; congr 1; ring
  · have e := (up (Ne.symm h8) (Ne.symm h7)).eigen (zup1 h8 h7) (wup1 h8 h7) N (z0 8 7 k)
    rw [mul_zero, zero_add, zero_smul, LinearMap.add_apply, LinearMap.smul_apply] at e
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left e
  · have e := (up (Ne.symm h6) (Ne.symm h5)).eigen (zup2 h8 h7) (wup2 h6 h5) N (z0 6 5 k)
    rw [mul_zero, zero_add, zero_smul, LinearMap.add_apply, LinearMap.smul_apply] at e
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left e
  · by_cases hij : i = j
    · rw [hij, hd, LinearMap.zero_apply]
    · rw [(hJ i j hij).eigen (zfar i8 i7 j8 j7) (wfar i6 i5 j6 j5) N (hf _ _), mul_zero, zero_add, zero_smul]

#print axioms mixed_hw2
end
end FCP.MixedAlgebra
