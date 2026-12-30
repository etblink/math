import ChargeProjectors

/-! LOCAL CANDIDATE, not qualified. **The rank-eight group of the charge index splits into ranks two and six, at every configuration.**

The Project Lead's coefficient identity `P₁ C(x)C(x)ᵀ P₁ = (25T + 16s) P₁ + 144 U(x) P₂ U(x)ᵀ`, here as a quadratic form on the first eight labels (`factor`): the last term is a sum of two squares of linear functionals, because `4 P₂ = v₁v₁ᵀ + v₂v₂ᵀ`.
For three colours these are six functionals on `ℝ⁸`, so two orthonormal vectors are annihilated by all of them (`exists_pair`). The partition is in `RankPartition`. -/
set_option autoImplicit false

namespace FCP.RankSplit
noncomputable section
open OAI.BFSSQuantum FCP.BFSSSU2GaugeG1A Finset FCP.GroupedPairing FCP.ChargeProjectors
open FCP.BFSSP3AuxHardyG2OriginalPlaneCoefficientTrace FCP.BFSSP3AuxHardyG16FourPlaneIncidenceDiagnostic

/-! ### The integer identity. -/

/-- The first eight labels. -/
def em (a : Fin 8) : Fin 16 := Fin.castLE (by decide) a
/-- `112 ×` the coefficient of `x_k` in the four-plane sum. -/
def cc (k : Fin 9) (a b : Fin 16) : ℤ := ∑ t, c t k a b
/-- `γ^k v_m` on the first eight labels, for `k < 8`; zero for `k = 8`. -/
def u (m : Fin 2) (k : Fin 9) (a : Fin 8) : ℤ := if k = 8 then 0 else sg k (em a) * (if m = 0 then v1 else v2) (tg k (em a))

set_option maxRecDepth 100000 in
/-- **The coefficient identity**, symmetrized in the spatial labels: all `81` pairs, all `64` entries. -/
theorem factor_int : ∀ (k l : Fin 9) (a b : Fin 8), ∑ r, cc k (em a) r * cc l (em b) r + ∑ r, cc l (em a) r * cc k (em b) r =
    (if k = l ∧ a = b then (if k = 8 then 32 else 50) else 0) + 36 * ∑ m, (u m k a * u m l b + u m l a * u m k b) := by decide +kernel

/-! ### The quadratic form. -/

/-- `Σ_k x_k C_k`, entry `(a, r)`. -/
def Cx (x : Fin 9 → ℝ) (a r : Fin 16) : ℝ := ∑ k, x k * (cc k a r : ℝ)
/-- The two functionals. -/
def ell (x : Fin 9 → ℝ) (m : Fin 2) (e : Fin 8 → ℝ) : ℝ := ∑ a, e a * ∑ k, x k * (u m k a : ℝ)

/-- **The factorization as a quadratic form.** -/
theorem factor (x : Fin 9 → ℝ) (e : Fin 8 → ℝ) : ∑ r, (∑ a, e a * Cx x (em a) r) ^ 2 = (∑ k, (if k = 8 then 16 else 25) * x k ^ 2) * ∑ a, e a ^ 2 + 36 * ∑ m, ell x m e ^ 2 := by
  have sq : ∀ (F : Fin 9 → Fin 8 → ℝ), (∑ a, e a * ∑ k, x k * F k a) ^ 2 = ∑ k, ∑ l, ∑ a, ∑ b, x k * x l * (e a * e b) * (F k a * F l b) := fun F => by
    have h : ∑ a, e a * ∑ k, x k * F k a = ∑ k, ∑ a, x k * e a * F k a := by
      simp_rw [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun k _ => sum_congr rfl fun a _ => by ring
    rw [h, pow_two, sum_mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [sum_mul_sum]; exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  -- twice the form, symmetrized
  have swap : ∀ G : Fin 9 → Fin 9 → Fin 8 → Fin 8 → ℝ, ∑ k, ∑ l, ∑ a, ∑ b, x k * x l * (e a * e b) * G k l a b = 1 / 2 * ∑ k, ∑ l, ∑ a, ∑ b, x k * x l * (e a * e b) * (G k l a b + G l k a b) := fun G => by
    have h : ∑ k, ∑ l, ∑ a, ∑ b, x k * x l * (e a * e b) * G l k a b = ∑ k, ∑ l, ∑ a, ∑ b, x k * x l * (e a * e b) * G k l a b := by
      rw [sum_comm]; exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    simp_rw [mul_add, sum_add_distrib]; rw [h]; ring
  have h1 : ∑ r, (∑ a, e a * Cx x (em a) r) ^ 2 = ∑ k, ∑ l, ∑ a, ∑ b, x k * x l * (e a * e b) * ∑ r, (cc k (em a) r : ℝ) * cc l (em b) r := by
    unfold Cx
    rw [sum_congr rfl fun r _ => sq fun k a => (cc k (em a) r : ℝ)]
    rw [sum_comm]; refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun l _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun b _ => (mul_sum _ _ _).symm
  have h2 : ∑ m, ell x m e ^ 2 = ∑ k, ∑ l, ∑ a, ∑ b, x k * x l * (e a * e b) * ∑ m, (u m k a : ℝ) * u m l b := by
    unfold ell
    rw [sum_congr rfl fun m _ => sq fun k a => (u m k a : ℝ)]
    rw [sum_comm]; refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun l _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun b _ => (mul_sum _ _ _).symm
  have h3 : (∑ k, (if k = 8 then 16 else 25) * x k ^ 2) * ∑ a, e a ^ 2 = ∑ k, ∑ l, ∑ a, ∑ b, x k * x l * (e a * e b) * (if k = l ∧ a = b then (if k = (8 : Fin 9) then (16 : ℝ) else 25) else 0) := by
    rw [sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_eq_single k (fun l _ h => sum_eq_zero fun a _ => sum_eq_zero fun b _ => by rw [ite_eq_right fun h' => h h'.1.symm, mul_zero]) (fun h => absurd (mem_univ _) h), mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_eq_single a (fun b _ h => by rw [ite_eq_right fun h' => h h'.2.symm, mul_zero]) (fun h => absurd (mem_univ _) h)]; simp only [and_self, ite_true]; ring
  rw [h1, h2, h3, swap fun k l a b => ∑ r, (cc k (em a) r : ℝ) * cc l (em b) r, swap fun k l a b => ∑ m, (u m k a : ℝ) * u m l b, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  have h := congrArg (fun z : ℤ => (z : ℝ)) (factor_int k l a b)
  push_cast at h
  rw [h, sum_add_distrib]
  split_ifs <;> ring

/-! ### Two orthonormal vectors. -/

/-- Six functionals on `ℝ⁸` have two common orthonormal zeros. -/
theorem exists_pair (f : Fin 3 × Fin 2 → (Fin 8 → ℝ) →ₗ[ℝ] ℝ) : ∃ e : Fin 2 → Fin 8 → ℝ, (∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) ∧ ∀ i s, f s (e i) = 0 := by
  let L : EuclideanSpace ℝ (Fin 8) →ₗ[ℝ] (Fin 3 × Fin 2 → ℝ) := LinearMap.pi fun s => (f s).comp (WithLp.linearEquiv 2 ℝ (Fin 8 → ℝ)).toLinearMap
  have h1 := L.finrank_range_add_finrank_ker
  have h2 : Module.finrank ℝ (LinearMap.range L) ≤ 6 := (Submodule.finrank_le _).trans_eq (by simp)
  rw [finrank_euclideanSpace_fin] at h1
  let b := stdOrthonormalBasis ℝ (LinearMap.ker L)
  have h3 : 2 ≤ Module.finrank ℝ (LinearMap.ker L) := by omega
  let i' (i : Fin 2) : Fin (Module.finrank ℝ (LinearMap.ker L)) := Fin.castLE h3 i
  refine ⟨fun i => WithLp.ofLp (b (i' i) : EuclideanSpace ℝ (Fin 8)), fun i j => ?_, fun i s => ?_⟩
  · have h := orthonormal_iff_ite.mp b.orthonormal (i' i) (i' j)
    rw [Submodule.coe_inner, PiLp.inner_apply] at h
    have e : (i' i = i' j) = (i = j) := propext (Fin.castLE_injective h3).eq_iff
    simp only [e] at h
    rw [← h]; exact sum_congr rfl fun a _ => mul_comm _ _
  · exact congrFun (b (i' i)).2 s

#print axioms factor
#print axioms exists_pair
end
end FCP.RankSplit
