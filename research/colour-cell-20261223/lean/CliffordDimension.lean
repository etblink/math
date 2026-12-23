import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! LOCAL CANDIDATE, not qualified. A finite-dimensional complex space carrying `2k` pairwise anticommuting
operators, each squaring to the same nonzero scalar, has dimension divisible by `2 ^ k`.
Elementary: `P = T₀T₁` satisfies `P² = -c²`, `T₀` exchanges its two eigenspaces, the other operators preserve them. -/
set_option autoImplicit false

namespace FCP.CliffordDimension
universe u

theorem two_mul_finrank {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (P S : V →ₗ[ℂ] V) (z c : ℂ) (hz : z ≠ 0) (hc : c ≠ 0) (hP : ∀ v, P (P v) = (z * z) • v)
    (hS : ∀ v, S (S v) = c • v) (hPS : ∀ v, P (S v) = -S (P v)) :
    Module.finrank ℂ V = 2 * Module.finrank ℂ (LinearMap.ker (P - z • LinearMap.id)) := by
  set W := LinearMap.ker (P - z • LinearMap.id) with hW
  set W' := LinearMap.ker (P + z • LinearMap.id) with hW'
  have mW : ∀ v, v ∈ W ↔ P v = z • v := fun v => by
    rw [hW, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  have mW' : ∀ v, v ∈ W' ↔ P v = -(z • v) := fun v => by
    rw [hW', LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]
  have hinj : Function.Injective S := fun v w h => by
    have := congrArg S h
    rw [hS, hS] at this
    exact smul_right_injective V hc this
  have h2z : (2 * z) ≠ 0 := mul_ne_zero two_ne_zero hz
  have hcompl : IsCompl W W' := by
    refine ⟨Submodule.disjoint_def.mpr fun v h1 h2 => ?_, codisjoint_iff.mpr (eq_top_iff.mpr fun v _ => ?_)⟩
    · have h3 := ((mW v).mp h1).symm.trans ((mW' v).mp h2)
      have h4 : (2 * z) • v = 0 := by
        calc (2 * z) • v = z • v + z • v := by module
          _ = 0 := by nth_rewrite 1 [h3]; module
      exact (smul_eq_zero.mp h4).resolve_left h2z
    · refine Submodule.mem_sup.mpr ⟨(2 * z)⁻¹ • (P v + z • v), ?_, -((2 * z)⁻¹ • (P v - z • v)), ?_, ?_⟩
      · rw [mW, map_smul, map_add, map_smul, hP]; module
      · rw [mW', map_neg, map_smul, map_sub, map_smul, hP]; module
      · calc _ = ((2 * z)⁻¹ * (2 * z)) • v := by module
          _ = v := by rw [inv_mul_cancel₀ h2z, one_smul]
  have h1 : ∀ v ∈ W, S v ∈ W' := fun v hv => by
    rw [mW', hPS, (mW v).mp hv, map_smul]
  have h2 : ∀ v ∈ W', S v ∈ W := fun v hv => by
    rw [mW, hPS, (mW' v).mp hv, map_neg, map_smul, neg_neg]
  have e1 : Module.finrank ℂ W ≤ Module.finrank ℂ W' :=
    LinearMap.finrank_le_finrank_of_injective (f := S.restrict h1)
      fun v w h => Subtype.ext (hinj (congrArg Subtype.val h))
  have e2 : Module.finrank ℂ W' ≤ Module.finrank ℂ W :=
    LinearMap.finrank_le_finrank_of_injective (f := S.restrict h2)
      fun v w h => Subtype.ext (hinj (congrArg Subtype.val h))
  have e3 := Submodule.finrank_add_eq_of_isCompl hcompl
  omega

theorem clifford_dvd (k : ℕ) : ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : ℕ → V →ₗ[ℂ] V) (c : ℂ), c ≠ 0 →
    (∀ i < 2 * k, ∀ v, T i (T i v) = c • v) →
    (∀ i < 2 * k, ∀ j < 2 * k, i ≠ j → ∀ v, T i (T j v) = -T j (T i v)) →
    2 ^ k ∣ Module.finrank ℂ V := by
  induction k with
  | zero => intro V _ _ _ T c _ _ _; simp
  | succ k ih =>
    intro V _ _ _ T c hc hsq hanti
    have h01 : ∀ v, T 0 (T 1 v) = -T 1 (T 0 v) := hanti 0 (by omega) 1 (by omega) (by omega)
    have h10 : ∀ v, T 1 (T 0 v) = -T 0 (T 1 v) := hanti 1 (by omega) 0 (by omega) (by omega)
    have h0 : ∀ v, T 0 (T 0 v) = c • v := hsq 0 (by omega)
    have h1 : ∀ v, T 1 (T 1 v) = c • v := hsq 1 (by omega)
    set z : ℂ := Complex.I * c with hz
    have hz0 : z ≠ 0 := mul_ne_zero Complex.I_ne_zero hc
    have hzz : z * z = -(c * c) := by
      rw [hz]; linear_combination (c * c) * Complex.I_mul_I
    let P : V →ₗ[ℂ] V := T 0 ∘ₗ T 1
    have hP : ∀ v, P v = T 0 (T 1 v) := fun _ => rfl
    have hPP : ∀ v, P (P v) = (z * z) • v := fun v => by
      rw [hP, hP, h10, h1, map_neg, map_smul, map_smul, h0, hzz]; module
    have hPS : ∀ v, P (T 0 v) = -T 0 (P v) := fun v => by
      rw [hP, hP, h10, map_neg]
    have hPj : ∀ i < 2 * k, ∀ v, P (T (i + 2) v) = T (i + 2) (P v) := fun i hi v => by
      rw [hP, hP, hanti 1 (by omega) (i + 2) (by omega) (by omega), map_neg,
        hanti 0 (by omega) (i + 2) (by omega) (by omega), neg_neg]
    set W := LinearMap.ker (P - z • LinearMap.id) with hW
    have mW : ∀ v, v ∈ W ↔ P v = z • v := fun v => by
      rw [hW, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    let T' : ℕ → W →ₗ[ℂ] W := fun i =>
      if h : i < 2 * k then (T (i + 2)).restrict (fun v hv => by
        rw [mW, hPj i h, (mW v).mp hv, map_smul]) else 0
    have hT' : ∀ i < 2 * k, ∀ v : W, ((T' i v : W) : V) = T (i + 2) v := fun i hi v => by
      simp only [T', dite_eq_left hi]; rfl
    have hd := ih W T' c hc
      (fun i hi v => Subtype.ext (by rw [hT' i hi, hT' i hi, hsq (i + 2) (by omega)]; rfl))
      (fun i hi j hj hij v => Subtype.ext (by
        rw [hT' i hi, hT' j hj, hanti (i + 2) (by omega) (j + 2) (by omega) (by omega), Submodule.coe_neg,
          hT' j hj, hT' i hi]))
    rw [two_mul_finrank P (T 0) z c hz0 hc hPP h0 hPS, pow_succ, mul_comm]
    exact Nat.mul_dvd_mul_left 2 hd

#print axioms two_mul_finrank
#print axioms clifford_dvd

end FCP.CliffordDimension
