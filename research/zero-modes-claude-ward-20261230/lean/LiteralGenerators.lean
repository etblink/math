import FieldForms
import FieldPowers
import FrozenSource
import BFSSFixed52NativeClifford
import diagnostics.BFSSFixed52GlobalAudit
import diagnostics.Fixed52ExchangeChunks.NativeBinding

/-! LOCAL CANDIDATE, not qualified. The CAR layer for the literal fermions, and the normalization of the original generators.

`th (α,a) = M.theta α a` for `M = pairedAlgebraData`. In the conventions of `CasimirAlgebra`:
* `K_literal`: the literal contraction `originalTrialK M a i` is `K (i,a)`, factor `1`;
* `plane_literal`: the original star-plane generator is `planeK M i = -(i/4) S_{i8}`, `i ≠ 8`;
* `colour_literal`: the original colour generator `sourceFiberFermionColorGenerator M c = -(i/√2) C_c`;
* `seed_S`, `seed_C`: all 36 rotation and 3 colour generators kill the literal seed. The donors give the
  eight planes `(i,8)` and the colours `1, 2`; brackets give the rest. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 4096

namespace FCP.LiteralGenerators
noncomputable section
open Finset OAI.BFSSQuantum FCP.CarBilinear FCP.ColourSpin FCP.CasimirAlgebra FCP.GramAction

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed

/-! ### Evaluation on vectors, for any space -/
section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Bounded operators as linear maps. -/
def lin (T : Idx → V →L[ℂ] V) (x : Idx) : Module.End ℂ V := (T x : V →ₗ[ℂ] V)

theorem D_lin (T : Idx → V →L[ℂ] V) (A : Matrix Idx Idx ℂ) (w : V) : D (lin T) A w = ∑ x, ∑ y, A x y • T x (T y w) := by
  unfold D; simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply]; rfl

theorem car_lin {T : Idx → V →L[ℂ] V} (h : ∀ x y w, T x (T y w) + T y (T x w) = if x = y then w else 0) (x y : Idx) :
    lin T x * lin T y + lin T y * lin T x = if x = y then 1 else 0 := by
  refine LinearMap.ext fun w => ?_
  refine (h x y w).trans ?_
  split_ifs <;> rfl

theorem sym_lin {T : Idx → V →L[ℂ] V} (h : ∀ x, ContinuousLinearMap.adjoint (T x) = T x) (x : Idx) : Sym (lin T x) := fun a b => by
  change inner ℂ (T x a) b = inner ℂ a (T x b)
  conv_rhs => rw [← h x]
  rw [ContinuousLinearMap.adjoint_inner_right]

/-! Vector forms. Literal statements use only these, so that no algebra instance is computed on the
`2²⁴`-dimensional carrier. -/
def Kv (T : Idx → V →L[ℂ] V) (p : Fin 9 × Fin 3) (w : V) : V := K (lin T) p w
def Sv (T : Idx → V →L[ℂ] V) (i j : Fin 9) (w : V) : V := S (lin T) i j w
def Cv (T : Idx → V →L[ℂ] V) (a : Fin 3) (w : V) : V := C (lin T) a w
def Dv (T : Idx → V →L[ℂ] V) (A : Matrix Idx Idx ℂ) (w : V) : V := ∑ x, ∑ y, A x y • T x (T y w)

theorem Kv_eq (T : Idx → V →L[ℂ] V) (p) (w : V) : Kv T p w = Complex.I • Dv T (Mk p) w := by
  unfold Kv K X; rw [LinearMap.smul_apply, D_lin]; rfl
theorem Sv_eq (T : Idx → V →L[ℂ] V) {i j : Fin 9} (h : i ≠ j) (w : V) : Sv T i j w = Complex.I • Dv T (Ms i j) w := by
  unfold Sv S X; rw [ite_eq_right h, LinearMap.smul_apply, D_lin]; rfl
theorem Cv_eq (T : Idx → V →L[ℂ] V) (a) (w : V) : Cv T a w = Complex.I • Dv T (Mc a) w := by
  unfold Cv C X; rw [LinearMap.smul_apply, D_lin]; rfl

/-- Normalized self-adjoint Majorana operators. -/
structure Maj (T : Idx → V →L[ℂ] V) : Prop where
  car : ∀ x y w, T x (T y w) + T y (T x w) = if x = y then w else 0
  adj : ∀ x, ContinuousLinearMap.adjoint (T x) = T x

/-- The other rotations from the eight planes `(i,8)`. -/
theorem all_S {θ : Idx → Module.End ℂ V} (car : ∀ x y, θ x * θ y + θ y * θ x = if x = y then 1 else 0) {v : V}
    (h : ∀ i, i ≠ 8 → S θ i 8 v = 0) (i j : Fin 9) : S θ i j v = 0 := by
  by_cases hij : i = j
  · unfold S; rw [ite_eq_left hij]; rfl
  by_cases hj : j = 8
  · subst hj; exact h i hij
  have anti {i j : Fin 9} (hij : i ≠ j) : S θ j i = -S θ i j := by
    unfold S; rw [ite_eq_right hij, ite_eq_right hij.symm]
    have : Ms j i = (-1 : ℂ) • Ms i j := by unfold Ms; rw [G_anti hij.symm]; ext x y; simp [Matrix.kroneckerMap_apply]
    rw [this, X_smul, neg_one_smul]
  by_cases hi : i = 8
  · subst hi; rw [anti hj, LinearMap.neg_apply, h j hj, neg_zero]
  have b := X_bracket car (Ms_skew hi) (Ms_skew hj)
  have m : Ms i 8 * Ms j 8 - Ms j 8 * Ms i 8 = (-2 : ℂ) • Ms i j := by
    unfold Ms
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have e (i j : Fin 9) (hj : j ≠ 8) : G i * G 8 * (G j * G 8) = -(G i * G j) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (G 8), G_conj, ite_eq_right (Ne.symm hj), neg_one_smul, Matrix.mul_neg]
    rw [e i j hj, e j i hi, G_anti (Ne.symm hij)]
    ext x y; simp [Matrix.kroneckerMap_apply]; ring
  have s (k : Fin 9) (hk : k ≠ 8) : X θ (Ms k 8) v = 0 := by have := h k hk; unfold S at this; rwa [ite_eq_right hk] at this
  have b' := LinearMap.congr_fun b v
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, s i hi, s j hj, map_zero, map_zero, sub_zero, m, X_smul, smul_smul, LinearMap.smul_apply] at b'
  have c : (2 * Complex.I * -2 : ℂ) ≠ 0 := by simp
  unfold S; rw [ite_eq_right hij]
  exact (smul_eq_zero.mp b'.symm).resolve_left c

theorem E12 : E 1 * E 2 - E 2 * E 1 = -E 0 := by
  have h : ∀ x y, (∑ r, eps 1 x r * eps 2 r y) - (∑ r, eps 2 x r * eps 1 r y) = -eps 0 x y := by decide
  ext x y
  rw [Matrix.sub_apply, E_mul_apply, E_mul_apply, ← Int.cast_sub, h, Matrix.neg_apply]
  push_cast; rfl

open scoped Kronecker in
theorem one_kron (F F' : Matrix (Fin 3) (Fin 3) ℂ) : (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ F - (1 : Matrix (Fin 16) (Fin 16) ℂ) ⊗ₖ F' = 1 ⊗ₖ (F - F') := by
  ext x y; simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, mul_sub]

theorem all_C {θ : Idx → Module.End ℂ V} (car : ∀ x y, θ x * θ y + θ y * θ x = if x = y then 1 else 0) {v : V}
    (h : ∀ a, a ≠ 0 → C θ a v = 0) (a : Fin 3) : C θ a v = 0 := by
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have b := X_bracket car (Mc_skew 1) (Mc_skew 2)
  have m : Mc 1 * Mc 2 - Mc 2 * Mc 1 = (-1 : ℂ) • Mc 0 := by
    unfold Mc
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    exact (one_kron _ _).trans (by rw [E12, neg_one_smul]; ext x y; simp only [Matrix.kroneckerMap_apply, Matrix.neg_apply, mul_neg])
  have b' := LinearMap.congr_fun b v
  have h1' : X θ (Mc 1) v = 0 := h1
  have h2' : X θ (Mc 2) v = 0 := h2
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, h1', h2', map_zero, map_zero, sub_zero, m, X_smul, smul_smul, LinearMap.smul_apply] at b'
  have h0 : X θ (Mc 0) v = 0 := (smul_eq_zero.mp b'.symm).resolve_left (by simp)
  have t : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases t a with e | e | e
  · rw [e]; exact h0
  · rw [e]; exact h1
  · rw [e]; exact h2
theorem Sv_all {T : Idx → V →L[ℂ] V} (hT : Maj T) {v : V} (h : ∀ i, i ≠ 8 → Sv T i 8 v = 0) (i j : Fin 9) : Sv T i j v = 0 :=
  all_S (car_lin hT.car) h i j
theorem Cv_all {T : Idx → V →L[ℂ] V} (hT : Maj T) {v : V} (h : ∀ a, a ≠ 0 → Cv T a v = 0) (a : Fin 3) : Cv T a v = 0 :=
  all_C (car_lin hT.car) h a
end Generic

/-! ### The literal fermions -/

/-- The 48 literal Majorana operators. -/
def th : Idx → Fermion 2 →L[ℂ] Fermion 2 := fun x => (M).theta x.1 x.2

theorem maj₀ : Maj th where
  car x y w := by
    refine (FCP.BFSSFixed52NativeClifford.car_apply M x.1 y.1 x.2 y.2 w).trans ?_
    simp only [Prod.ext_iff]
  adj x := (M).theta_selfAdjoint x.1 x.2

/-- **The literal contraction is `K`.** -/
theorem K_literal (a : Fin 3) (i : Fin 9) (w : Fermion 2) : FCP.BFSSFixed52.originalTrialK M a i w = Kv th (i, a) w := by
  rw [FCP.FieldPowers.K_apply]
  rw [Kv_eq]; unfold Dv
  rw [smul_sum]
  simp only [Fintype.sum_prod_type, smul_sum, smul_smul]
  have r : ∀ f : Fin 3 → Fin 3 → Fin 16 → Fin 16 → Fermion 2, ∑ b, ∑ c, ∑ α, ∑ β, f b c α β = ∑ α, ∑ b, ∑ β, ∑ c, f b c α β := fun f => by
    have h1 : ∀ b, ∑ c, ∑ α, ∑ β, f b c α β = ∑ α, ∑ β, ∑ c, f b c α β := fun b => by
      rw [sum_comm]; exact sum_congr rfl fun α _ => sum_comm
    rw [sum_congr rfl fun b _ => h1 b, sum_comm]
  rw [r]
  refine sum_congr rfl fun α _ => sum_congr rfl fun b _ => sum_congr rfl fun β _ => sum_congr rfl fun c _ => ?_
  refine congrArg₂ (· • ·) ?_ rfl
  change (FCP.BFSSSU2.epsilon3 a b c : ℂ) * ((M).gamma i α β : ℂ) * Complex.I = Complex.I * (G i α β * E a b c)
  rw [eps_literal, eps_gamma]; unfold E; push_cast; ring

/-- **The original star-plane generator**, `i ≠ 8`. -/
theorem plane_literal {i : Fin 9} (h : i ≠ 8) (w : Fermion 2) :
    FCP.BFSSP3AuxHardyG18G.planeK M i w = (-Complex.I / 4) • Sv th i 8 w := by
  have e : (-Complex.I / 4) • Sv th i 8 w = (1 / 4 : ℂ) • Dv th (Ms i 8) w := by
    rw [Sv_eq th h, smul_smul]; refine congrArg (· • _) ?_; linear_combination (-1 / 4) * Complex.I_mul_I
  rw [e]; unfold Dv
  unfold FCP.BFSSP3AuxHardyG18G.planeK FCP.BFSSP3M4LB1SOriginalSource48SkewMatrixFockBivector.originalSource48BivectorK
  have g (x : Idx) (u : Fermion 2) : FCP.BFSSSource48NormalizedFockGamma.sourceNormalizedGamma (FCP.BFSSSU2GaugeG1A.pairedLabelEquiv x) u = ((Real.sqrt 2 : ℝ) : ℂ) • th x u := rfl
  rw [← Equiv.sum_comp FCP.BFSSSU2GaugeG1A.pairedLabelEquiv, _root_.sum_apply, smul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp FCP.BFSSSU2GaugeG1A.pairedLabelEquiv, _root_.sum_apply, smul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [_root_.smul_apply, mul_apply_eq_comp, g, g, map_smul, smul_smul, ← Complex.coe_smul, smul_smul, smul_smul]
  refine congrArg₂ (· • ·) ?_ rfl
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [h2]
  obtain ⟨α, a⟩ := x; obtain ⟨β, b⟩ := y
  have pe : FCP.BFSSP3AuxHardyG18G.planeMatrix M i (FCP.BFSSSU2GaugeG1A.pairedLabelEquiv (α, a)) (FCP.BFSSSU2GaugeG1A.pairedLabelEquiv (β, b)) =
      if a = b then (M).sourceSpinPlaneGenerator i 8 α β else 0 := FCP.BFSSP3AuxHardyG18G.planeMatrix_paired_entry M i α β a b
  rw [pe]
  have gg : (((M).sourceSpinPlaneGenerator i 8 α β : ℝ) : ℂ) = (1 / 2 : ℂ) * (G i * G 8) α β := by
    have r (i j : Fin 9) : (((M).gamma i * (M).gamma j) α β : ℝ) = ((FCP.ChargeProjectors.e2 i j α β : ℤ) : ℝ) := FCP.ChargeProjectors.γ_two i j α β
    unfold AlgebraData.sourceSpinPlaneGenerator AlgebraData.gammaTwo
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    rw [r, r]
    have a8 := congrFun (congrFun (G_anti (Ne.symm h)) α) β
    rw [Matrix.neg_apply, G_two, G_two] at a8
    rw [G_two]; push_cast; rw [a8]; ring
  unfold Ms
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hab : a = b
  · rw [ite_eq_left hab, ite_eq_left hab]
    rw [Complex.ofReal_div, gg]; push_cast; ring
  · rw [ite_eq_right hab, ite_eq_right hab]; simp

/-- **The original colour generator.** -/
theorem colour_literal (c : Fin 3) (w : Fermion 2) :
    FCP.BFSSSU2PhysicalDomainL6G6K.sourceFiberFermionColorGenerator M c w = (-Complex.I / (Real.sqrt 2 : ℝ)) • Cv th c w := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := fun e => by rw [e, zero_mul] at h2; exact two_ne_zero h2.symm
  have e : (-Complex.I / (Real.sqrt 2 : ℝ)) • Cv th c w = (((Real.sqrt 2 : ℝ) : ℂ) / 2) • Dv th (Mc c) w := by
    rw [Cv_eq, smul_smul]; refine congrArg (· • _) ?_
    field_simp; linear_combination (-2) * Complex.I_mul_I - h2
  rw [e]; unfold Dv
  unfold FCP.BFSSSU2PhysicalDomainL6G6K.sourceFiberFermionColorGenerator FCP.BFSSSU2PhysicalDomainL6G6K.sourceFiberFermionColorCurrent
    FCP.BFSSSU2PhysicalDomainL6G6K.sourceFiberFermionColorTerm
  rw [_root_.smul_apply, _root_.smul_apply, smul_smul, _root_.sum_apply, Fintype.sum_prod_type]
  rw [show Complex.I * (-Complex.I / 2) = 1 / 2 by linear_combination (-1 / 2) * Complex.I_mul_I, smul_sum, smul_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [_root_.sum_apply, smul_sum, smul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [_root_.sum_apply, Fintype.sum_prod_type, sum_eq_single α (fun β _ hb => sum_eq_zero fun b _ => by
    unfold Mc; rw [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_eq_right (Ne.symm hb), zero_mul, zero_smul]) (fun h => absurd (mem_univ _) h), smul_sum, smul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [_root_.smul_apply, mul_apply_eq_comp, smul_smul, smul_smul]
  refine congrArg₂ (· • ·) ?_ rfl
  rw [FCP.FrozenSource.paired_structureConstant, eps_literal]
  unfold Mc
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_eq_left rfl]
  unfold E
  have cy : ∀ a b c, eps a b c = eps c a b := by decide
  rw [cy a b c]; push_cast; ring

theorem seed_S (i j : Fin 9) : Sv th i j s₀ = 0 := by
  refine Sv_all maj₀ (fun i hi => ?_) i j
  have h := FCP.BFSSFixed52Independent.original_fixed52_nonzero_annihilation.2 i hi
  rw [plane_literal hi] at h
  exact (smul_eq_zero.mp h).resolve_left (by simp)

theorem scaled {T : Fermion 2 →L[ℂ] Fermion 2} (h : T FCP.BFSSFixed52NativeBinding.frozenFiber = 0) : T s₀ = 0 := by
  rw [FCP.BFSSFixed52SeedKBinding.originalSeed_eq_scaled_frozen, ← Complex.coe_smul, map_smul, h, smul_zero]

theorem colour_kills (c : Fin 3) (v : Fermion 2) (h : FCP.BFSSSU2PhysicalDomainL6G6K.sourceFiberFermionColorGenerator M c v = 0) : Cv th c v = 0 := by
  rw [colour_literal] at h
  refine (smul_eq_zero.mp h).resolve_left ?_
  simp

theorem seed_C1 : Cv th 1 s₀ = 0 := colour_kills 1 _ (scaled FCP.BFSSFixed52NativeBinding.frozenFiber_two_generators_zero.2)
theorem seed_C2 : Cv th 2 s₀ = 0 := colour_kills 2 _ (scaled FCP.BFSSFixed52NativeBinding.frozenFiber_two_generators_zero.1)

theorem two_colours : ∀ a : Fin 3, a ≠ 0 → a = 1 ∨ a = 2 := by decide

theorem seed_C' (a : Fin 3) (h : a ≠ 0) : Cv th a s₀ = 0 :=
  (two_colours a h).elim (fun e => e.symm ▸ seed_C1) (fun e => e.symm ▸ seed_C2)

theorem seed_C (a : Fin 3) : Cv th a s₀ = 0 := Cv_all maj₀ seed_C' a

#print axioms K_literal
#print axioms plane_literal
#print axioms colour_literal
#print axioms seed_S
#print axioms seed_C

end
end FCP.LiteralGenerators
