import FiveCharges
import FiniteCore

/-! LOCAL CANDIDATE, not qualified. When is a product of five charges nonzero?

Let `G` be multiplication by `|x|²`. `[Q_α, G]` is multiplication by a fermion operator that depends on `x` (`exists_symbol`). If a product of five charges killed `G^k φ`
for all `k`, its fifth commutator with `G`, that is the product of these five operators, would kill `φ` at every point (`commutators`). At `x = r e_(8,0)` the operators are
the original fermions of colour `0`, up to factors. So it is enough that five fermion operators do not kill one vector. -/
set_option autoImplicit false

namespace FCP.ChargeSymbol
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.FiveCharges

section Abstract
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `F ↦ F G - G F`. -/
def ad (G : Module.End ℂ V) : Module.End ℂ V →ₗ[ℂ] Module.End ℂ V where
  toFun F := F * G - G * F
  map_add' F F' := by rw [add_mul, mul_add]; abel
  map_smul' c F := by rw [smul_mul_assoc, mul_smul_comm, smul_sub]; rfl

theorem ad_mul (G F F' : Module.End ℂ V) : ad G (F * F') = ad G F * F' + F * ad G F' := by
  change F * F' * G - G * (F * F') = (F * G - G * F) * F' + F * (F' * G - G * F')
  noncomm_ring

/-- Iterated commutator of a product whose first factor has a central commutator. -/
theorem ad_step {G E C : Module.End ℂ V} (h1 : ad G E = C) (h2 : ad G C = 0) (F : Module.End ℂ V) (k : ℕ) :
    (ad G)^[k + 1] (E * F) = E * (ad G)^[k + 1] F + ((k + 1 : ℕ) : ℂ) • (C * (ad G)^[k] F) := by
  induction k with
  | zero => simp only [Function.iterate_one, Function.iterate_zero, id, zero_add, Nat.cast_one, one_smul]; rw [ad_mul, h1, add_comm]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_add, map_smul, ad_mul, ad_mul, h1, h2, zero_mul, zero_add, ← Function.iterate_succ_apply' (ad G) (k + 1) F,
      ← Function.iterate_succ_apply' (ad G) k F]
    push_cast; module

/-- Products over a list. -/
theorem ad_prod (G : Module.End ℂ V) (E C : Fin 5 → Module.End ℂ V) (h1 : ∀ m, ad G (E m) = C m) (h2 : ∀ m, ad G (C m) = 0) (L : List (Fin 5)) :
    (ad G)^[L.length] (L.map E).prod = ((L.length.factorial : ℕ) : ℂ) • (L.map C).prod ∧ (ad G)^[L.length + 1] (L.map E).prod = 0 := by
  induction L with
  | nil =>
    refine ⟨by simp, ?_⟩
    change (1 : Module.End ℂ V) * G - G * 1 = 0
    rw [one_mul, mul_one, sub_self]
  | cons m L ih =>
    obtain ⟨h3, h4⟩ := ih
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    constructor
    · rw [ad_step (h1 m) (h2 m), h4, h3, mul_zero, zero_add, mul_smul_comm, smul_smul, Nat.factorial_succ, Nat.cast_mul]
    · rw [ad_step (h1 m) (h2 m), Function.iterate_succ_apply', h4, map_zero, mul_zero, mul_zero, smul_zero, add_zero]

theorem ad_kills {G F : Module.End ℂ V} {v : V} (h : ∀ k : ℕ, F ((G ^ k) v) = 0) (n : ℕ) : ∀ k : ℕ, ((ad G)^[n] F) ((G ^ k) v) = 0 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro k
    rw [Function.iterate_succ_apply']
    change ((ad G)^[n] F) (G ((G ^ k) v)) - G (((ad G)^[n] F) ((G ^ k) v)) = 0
    rw [ih k, map_zero, sub_zero]
    have h1 := ih (k + 1)
    rwa [pow_succ', Module.End.mul_apply] at h1

/-- **From products of charges to products of symbols.** -/
theorem commutators {G : Module.End ℂ V} {E C : Fin 5 → Module.End ℂ V} (h1 : ∀ m, ad G (E m) = C m) (h2 : ∀ m, ad G (C m) = 0) {v : V}
    (h : ∀ k : ℕ, E 0 (E 1 (E 2 (E 3 (E 4 ((G ^ k) v))))) = 0) : C 0 (C 1 (C 2 (C 3 (C 4 v)))) = 0 := by
  have h3 := (ad_prod G E C h1 h2 [0, 1, 2, 3, 4]).1
  have h4 := ad_kills (G := G) (F := ([0, 1, 2, 3, 4].map E).prod) (v := v) (fun k => by
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Module.End.mul_apply] using h k) 5 0
  rw [pow_zero, Module.End.one_apply] at h4
  have h6 := LinearMap.congr_fun h3 v
  have h7 : ((([0, 1, 2, 3, 4] : List (Fin 5)).length.factorial : ℕ) : ℂ) • (([0, 1, 2, 3, 4].map C).prod v) = 0 := h6.symm.trans h4
  have h5 := (smul_eq_zero.mp h7).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Module.End.mul_apply] using h5
end Abstract

section Concrete

theorem sq_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : Boson 2 => ‖x‖ ^ 2 := contDiff_norm_sq ℝ

theorem sq_gradient (x : Boson 2) : cutoffGradient (fun x : Boson 2 => ‖x‖ ^ 2) x = (2 : ℝ) • x := by
  refine PiLp.ext fun p => ?_
  change fderiv ℝ (fun x : Boson 2 => ‖x‖ ^ 2) x (EuclideanSpace.single p 1) = 2 * x p
  have h := (hasStrictFDerivAt_norm_sq (F := Boson 2) x).hasFDerivAt.fderiv
  rw [h]
  change 2 • inner ℝ x (EuclideanSpace.single p (1 : ℝ)) = 2 * x p
  rw [EuclideanSpace.inner_single_right]; simp

/-- Multiplication by `|x|²` and the symbols of the charges, with the properties needed. -/
theorem exists_symbol (A : AlgebraData 2) : ∃ (G : Module.End ℂ (SmoothCore 2)) (C : Fin 16 → Module.End ℂ (SmoothCore 2)),
    (∀ f x, G f x = ((‖x‖ ^ 2 : ℝ) : ℂ) • f x) ∧ (∀ α f, A.charge α (G f) = G (A.charge α f) + C α f) ∧ (∀ α f, C α (G f) = G (C α f)) ∧
    ∀ α f x, C α f x = (-Complex.I) • A.principalSymbol (Pi.single α 1) ((2 : ℝ) • x) (f x) := by
  have key : ∀ α (f : SmoothCore 2) x, A.charge α (realCutoff (fun x => ‖x‖ ^ 2) sq_smooth f) x = ((‖x‖ ^ 2 : ℝ) : ℂ) • A.charge α f x +
      (-Complex.I) • A.principalSymbol (Pi.single α 1) ((2 : ℝ) • x) (f x) := fun α f x => by
    have h1 := A.charge_realCutoff α (fun x => ‖x‖ ^ 2) sq_smooth f x
    rw [sq_gradient] at h1
    exact h1
  have key2 : ∀ (f : SmoothCore 2) x, realCutoff (fun x => ‖x‖ ^ 2) sq_smooth f x = ((‖x‖ ^ 2 : ℝ) : ℂ) • f x := fun f x => rfl
  obtain ⟨G, hG0⟩ : ∃ G : Module.End ℂ (SmoothCore 2), ∀ f, realCutoff (fun x => ‖x‖ ^ 2) sq_smooth f = G f := ⟨realCutoff (fun x => ‖x‖ ^ 2) sq_smooth, fun _ => rfl⟩
  have hG : ∀ (f : SmoothCore 2) x, G f x = ((‖x‖ ^ 2 : ℝ) : ℂ) • f x := fun f x => by rw [← hG0]; exact key2 f x
  have hGQ : ∀ α (f : SmoothCore 2) x, A.charge α (G f) x = ((‖x‖ ^ 2 : ℝ) : ℂ) • A.charge α f x +
      (-Complex.I) • A.principalSymbol (Pi.single α 1) ((2 : ℝ) • x) (f x) := fun α f x => by rw [← hG0]; exact key α f x
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin 16 → Module.End ℂ (SmoothCore 2), ∀ α f, A.charge α f = Q α f := ⟨fun α => A.charge α, fun _ _ => rfl⟩
  simp only [hQ] at hGQ ⊢
  have hs : ∀ (f g : SmoothCore 2) x, (f - g) x = f x - g x := fun _ _ _ => rfl
  have hC : ∀ α f x, (Q α * G - G * Q α) f x = (-Complex.I) • A.principalSymbol (Pi.single α 1) ((2 : ℝ) • x) (f x) := fun α f x => by
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, hs, hGQ, hG, add_sub_cancel_left]
  refine ⟨G, fun α => Q α * G - G * Q α, hG, fun α f => ?_, fun α f => ?_, hC⟩
  · rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]; abel
  · apply DFunLike.ext; intro x
    rw [hC, hG, hG, hC, map_smul, smul_comm]
end Concrete

#print axioms commutators
#print axioms exists_symbol
end
end FCP.ChargeSymbol
