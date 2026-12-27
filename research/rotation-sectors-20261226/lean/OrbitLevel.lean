import TopSpan

/-! LOCAL CANDIDATE, not qualified. A vector that satisfies every relation between rotated copies of a highest-weight vector `p` lies in the span of the modules of the type of `p`. Abstract form, for a group `K` acting on a Hilbert space. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.OrbitLevel
noncomputable section
open FCP.WeightRestriction FCP.TopSpan FCP.OddLevel
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {J : Fin 9 → Fin 9 → Module.End ℂ V}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Type*}

theorem basis_zero {P : Submodule ℂ V} {d : ℕ} (b : Module.Basis (Fin d) ℂ P) (L : V →ₗ[ℂ] E) (h : ∀ k, L (b k : V) = 0) {q : V} (hq : q ∈ P) : L q = 0 := by
  have h1 := congrArg Subtype.val (b.sum_repr ⟨q, hq⟩)
  rw [Submodule.coe_sum] at h1
  have h2 : q = ∑ k, ((b.repr ⟨q, hq⟩ k • b k : P) : V) := h1.symm
  rw [h2, map_sum]
  exact Finset.sum_eq_zero fun k _ => by rw [Submodule.coe_smul, map_smul, h, smul_zero]

/-- A combination of group elements. -/
def comb (e : V →ₗ[ℂ] E) (act : K → E →L[ℂ] E) {n : ℕ} (c : Fin n → ℂ) (g : Fin n → K) : V →ₗ[ℂ] E := ∑ j, c j • ((act (g j)).toLinearMap.comp e)

theorem comb_apply (e : V →ₗ[ℂ] E) (act : K → E →L[ℂ] E) {n : ℕ} (c : Fin n → ℂ) (g : Fin n → K) (f : V) : comb e act c g f = ∑ j, c j • act (g j) (e f) := by
  unfold comb; rw [LinearMap.sum_apply]; rfl

variable [Group K]

theorem level_of_relations {e : V →ₗ[ℂ] E} (he : Function.Injective e) (hs : ∀ a b f g, inner ℂ (e (J a b f)) (e g) = inner ℂ (e f) (e (J a b g))) (act : K → E →L[ℂ] E) (mul : ∀ a b v, act (a * b) v = act a (act b v))
    (orbit : ∀ (d : ℕ) (x₀ : Option (Fin d) → V), FiniteDimensional ℂ (generated (all J (Fin d)) (fun _ => True) {x₀}) → ∀ x ∈ generated (all J (Fin d)) (fun _ => True) {x₀}, ∃ (n : ℕ) (c : Fin n → ℂ) (g : Fin n → K), ∀ k, e (x k) = ∑ j, c j • act (g j) (e (x₀ k)))
    (group : ∀ (a : K) (W : Submodule ℂ V), FiniteDimensional ℂ W → Stable J (fun _ => True) W → ∀ x ∈ W, ∃ y ∈ W, act a (e x) = e y)
    {w : ℂ} {p : V} (hp : HW J w p) (hP : FiniteDimensional ℂ (cyc J p)) {f : V} {W I : Submodule ℂ V} (hf : FiniteDimensional ℂ W) (hW : Stable J (fun _ => True) W) (hI : W ≤ I) (h : f ∈ W)
    (hr : ∀ (n : ℕ) (c : Fin n → ℂ) (g : Fin n → K), (∀ a, ∑ j, c j • act (g j * a) (e p) = 0) → ∑ j, c j • act (g j) (e f) = 0) : f ∈ iso J w I := by
  let b := Module.finBasis ℂ (cyc J p)
  let x₀ : Option (Fin (Module.finrank ℂ (cyc J p))) → V := fun i => i.elim f fun k => (b k : V)
  let B : Submodule ℂ (Option (Fin (Module.finrank ℂ (cyc J p))) → V) := Submodule.pi Set.univ fun i => i.elim W fun _ => cyc J p
  have hB : FiniteDimensional ℂ B := Module.Finite.iff_fg.mpr (Submodule.fg_pi fun i => by
    cases i with
    | none => exact Module.Finite.iff_fg.mp hf
    | some k => exact Module.Finite.iff_fg.mp hP)
  have hN : generated (all J _) (fun _ => True) {x₀} ≤ B := cyc_le (fun i _ => by
    cases i with
    | none => exact h
    | some k => exact (b k).2) fun a c ha hc x hx i hi => by
    have h1 := hx i hi
    cases i with
    | none => exact hW a c ha hc _ h1
    | some k => exact generated_stable _ _ _ a c ha hc _ h1
  have hNf : FiniteDimensional ℂ (generated (all J _) (fun _ => True) {x₀}) := Submodule.finiteDimensional_of_le hN
  have hx₀ : x₀ ∈ generated (all J _) (fun _ => True) {x₀} := mem_generated _ _ _ rfl
  refine last_mem he hs hp hNf (generated_stable _ _ _) (fun x hx k => hN hx (some k) trivial) (fun x hx h0 => ?_) (fun x hx => hI (hN hx none trivial)) hx₀
  obtain ⟨n, c, g, h1⟩ := orbit _ x₀ hNf x hx
  -- the combination kills the module of `p`
  have h2 : ∀ q ∈ cyc J p, comb e act c g q = 0 := fun q hq => basis_zero b (comb e act c g) (fun k => by
    have h3 := h1 (some k)
    rw [h0 k, map_zero] at h3
    rw [comb_apply]; exact h3.symm) hq
  have h7 : e (x none) = 0 := (h1 none).trans (hr n c g fun a => by
    obtain ⟨q, hq, h5⟩ := group a (cyc J p) hP (generated_stable _ _ _) p (mem_generated _ _ _ rfl)
    have h6 := h2 q hq
    rw [comb_apply, ← h5] at h6
    exact (Finset.sum_congr rfl fun j _ => congrArg (c j • ·) (mul (g j) a _)).trans h6)
  exact funext fun i => by
    cases i with
    | none => exact he (h7.trans (map_zero _).symm)
    | some k => exact h0 k

/-- The best approximation of a vector from a space kept by the group satisfies its relations. -/
theorem best_relations {e : V →ₗ[ℂ] E} (act : K → E →L[ℂ] E) (mul : ∀ a b v, act (a * b) v = act a (act b v)) (one : ∀ v, act 1 v = v) (nrm : ∀ a v, ‖act a v‖ = ‖v‖) {W : Submodule ℂ V}
    (group : ∀ (a : K), ∀ x ∈ W, ∃ y ∈ W, act a (e x) = e y) {u : E} {g : V} (hg : g ∈ W) (h : ∀ f ∈ W, inner ℂ (e f) (e g) = inner ℂ (e f) u) {n : ℕ} (c : Fin n → ℂ) (a : Fin n → K) (hu : ∑ j, c j • act (a j) u = 0) : ∑ j, c j • act (a j) (e g) = 0 := by
  have adj : ∀ (k : K) (x y : E), inner ℂ x (act k y) = inner ℂ (act k⁻¹ x) y := fun k x y => by
    let U : E →ₗᵢ[ℂ] E := ⟨(act k).toLinearMap, nrm k⟩
    have h1 : U (act k⁻¹ x) = x := by
      change act k (act k⁻¹ x) = x
      rw [← mul, mul_inv_cancel, one]
    rw [← U.inner_map_map (act k⁻¹ x) y, h1]; rfl
  choose y hy hy' using fun j => group (a j) g hg
  have e1 : ∑ j, c j • act (a j) (e g) = e (∑ j, c j • y j) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hy']
  have e3 : ∀ f ∈ W, inner ℂ (e f) (∑ j, c j • act (a j) (e g)) = (0 : ℂ) := fun f hf => by
    have e5 := congrArg (inner ℂ (e f)) hu
    rw [inner_zero_right, inner_sum] at e5
    rw [inner_sum, ← e5]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨q, hq, e6⟩ := group (a j)⁻¹ f hf
    rw [inner_smul_right, inner_smul_right, adj, adj, e6, h q hq]
  rw [e1] at e3 ⊢
  exact inner_self_eq_zero.mp (e3 _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hy j)))

#print axioms level_of_relations
#print axioms best_relations
end
end FCP.OrbitLevel
