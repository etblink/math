import ExtendedPart
import SpinSplit

/-! LOCAL CANDIDATE, not qualified. The energies in the odd sectors `(n,0,0,0)` grow with `n`: with constants `a > 0`, `C`, `s` that do not depend on `n`, every eigenvalue `l` in the sector `n` satisfies `a max(n - s, 0)² ≤ (l + C)³`.

The argument is that of the Mathematics Assistant (`ANGULAR_GROWTH`, branch `research/triangular-structure-20261227`): the linear moment and the kinetic energy are both bounded by the energy on odd functions, and a highest-weight function `f` of weight `n` has kinetic energy density at least `max(n - s, 0)² |f|² / |x|²`. For `n < s` this says nothing. -/
set_option autoImplicit false

namespace FCP.AngularGrowth
noncomputable section
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.WeightRestriction FCP.SliceTypeBound FCP.ValleyForm FCP.ValleyBound FCP.CellBound FCP.ClassBound FCP.TypeStates FCP.LowEnergy FCP.HeavySplit FCP.HeavySpectrum FCP.FormSpectrum FCP.OddLevel FCP.OddSpace
open FCP.HeavySpace (exists_hamiltonian)

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData
attribute [local irreducible] FCP.CoreRotation.rotation

/-! ### Elementary estimates. -/

theorem pair_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (p q : Fin 3 → ℝ) (u v : Fin 3 → E) :
    ‖∑ a, ((p a : ℂ) • u a - (q a : ℂ) • v a)‖ ^ 2 ≤ (∑ a, p a ^ 2 + ∑ a, q a ^ 2) * (∑ a, ‖u a‖ ^ 2 + ∑ a, ‖v a‖ ^ 2) := by
  have h1 : ‖∑ a, ((p a : ℂ) • u a - (q a : ℂ) • v a)‖ ≤ ∑ i : Fin 3 ⊕ Fin 3, Sum.elim (fun a => |p a|) (fun a => |q a|) i * Sum.elim (fun a => ‖u a‖) (fun a => ‖v a‖) i := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sub_le _ _).trans (le_of_eq ?_))
    simp only [Sum.elim_inl, Sum.elim_inr, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Sum.elim (fun a => |p a|) fun a => |q a|) (Sum.elim (fun a => ‖u a‖) fun a => ‖v a‖)
  rw [Fintype.sum_sum_type (fun i => Sum.elim (fun a => |p a|) (fun a => |q a|) i ^ 2), Fintype.sum_sum_type (fun i => Sum.elim (fun a => ‖u a‖) (fun a => ‖v a‖) i ^ 2)] at h2
  simp only [Sum.elim_inl, Sum.elim_inr, sq_abs] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- The minimum over the radius. -/
theorem radius {α β d m r k N : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 ≤ m) (hm3 : m ^ 3 ≤ 27 * α * β ^ 2 * d ^ 2 / 4) (hr : 0 ≤ r) (hk : 0 ≤ k) (hN : 0 ≤ N) (h : d ^ 2 * N ≤ r ^ 2 * k) : m * N ≤ α * k + β * (r * N) := by
  rcases hN.eq_or_lt with h0 | hN
  · rw [← h0]; have := mul_nonneg hα.le hk; simpa using this
  rcases hr.eq_or_lt with h0 | hr
  · have h1 : d ^ 2 * N ≤ 0 := by rw [← h0] at h; simpa using h
    have h2 : d ^ 2 ≤ 0 := by by_contra h3; exact absurd h1 (not_le.mpr (mul_pos (not_le.mp h3) hN))
    have h3 : m ^ 3 ≤ 0 := hm3.trans (by have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 27) hα.le) (sq_nonneg β); nlinarith)
    have h4 : m = 0 := by by_contra h5; exact absurd h3 (not_le.mpr (pow_pos (lt_of_le_of_ne hm (Ne.symm h5)) 3))
    rw [h4, ← h0]; have := mul_nonneg hα.le hk; simpa using this
  · set u := α * d ^ 2 / r ^ 2 with hu
    have hu0 : 0 ≤ u := by positivity
    have h1 : u * (β * r / 2) ^ 2 = α * β ^ 2 * d ^ 2 / 4 := by rw [hu]; field_simp; ring
    have h2 : m ^ 3 ≤ (u + β * r) ^ 3 := by
      have h3 : 0 ≤ (u - β * r / 2) ^ 2 * (u + 8 * (β * r / 2)) := mul_nonneg (sq_nonneg _) (by positivity)
      nlinarith [h3, h1, hm3]
    have h3 : m ≤ u + β * r := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h2
    have h4 : u * N ≤ α * k := by
      have h5 : u * N = α * (d ^ 2 * N) / r ^ 2 := by rw [hu]; ring
      rw [h5, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h hα.le]
    nlinarith [mul_le_mul_of_nonneg_right h3 hN.le]

/-! ### Highest-weight functions. -/

/-- The part of the rotation in the plane `(8,7)` that acts on spin and fermions. -/
abbrev spin : Fermion 2 →L[ℂ] Fermion 2 := FCP.SpinSplit.spin M 8 7

theorem two_rows (x : Boson 2) : ∑ a, x ((8 : Fin 9), a) ^ 2 + ∑ a, x ((7 : Fin 9), a) ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [Real.norm_eq_abs, sq_abs]
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({8, 7} : Finset (Fin 9))) (f := fun j => ∑ a, x (j, a) ^ 2) fun j _ _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  rwa [Finset.sum_pair (by decide)] at h

theorem two_derivatives (f : SmoothCore 2) (x : Boson 2) : ∑ a, ‖coordinateDerivative 7 a f x‖ ^ 2 + ∑ a, ‖coordinateDerivative 8 a f x‖ ^ 2 ≤ kin f x := by
  have h0 : kin f x = ∑ j : Fin 9, ∑ a, ‖coordinateDerivative j a f x‖ ^ 2 := (kin_eq f x).trans (Fintype.sum_prod_type _)
  rw [h0]
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({7, 8} : Finset (Fin 9))) (f := fun j => ∑ a, ‖coordinateDerivative (N := 2) j a f x‖ ^ 2) fun j _ _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  rwa [Finset.sum_pair (by decide)] at h

theorem kin_nonneg (f : SmoothCore 2) (x : Boson 2) : 0 ≤ kin f x := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem orbital_le (f : SmoothCore 2) (x : Boson 2) : ‖FCP.SpinSplit.orbital 8 7 f x‖ ^ 2 ≤ ‖x‖ ^ 2 * kin f x := by
  have h := pair_sum (fun a => x ((8 : Fin 9), a)) (fun a => x ((7 : Fin 9), a)) (fun a => coordinateDerivative 7 a f x) (fun a => coordinateDerivative 8 a f x)
  have h1 := two_rows x
  have h2 := two_derivatives f x
  exact h.trans (mul_le_mul h1 h2 (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _))

theorem centrifugal_of {f : SmoothCore 2} {w : ℝ} (hf : rot M 8 7 f = (w : ℂ) • f) (x : Boson 2) {P : ℝ} (hP : ‖FCP.SpinSplit.orbital 8 7 f x‖ ^ 2 ≤ P) : max (w - ‖spin‖) 0 ^ 2 * ‖f x‖ ^ 2 ≤ P := FCP.SpinSplit.weight_bound M (by decide) hf x hP

/-- The operator norm of the internal part. -/
def spinNorm : ℝ := ‖spin‖
theorem spinNorm_nonneg : 0 ≤ spinNorm := norm_nonneg _

/-- **The centrifugal estimate at a point.** -/
theorem centrifugal {f : SmoothCore 2} {w : ℝ} (hf : rot M 8 7 f = (w : ℂ) • f) (x : Boson 2) : max (w - spinNorm) 0 ^ 2 * ‖f x‖ ^ 2 ≤ ‖x‖ ^ 2 * kin f x := by
  have h := orbital_le f x
  generalize ‖x‖ ^ 2 * kin f x = P at h ⊢
  exact centrifugal_of hf x h

attribute [local irreducible] spinNorm

/-! ### The form on the odd sectors. -/

/-- One lower bound of the form by the kinetic energy and the linear moment. -/
theorem coercive : ∃ α β C : ℝ, 0 < α ∧ 0 < β ∧ 0 ≤ C ∧ ∀ f ∈ oddPhysical, α * (∫ x, kin f x) + β * (∫ x, ‖x‖ * ‖f x‖ ^ 2) ≤ (M).coreForm f + C * ∫ x, ‖f x‖ ^ 2 := by
  obtain ⟨c, C, hc, hC, h⟩ := space_bound
  have hK := K_nonneg
  refine ⟨c / (4 * (c + K)), c / 2, C, by positivity, by positivity, hC, fun f hf => ?_⟩
  have h1 := h f hf
  have h2 := kin_le f
  set T := ∫ x, kin f x
  set R := ∫ x, ‖x‖ * ‖f x‖ ^ 2
  set N := ∫ x, ‖f x‖ ^ 2
  have hN : 0 ≤ C * N := mul_nonneg hC (integral_nonneg fun x => sq_nonneg _)
  set Q := (M).coreForm f + C * N
  have h3 : c * T ≤ 2 * (c + K) * Q := by nlinarith [mul_le_mul_of_nonneg_left h1 hK, mul_le_mul_of_nonneg_left h2 hc.le, mul_nonneg hc.le hN]
  have h4 : c / (4 * (c + K)) * T ≤ Q / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  linarith

/-- The bound for one highest-weight function. -/
theorem top_bound {α β C m : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 ≤ m) {f : SmoothCore 2} {w : ℝ} (hm3 : m ^ 3 ≤ 27 * α * β ^ 2 * max (w - spinNorm) 0 ^ 2 / 4)
    (h : α * (∫ x, kin f x) + β * (∫ x, ‖x‖ * ‖f x‖ ^ 2) ≤ (M).coreForm f + C * ∫ x, ‖f x‖ ^ 2) (hf : rot M 8 7 f = (w : ℂ) • f) : m * (∫ x, ‖f x‖ ^ 2) ≤ (M).coreForm f + C * ∫ x, ‖f x‖ ^ 2 := by
  refine le_trans ?_ h
  have i1 := (nice_volume (nice_kin f)).const_mul α
  have i2 := (nice_volume (nice_weight f)).const_mul β
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
  exact integral_mono ((nice_volume (nice_sq f)).const_mul m) (i1.add i2) fun x =>
    radius hα hβ hm hm3 (norm_nonneg x) (kin_nonneg f x) (sq_nonneg _) (centrifugal hf x)

/-- From highest-weight vectors to a whole module: `MixedTypes.shifted_nonneg` without the second operator. -/
theorem module_bound {ι V E : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℂ E] {J : ι → ι → Module.End ℂ V} (e : V →ₗ[ℂ] E) (he : Function.Injective e)
    (hs : ∀ a b f g, inner ℂ (e (J a b f)) (e g) = inner ℂ (e f) (e (J a b g))) (W : Submodule ℂ V) [FiniteDimensional ℂ W] (hW : Stable J (fun _ => True) W) (H : Module.End ℂ V)
    (hH : ∀ f g, inner ℂ (e (H f)) (e g) = inner ℂ (e f) (e (H g))) (hHJ : ∀ a b f, H (J a b f) = J a b (H f)) (q : V → ℝ) (hq : ∀ f, (inner ℂ (e (H f)) (e f)).re = q f) (t : ℝ)
    (hm : ∀ U ≤ W, Stable J (fun _ => True) U → U ≠ ⊥ → ∃ v ∈ U, v ≠ 0 ∧ t * ‖e v‖ ^ 2 ≤ q v) (f : V) (hf : f ∈ W) : t * ‖e f‖ ^ 2 ≤ q f := by
  have key := FCP.MixedTypes.shifted_nonneg (J := J) e he hs W hW H 0 hH (fun f g => by simp) hHJ (fun a b f => by simp) (-t) 0 (fun U hU h1 h0 => by
    obtain ⟨v, hv, v0, h2⟩ := hm U hU h1 h0
    exact ⟨v, hv, v0, by rw [zero_mul, hq]; linarith⟩) f hf
  rw [zero_mul, hq] at key; linarith

theorem real_weight {V : Type*} [AddCommGroup V] [Module ℂ V] (J : Fin 9 → Fin 9 → Module.End ℂ V) (ℓ : {ℓ : ℤ // Odd ℓ}) (v : V) (h : ∀ A ∈ single J ℓ (), A v = 0) : J 8 7 v = ((((ℓ : ℤ) : ℝ)) : ℂ) • v :=
  ((single_iff J ℓ v).mp h).1.trans (by rw [Complex.ofReal_intCast])

/-- **The bound on all core functions of the sector.** -/
theorem level_bound {α β C m : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 ≤ m) (h : ∀ f ∈ oddPhysical, α * (∫ x, kin f x) + β * (∫ x, ‖x‖ * ‖f x‖ ^ 2) ≤ (M).coreForm f + C * ∫ x, ‖f x‖ ^ 2)
    (ℓ : {ℓ : ℤ // Odd ℓ}) (hm3 : m ^ 3 ≤ 27 * α * β ^ 2 * max (((ℓ : ℤ) : ℝ) - spinNorm) 0 ^ 2 / 4) : ∀ f ∈ phys ℓ, (m - C) * ‖coreToL2 f‖ ^ 2 ≤ (M).coreForm f := by
  rintro f ⟨⟨W₀, f1, s1, m1, hf⟩, hG⟩
  have hfin : FiniteDimensional ℂ (W₀ ⊓ (G).invariantCore : Submodule ℂ (SmoothCore 2)) := Submodule.finiteDimensional_of_le inf_le_left
  have hW : Stable (rot M) (fun _ => True) (W₀ ⊓ (G).invariantCore) := fun c d _ _ w hw => ⟨s1 c d trivial trivial w hw.1, rot_invariant c d trivial trivial w hw.2⟩
  obtain ⟨H, -, h2, h3, h4⟩ := exists_hamiltonian M
  refine module_bound (coreToL2 (N := 2)) coreToL2_injective rot_symmetric (W₀ ⊓ (G).invariantCore) hW H h2 h4 (M).coreForm h3 (m - C) (fun U hU hs h0 => ?_) f ⟨hf, hG⟩
  obtain ⟨v, hv, v0, _, hk⟩ := m1 U (hU.trans inf_le_left) hs h0
  have hp : v ∈ phys ℓ := ⟨⟨W₀, f1, s1, m1, (hU hv).1⟩, (hU hv).2⟩
  have e1 := real_weight (rot M) ℓ v hk
  have h5 := top_bound hα hβ hm hm3 (h v (phys_le ℓ hp)) e1
  refine ⟨v, hv, v0, ?_⟩
  rw [coreToL2_norm_sq]; linarith

open FCP.ClosedMultiplet in
/-- **Growth of the energies.** The constants do not depend on `n`. -/
theorem growth : ∃ a C s : ℝ, 0 < a ∧ 0 ≤ C ∧ 0 ≤ s ∧ ∀ n : ℕ, Odd n → ∀ l : ℝ,
    eigenspace (FCP.BFSSSU2PhysicalDomainL6H5E8BE.originalMinimalPhysicalNormalizedHamiltonian M G) (l : ℂ) ⊓ FCP.Sector.K n ≠ ⊥ → 0 ≤ l + C ∧ a * max (n - s) 0 ^ 2 ≤ (l + C) ^ 3 := by
  obtain ⟨α, β, C, hα, hβ, hC, h⟩ := coercive
  refine ⟨27 * α * β ^ 2 / 4, C, spinNorm, by positivity, hC, spinNorm_nonneg, fun n hn l hl => ?_⟩
  let ℓ : {ℓ : ℤ // Odd ℓ} := ⟨(n : ℤ), (Int.odd_coe_nat n).mpr hn⟩
  let y := 27 * α * β ^ 2 * max (((ℓ : ℤ) : ℝ) - spinNorm) 0 ^ 2 / 4
  have hy : 0 ≤ y := by positivity
  have hm3 : (y ^ (1 / 3 : ℝ)) ^ 3 = y := by rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  have hm : 0 ≤ y ^ (1 / 3 : ℝ) := Real.rpow_nonneg hy _
  have h1 := level_bound hα hβ hm h ℓ hm3.le
  have h2 : eig (coreToL2 (N := 2)) charges (phys ℓ) l ≠ ⊥ := by
    obtain ⟨u, hu, u0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hl
    obtain ⟨h3, h4⟩ := mem_eigenspace.mp hu.1
    have h5 := hu.2
    rw [FCP.Sector.K_odd ℓ n rfl] at h5
    have h6 : u ∈ FCP.OddTarget.F ℓ l := (FCP.OddTarget.mem_F ℓ l u).mpr ⟨⟨⟨u, h3⟩, rfl, h4⟩, h5⟩
    intro hb
    have h7 : (u : FullL2 2) ∈ eig (coreToL2 (N := 2)) charges (phys ℓ) l := h6
    rw [hb, Submodule.mem_bot] at h7
    exact u0 (Subtype.ext h7)
  have h3 : y ^ (1 / 3 : ℝ) - C ≤ l := eig_ge h1 h2
  have h4 : y ^ (1 / 3 : ℝ) ≤ l + C := by linarith
  refine ⟨hm.trans h4, ?_⟩
  have h5 := pow_le_pow_left₀ hm h4 3
  rw [hm3] at h5
  refine le_trans (le_of_eq ?_) h5
  change _ = 27 * α * β ^ 2 * max ((((n : ℤ) : ℤ) : ℝ) - spinNorm) 0 ^ 2 / 4
  rw [Int.cast_natCast]; ring

#print axioms radius
#print axioms centrifugal
#print axioms coercive
#print axioms level_bound
#print axioms growth
end
end FCP.AngularGrowth
