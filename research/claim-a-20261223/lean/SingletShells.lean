import SingletWitness

/-! LOCAL CANDIDATE, not qualified. Rotation-invariant functions on disjoint shells, with nonzero products of five charges.

For `Suitable s` and every `n` there is a rotation-invariant and gauge-invariant core function `ψ`, zero outside the shell `16^n ≤ |x|² ≤ 8·16^n`, for which the product
of five charges is not zero. The products are zero outside the shells too, so they are linearly independent. -/
set_option autoImplicit false

namespace FCP.SingletShells
noncomputable section
open Filter Topology OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.SliceTypeBound FCP.HeavySpace FCP.HeavySplit FCP.HeavySpectrum FCP.WeakRotation FCP.FiveCharges FCP.ChargeSymbol FCP.SingletWitness

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData

/-- The point `r e_(8,0)`. -/
def point (r : ℝ) : Boson 2 := EuclideanSpace.single ((8 : Fin 9), (0 : Fin 3)) r

theorem point_norm (r : ℝ) : ‖point r‖ ^ 2 = r ^ 2 := by
  unfold point; rw [show ‖EuclideanSpace.single ((8 : Fin 9), (0 : Fin 3)) r‖ = ‖r‖ from PiLp.norm_single 2 (fun _ => ℝ) _ _, Real.norm_eq_abs, sq_abs]

theorem col_eight (α : Fin 16) : col 8 α = α := by revert α; decide

theorem sum_pick {W : Type*} [AddCommMonoid W] (F : Fin 9 → Fin 3 → Fin 16 → W) (α : Fin 16) (h : ∀ i a β, ¬(i = 8 ∧ a = 0 ∧ β = α) → F i a β = 0) :
    ∑ i, ∑ a, ∑ β, F i a β = F 8 0 α := by
  rw [Finset.sum_eq_single (8 : Fin 9), Finset.sum_eq_single (0 : Fin 3), Finset.sum_eq_single α]
  · exact fun β _ hβ => h _ _ _ fun h1 => hβ h1.2.2
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun a _ ha => Finset.sum_eq_zero fun β _ => h _ _ _ fun h1 => ha h1.2.1
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun i _ hi => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun β _ => h _ _ _ fun h1 => hi h1.1
  · exact fun h => absurd (Finset.mem_univ _) h

theorem point_apply (r : ℝ) (i : Fin 9) (a : Fin 3) : ((2 : ℝ) • point r) (i, a) = if i = 8 ∧ a = 0 then 2 * r else 0 := by
  change 2 * (EuclideanSpace.single ((8 : Fin 9), (0 : Fin 3)) r : Boson 2) (i, a) = _
  rw [PiLp.single_apply]
  by_cases h : i = 8 ∧ a = 0
  · rw [ite_eq_left h, ite_eq_left (Prod.ext h.1 h.2)]
  · rw [ite_eq_right h, ite_eq_right (fun h1 => h ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩), mul_zero]

/-- The symbol at `r e_(8,0)` is one fermion operator. -/
theorem symbol_point (A : AlgebraData 2) (hA : ∀ k, A.gamma k = FCP.BFSSGamma9.gamma k) (r : ℝ) (α : Fin 16) (z : Fermion 2) :
    A.principalSymbol (Pi.single α 1) ((2 : ℝ) • point r) z = ((2 * r * sgn 8 α : ℝ) : ℂ) • fermi A α z := by
  refine (A.principalSymbol_basis_apply α _ z).trans ((sum_pick (fun i a β => ((A.gamma i α β * ((2 : ℝ) • point r) (i, a) : ℝ) : ℂ) • A.theta β a z) α ?_).trans ?_)
  · intro i a β h
    have h1 : A.gamma i α β * ((2 : ℝ) • point r) (i, a) = 0 := by
      rw [point_apply]
      by_cases h2 : i = 8 ∧ a = 0
      · rw [h2.1, hA, gamma_entry, ite_eq_right (fun h3 => h ⟨h2.1, h2.2, by rw [← h3, col_eight]⟩), zero_mul]
      · rw [ite_eq_right h2, mul_zero]
    change ((A.gamma i α β * ((2 : ℝ) • point r) (i, a) : ℝ) : ℂ) • A.theta β a z = 0
    rw [h1, Complex.ofReal_zero, zero_smul]
  · have h1 : A.gamma 8 α α * ((2 : ℝ) • point r) ((8 : Fin 9), (0 : Fin 3)) = 2 * r * sgn 8 α := by
      rw [point_apply, ite_eq_left ⟨rfl, rfl⟩, hA, gamma_entry, ite_eq_left (col_eight α)]; ring
    change ((A.gamma 8 α α * ((2 : ℝ) • point r) ((8 : Fin 9), (0 : Fin 3)) : ℝ) : ℂ) • A.theta α (0 : Fin 3) z = _
    rw [h1]; rfl

section Local

/-- Charges do not enlarge supports. -/
theorem charge_local (A : AlgebraData 2) {U : Set (Boson 2)} (hU : IsOpen U) {f : SmoothCore 2} (hf : ∀ x ∈ U, f x = 0) (α : SpinIndex) : ∀ x ∈ U, A.charge α f x = 0 := fun x hx => by
  have h1 : ∀ i a, coordinateDerivative i a f x = 0 := fun i a => by
    change fderiv ℝ f x (EuclideanSpace.single (i, a) 1) = 0
    have h2 : (f : Boson 2 → Fermion 2) =ᶠ[𝓝 x] fun _ => 0 := (hU.eventually_mem hx).mono fun y hy => hf y hy
    rw [h2.fderiv_eq, fderiv_fun_const]; rfl
  rw [A.charge_apply]
  simp only [h1, hf x hx, map_zero, smul_zero, Finset.sum_const_zero, add_zero]

theorem D_eval (Q : Fin 16 → Module.End ℂ (SmoothCore 2)) (m : Fin 5) (f : SmoothCore 2) (x : Boson 2) : D Q m f x = Q (lab m) f x + ph m • Q (lab' m) f x := by
  rw [D_apply]; rfl

theorem five_local_of {Q : Fin 16 → Module.End ℂ (SmoothCore 2)} {U : Set (Boson 2)} (hQ : ∀ f : SmoothCore 2, (∀ x ∈ U, f x = 0) → ∀ α, ∀ x ∈ U, Q α f x = 0)
    {f : SmoothCore 2} (hf : ∀ x ∈ U, f x = 0) : ∀ x ∈ U, five Q f x = 0 := by
  have h : ∀ m (f : SmoothCore 2), (∀ x ∈ U, f x = 0) → ∀ x ∈ U, D Q m f x = 0 := fun m f hf x hx => by
    rw [D_eval, hQ f hf _ x hx, hQ f hf _ x hx, smul_zero, add_zero]
  exact h 0 _ (h 1 _ (h 2 _ (h 3 _ (h 4 _ hf))))

theorem five_local {U : Set (Boson 2)} (hU : IsOpen U) {f : SmoothCore 2} (hf : ∀ x ∈ U, f x = 0) : ∀ x ∈ U, five charges f x = 0 :=
  five_local_of (fun f hf α x hx => by rw [charges_apply]; exact charge_local M hU hf α x hx) hf
end Local

/-- Two labels of a pair have the same sign. -/
theorem sgn_pair (m : Fin 5) : sgn 8 (lab' m) = sgn 8 (lab m) := by revert m; decide
theorem sgn_ne (m : Fin 5) : sgn 8 (lab m) ≠ 0 := by revert m; decide

theorem ad_D {V : Type*} [AddCommGroup V] [Module ℂ V] {E : Module.End ℂ V} {Q C : Fin 16 → Module.End ℂ V} (h2 : ∀ α f, Q α (E f) = E (Q α f) + C α f)
    (h3 : ∀ α f, C α (E f) = E (C α f)) (m : Fin 5) : ad E (D Q m) = D C m ∧ ad E (D C m) = 0 := by
  constructor <;> refine LinearMap.ext fun f => ?_
  · change D Q m (E f) - E (D Q m f) = _
    rw [D_apply, D_apply, D_apply, h2, h2, map_add, map_smul]; module
  · change D C m (E f) - E (D C m f) = 0
    rw [D_apply, D_apply, h3, h3, map_add, map_smul, sub_self]

/-- **Nonvanishing**, for any algebra data with the original gamma matrices. -/
theorem exists_power_of (A : AlgebraData 2) (hA : ∀ k, A.gamma k = FCP.BFSSGamma9.gamma k) {Q : Fin 16 → Module.End ℂ (SmoothCore 2)} (hQ : ∀ α f, A.charge α f = Q α f)
    {s : Fermion 2} (hs : five (fermi A) s ≠ 0) {r : ℝ} (hr : r ≠ 0) {φ : SmoothCore 2} (hφ : φ (point r) = s) :
    ∃ (E : Module.End ℂ (SmoothCore 2)) (k : ℕ), (∀ f x, E f x = ((‖x‖ ^ 2 : ℝ) : ℂ) • f x) ∧ five Q ((E ^ k) φ) ≠ 0 := by
  obtain ⟨E, C, h1, h2, h3, h4⟩ := exists_symbol A
  by_contra hno
  push Not at hno
  have h2' : ∀ α f, Q α (E f) = E (Q α f) + C α f := fun α f => by rw [← hQ, ← hQ]; exact h2 α f
  have h6 : five C φ = 0 := commutators (fun m => (ad_D h2' h3 m).1) (fun m => (ad_D h2' h3 m).2) fun k => hno E k h1
  -- evaluate at the point
  let c : Fin 5 → ℂ := fun m => -Complex.I * ((2 * r * sgn 8 (lab m) : ℝ) : ℂ)
  have hc : ∀ m, c m ≠ 0 := fun m => mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero two_ne_zero hr) (Int.cast_ne_zero.mpr (sgn_ne m))))
  have hv : ∀ m (f : SmoothCore 2), D C m f (point r) = c m • D (fermi A) m (f (point r)) := fun m f => by
    rw [D_eval, D_apply, h4, h4, symbol_point A hA, symbol_point A hA, sgn_pair]
    simp only [c, smul_add, smul_smul]
    congr 2; ring
  have h7 : five C φ (point r) = (c 0 * c 1 * c 2 * c 3 * c 4) • five (fermi A) s := by
    unfold five
    rw [hv, hv, hv, hv, hv, hφ]
    simp only [map_smul, smul_smul, mul_assoc]
  rw [h6] at h7
  exact smul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc 0) (hc 1)) (hc 2)) (hc 3)) (hc 4)) hs h7.symm

/-- **Nonvanishing.** If `φ (r e_(8,0)) = s`, some `|x|^{2k} φ` is not killed by the product of five charges. -/
theorem exists_power {s : Fermion 2} (hs : five (fermi M) s ≠ 0) {r : ℝ} (hr : r ≠ 0) {φ : SmoothCore 2} (hφ : φ (point r) = s) :
    ∃ (E : Module.End ℂ (SmoothCore 2)) (k : ℕ), (∀ f x, E f x = ((‖x‖ ^ 2 : ℝ) : ℂ) • f x) ∧ five charges ((E ^ k) φ) ≠ 0 :=
  exists_power_of M (fun _ => rfl) (fun _ _ => rfl) hs hr hφ

theorem square_eq_cutoff {E : Module.End ℂ (SmoothCore 2)} (hE : ∀ f x, E f x = ((‖x‖ ^ 2 : ℝ) : ℂ) • f x) (f : SmoothCore 2) :
    E f = realCutoff (fun x : Boson 2 => ‖x‖ ^ 2) sq_smooth f := DFunLike.ext _ _ fun x => hE f x

theorem square_rot (A : AlgebraData 2) {E : Module.End ℂ (SmoothCore 2)} (hE : ∀ f x, E f x = ((‖x‖ ^ 2 : ℝ) : ℂ) • f x) {j l : Fin 9} (hjl : j ≠ l) {f : SmoothCore 2}
    (h : rot A j l f = 0) : rot A j l (E f) = 0 := by
  rw [rot_eq _ hjl] at h ⊢
  rw [square_eq_cutoff hE]
  exact (FCP.CoreEstimate.rotation_realCutoff A j l _ sq_smooth ⟨fun _ => 2, sq_gradient⟩ f).trans (by rw [h, map_zero])

theorem equivariant_of {A : AlgebraData 2} (B : A.GaugeData) {f : SmoothCore 2} (h : f ∈ B.invariantCore) (g : GaugeGroup 2) (x : Boson 2) :
    f (B.boson g x) = B.fermion g (f x) := B.invariantCore_equivariant ⟨f, h⟩ g x

theorem kills_sub {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (T : V →ₗ[ℂ] W) {a b : V} (ha : T a = 0) (hb : T b = 0) : T (a - b) = 0 := by
  rw [map_sub, ha, hb, sub_zero]

theorem kills_smul {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (T : V →ₗ[ℂ] W) (c : ℂ) {a : V} (ha : a = 0) : T (c • a) = 0 := by
  rw [ha, smul_zero, map_zero]

theorem bump_rot {h : ℝ} (hh : 0 < h) {j k : Fin 9} (hjk : j ≠ k) {s : Fermion 2} (hs : FCP.CoreEstimate.fiberQuadratic M j k s = 0) :
    rot M j k (FCP.FiniteCore.bump h hh s) = 0 := (FCP.FiniteCore.rotation_bump hh hjk s).trans (kills_smul (FCP.FiniteCore.bump h hh) _ hs)

theorem square_equivariant {A : AlgebraData 2} (B : A.GaugeData) {E : Module.End ℂ (SmoothCore 2)} (hE : ∀ f x, E f x = ((‖x‖ ^ 2 : ℝ) : ℂ) • f x) {f : SmoothCore 2}
    (h : f ∈ B.invariantCore) (g : GaugeGroup 2) (x : Boson 2) : E f (B.boson g x) = B.fermion g (E f x) := by
  rw [hE, hE, LinearIsometryEquiv.norm_map, map_smul, equivariant_of B h g x]

theorem square_invariant {E : Module.End ℂ (SmoothCore 2)} (hE : ∀ f x, E f x = ((‖x‖ ^ 2 : ℝ) : ℂ) • f x) {f : SmoothCore 2} (h : f ∈ (G).invariantCore) :
    E f ∈ (G).invariantCore := FCP.Approximation.mem_invariantCore _ (square_equivariant G hE h)

theorem radial_equivariant {A : AlgebraData 2} (B : A.GaugeData) {s : Fermion 2} (hs : ∀ g : GaugeGroup 2, B.fermion g s = s) (a b : ℝ) {φ : SmoothCore 2}
    (hφ : ∀ x, φ x = ((radialCutoff 2 a x : ℂ) - (radialCutoff 2 b x : ℂ)) • s) (g : GaugeGroup 2) (x : Boson 2) : φ (B.boson g x) = B.fermion g (φ x) := by
  have h2 : ∀ h, radialCutoff 2 h (B.boson g x) = radialCutoff 2 h x := fun h => by unfold radialCutoff; rw [LinearIsometryEquiv.norm_map]
  rw [hφ, hφ, h2, h2, map_smul, hs]

theorem pow_induction {V : Type*} [AddCommGroup V] [Module ℂ V] {E : Module.End ℂ V} {P : V → Prop} (hs : ∀ f, P f → P (E f)) {φ : V} (h0 : P φ) (k : ℕ) : P ((E ^ k) φ) := by
  induction k with
  | zero => rw [pow_zero, Module.End.one_apply]; exact h0
  | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact hs _ ih

theorem apply_of_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V] {T : Module.End ℂ V} (h : T = 0) (v : V) : T v = 0 := by rw [h, LinearMap.zero_apply]

theorem rot_of_ne {φ : SmoothCore 2} (h : ∀ j k : Fin 9, j ≠ k → rot M j k φ = 0) (j k : Fin 9) : rot M j k φ = 0 :=
  if hjk : j = k then hjk ▸ apply_of_eq_zero (rot_zero j) φ else h j k hjk

/-- Multiplication by `|x|²` keeps invariance and zeros. -/
theorem power_invariant {E : Module.End ℂ (SmoothCore 2)} (hE : ∀ f x, E f x = ((‖x‖ ^ 2 : ℝ) : ℂ) • f x) {φ : SmoothCore 2} (h : φ ∈ (G).invariantCore) (k : ℕ) :
    (E ^ k) φ ∈ (G).invariantCore := pow_induction (P := fun f => f ∈ (G).invariantCore) (fun _ hf => square_invariant hE hf) h k

theorem power_rot {E : Module.End ℂ (SmoothCore 2)} (hE : ∀ f x, E f x = ((‖x‖ ^ 2 : ℝ) : ℂ) • f x) {φ : SmoothCore 2} (h : ∀ j k, rot M j k φ = 0) (k : ℕ) (j l : Fin 9) :
    rot M j l ((E ^ k) φ) = 0 := rot_of_ne (fun j l hjl => pow_induction (P := fun f => rot M j l f = 0) (fun _ hf => square_rot M hE hjl hf) (h j l) k) j l

theorem power_zero {E : Module.End ℂ (SmoothCore 2)} (hE : ∀ f x, E f x = ((‖x‖ ^ 2 : ℝ) : ℂ) • f x) {φ : SmoothCore 2} (k : ℕ) {x : Boson 2} (h : φ x = 0) : (E ^ k) φ x = 0 :=
  pow_induction (P := fun f : SmoothCore 2 => f x = 0) (fun f hf => by rw [hE, hf, smul_zero]) h k

/-- A difference, with the operation taken from the module structure. -/
def diff {V : Type*} [AddCommGroup V] (a b : V) : V := a - b

theorem kills_diff {V : Type*} [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) {a b : V} (ha : T a = 0) (hb : T b = 0) : T (diff a b) = 0 := kills_sub T ha hb

theorem shell_rot {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {s : Fermion 2} (hs : ∀ j k : Fin 9, j ≠ k → FCP.CoreEstimate.fiberQuadratic M j k s = 0) :
    ∀ j k, rot M j k (diff (FCP.FiniteCore.bump a ha s) (FCP.FiniteCore.bump b hb s)) = 0 := rot_of_ne fun j k hjk =>
  kills_diff (rot M j k) (bump_rot ha hjk (hs j k hjk)) (bump_rot hb hjk (hs j k hjk))

theorem exists_radial {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {s : Fermion 2} (hs : ∀ j k : Fin 9, j ≠ k → FCP.CoreEstimate.fiberQuadratic M j k s = 0) :
    ∃ φ : SmoothCore 2, (∀ x, φ x = ((radialCutoff 2 a x : ℂ) - (radialCutoff 2 b x : ℂ)) • s) ∧ ∀ j k, rot M j k φ = 0 :=
  ⟨_, fun x => by
    change FCP.FiniteCore.bump _ ha s x - FCP.FiniteCore.bump _ hb s x = _
    rw [FCP.FiniteCore.bump_apply, FCP.FiniteCore.bump_apply, sub_smul], shell_rot ha hb hs⟩

/-- The open complement of a closed shell. -/
def outside (n : ℕ) : Set (Boson 2) := {x | ‖x‖ ^ 2 < 16 ^ n ∨ 8 * 16 ^ n < ‖x‖ ^ 2}

theorem outside_open (n : ℕ) : IsOpen (outside n) :=
  (isOpen_lt (continuous_norm.pow 2) continuous_const).union (isOpen_lt continuous_const (continuous_norm.pow 2))

/-- **Shell functions.** -/
theorem exists_shell {s : Fermion 2} (hs : Suitable s) (n : ℕ) : ∃ ψ : SmoothCore 2, ψ ∈ (G).invariantCore ∧ (∀ j k, rot M j k ψ = 0) ∧
    five charges ψ ≠ 0 ∧ ∀ x ∈ outside n, five charges ψ x = 0 := by
  obtain ⟨s1, s2, s3⟩ := hs
  have hp : (0 : ℝ) < 16 ^ n := by positivity
  have ha : (0 : ℝ) < 1 / (4 * 16 ^ n) := by positivity
  have hb : (0 : ℝ) < 1 / 16 ^ n := by positivity
  obtain ⟨φ, hφ, hrot⟩ := exists_radial ha hb s1
  have hinv : φ ∈ (G).invariantCore := FCP.Approximation.mem_invariantCore _ (radial_equivariant G s2 _ _ hφ)
  have hout : ∀ x ∈ outside n, φ x = 0 := fun x hx => by
    rw [hφ]
    rcases hx with hx | hx
    · rw [radialCutoff_one (h := 1 / (4 * 16 ^ n)) (by rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith),
        radialCutoff_one (h := 1 / 16 ^ n) (by rw [div_mul_eq_mul_div, one_mul, div_le_one hp]; exact hx.le), sub_self, zero_smul]
    · have h1 : ∀ h : ℝ, 2 ≤ h * ‖x‖ ^ 2 → radialCutoff 2 h x = 0 := fun h hh => Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [h1 _ (by rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; linarith), h1 _ (by rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hp]; linarith), sub_self, zero_smul]
  have hr : (2 * 4 ^ n : ℝ) ≠ 0 := by positivity
  have hr2 : ‖point (2 * 4 ^ n)‖ ^ 2 = 4 * 16 ^ n := by
    rw [point_norm, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
  have hval : φ (point (2 * 4 ^ n)) = s := by
    have h1 : radialCutoff 2 (1 / 16 ^ n) (point (2 * 4 ^ n)) = 0 := Real.smoothTransition.zero_of_nonpos (by
      rw [hr2, div_mul_eq_mul_div, one_mul, mul_div_assoc, div_self hp.ne']; norm_num)
    rw [hφ, h1, radialCutoff_one (by rw [hr2, div_mul_eq_mul_div, one_mul, div_self (by positivity)]), Complex.ofReal_one, Complex.ofReal_zero, sub_zero, one_smul]
  obtain ⟨E, k, hE, hne⟩ := exists_power s3 hr hval
  exact ⟨_, power_invariant hE hinv k, power_rot hE hrot k, hne, five_local (outside_open n) fun x hx => power_zero hE k (hout x hx)⟩

#print axioms exists_power
#print axioms exists_shell
end
end FCP.SingletShells
