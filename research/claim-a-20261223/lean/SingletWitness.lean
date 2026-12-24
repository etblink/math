import ChargeSymbol
import Partners

/-! LOCAL CANDIDATE, not qualified. A product of five charges on a rotation-invariant function is heavy.

If `ψ` is a gauge-invariant core function killed by all rotation generators, the product of five charges applied to `ψ` is a gauge-invariant heavy function (`five_physical`).
It may be zero. `Suitable s` collects the conditions on a fermion vector under which `SingletShells` finds `ψ` with a nonzero product. -/
set_option autoImplicit false

namespace FCP.SingletWitness
noncomputable section
open Filter Topology OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.WeightRestriction FCP.SliceTypeBound FCP.TypeStates FCP.HeavySpace FCP.HeavyRaise FCP.HeavySplit FCP.HeavySpectrum FCP.WeakRotation FCP.FiveCharges
  FCP.ChargeSymbol

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData

section Algebra
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The two spinor labels and the phase of each of the five charges. -/
def lab : Fin 5 → Fin 16 := ![10, 6, 0, 4, 2]
def lab' : Fin 5 → Fin 16 := ![11, 7, 1, 5, 3]
def ph : Fin 5 → ℂ := ![-Complex.I, Complex.I, Complex.I, Complex.I, -Complex.I]

theorem D_apply (Q : Fin 16 → Module.End ℂ V) (m : Fin 5) (v : V) : D Q m v = Q (lab m) v + ph m • Q (lab' m) v := by
  fin_cases m
  · change (Q 10 - Complex.I • Q 11) v = Q 10 v + (-Complex.I) • Q 11 v
    rw [LinearMap.sub_apply, LinearMap.smul_apply, neg_smul, sub_eq_add_neg]
  · rfl
  · rfl
  · rfl
  · change (Q 2 - Complex.I • Q 3) v = Q 2 v + (-Complex.I) • Q 3 v
    rw [LinearMap.sub_apply, LinearMap.smul_apply, neg_smul, sub_eq_add_neg]

theorem ph_sq (m : Fin 5) : ph m * ph m = -1 := by fin_cases m <;> simp [ph]

variable {Q : Fin 16 → Module.End ℂ V} {I : Submodule ℂ V} (hI : ∀ α, ∀ v ∈ I, Q α v ∈ I) (ha : ∀ a b, a ≠ b → ∀ v ∈ I, Q a (Q b v) + Q b (Q a v) = 0)
  (hs : ∀ a b, ∀ v ∈ I, Q a (Q a v) = Q b (Q b v))

include hI in
theorem D_mem (m : Fin 5) {v : V} (hv : v ∈ I) : D Q m v ∈ I := by rw [D_apply]; exact I.add_mem (hI _ v hv) (I.smul_mem _ (hI _ v hv))

include hI in
theorem five_mem {v : V} (hv : v ∈ I) : five Q v ∈ I := D_mem hI 0 (D_mem hI 1 (D_mem hI 2 (D_mem hI 3 (D_mem hI 4 hv))))

include ha hs in
theorem D_sq (m : Fin 5) {v : V} (hv : v ∈ I) : D Q m (D Q m v) = 0 := by
  have hne : lab m ≠ lab' m := by revert m; decide
  simp only [D_apply, map_add, map_smul, smul_add, smul_smul]
  rw [ph_sq, hs (lab m) (lab' m) v hv, eq_neg_of_add_eq_zero_left (ha _ _ hne v hv)]
  module

include ha in
theorem D_anti {m n : Fin 5} (hmn : m ≠ n) {v : V} (hv : v ∈ I) : D Q m (D Q n v) = -D Q n (D Q m v) := by
  have h1 : lab m ≠ lab n ∧ lab m ≠ lab' n ∧ lab' m ≠ lab n ∧ lab' m ≠ lab' n := by revert m n; decide
  simp only [D_apply, map_add, map_smul, smul_add, smul_smul]
  rw [eq_neg_of_add_eq_zero_left (ha _ _ h1.1 v hv), eq_neg_of_add_eq_zero_left (ha _ _ h1.2.1 v hv), eq_neg_of_add_eq_zero_left (ha _ _ h1.2.2.1 v hv),
    eq_neg_of_add_eq_zero_left (ha _ _ h1.2.2.2 v hv)]
  module

include hI ha hs in
/-- A repeated factor gives zero. -/
theorem repeated {v : V} (hv : v ∈ I) (m : Fin 5) (hm : m ≠ 4) : D Q 0 (D Q 1 (D Q 2 (D Q 3 (D Q m v)))) = 0 := by
  have dm := fun m {v : V} (hv : v ∈ I) => D_mem hI m hv
  have an := fun (m n : Fin 5) (h : m ≠ n) {v : V} (hv : v ∈ I) => D_anti ha h hv
  have sq := fun m {v : V} (hv : v ∈ I) => D_sq ha hs m hv
  fin_cases m
  · change D Q 0 (D Q 1 (D Q 2 (D Q 3 (D Q 0 v)))) = 0
    rw [an 3 0 (by decide) hv, map_neg, an 2 0 (by decide) (dm 3 hv), neg_neg, an 1 0 (by decide) (dm 2 (dm 3 hv)), map_neg, sq 0 (dm 1 (dm 2 (dm 3 hv))), neg_zero]
  · change D Q 0 (D Q 1 (D Q 2 (D Q 3 (D Q 1 v)))) = 0
    rw [an 3 1 (by decide) hv, map_neg, an 2 1 (by decide) (dm 3 hv), neg_neg, sq 1 (dm 2 (dm 3 hv)), map_zero]
  · change D Q 0 (D Q 1 (D Q 2 (D Q 3 (D Q 2 v)))) = 0
    rw [an 3 2 (by decide) hv, map_neg, sq 2 (dm 3 hv), neg_zero, map_zero, map_zero]
  · change D Q 0 (D Q 1 (D Q 2 (D Q 3 (D Q 3 v)))) = 0
    rw [sq 3 hv, map_zero, map_zero, map_zero]
  · exact absurd rfl hm

/-- Applying all charges keeps a finite-dimensional stable space finite dimensional and stable. -/
theorem enlarge_charges {J : Fin 9 → Fin 9 → Module.End ℂ V} (hc : Covariant J Q) (hz : ∀ j, J j j = 0) {F : Submodule ℂ V} (hf : FiniteDimensional ℂ F)
    (hF : Stable J (fun _ => True) F) : ∃ F' : Submodule ℂ V, FiniteDimensional ℂ F' ∧ Stable J (fun _ => True) F' ∧ ∀ m, ∀ v ∈ F, D Q m v ∈ F' := by
  let F' : Submodule ℂ V := ⨆ α : Fin 16, F.map (Q α)
  have hin : ∀ α, ∀ v ∈ F, Q α v ∈ F' := fun α v hv => Submodule.mem_iSup_of_mem α (Submodule.mem_map_of_mem hv)
  have hfm : ∀ α, FiniteDimensional ℂ (F.map (Q α)) := fun α => Module.Finite.map _ _
  refine ⟨F', Submodule.finiteDimensional_iSup _, fun j k _ _ w hw => ?_, fun m v hv => by rw [D_apply]; exact F'.add_mem (hin _ v hv) (F'.smul_mem _ (hin _ v hv))⟩
  by_cases hjk : j = k
  · rw [hjk, hz, LinearMap.zero_apply]; exact F'.zero_mem
  refine Submodule.iSup_induction _ (motive := fun w => J j k w ∈ F') hw ?_ ?_ ?_
  · rintro α _ ⟨v, hv, rfl⟩
    rw [hc j k hjk]
    exact F'.add_mem (hin α _ (hF j k trivial trivial v hv)) (F'.smul_mem _ (F'.sum_mem fun β _ => F'.smul_mem _ (hin β v hv)))
  · rw [map_zero]; exact F'.zero_mem
  · intro x y hx hy; rw [map_add]; exact F'.add_mem hx hy

/-- The product of five charges on a vector killed by all generators lies in a finite-dimensional stable space. -/
theorem five_finite {J : Fin 9 → Fin 9 → Module.End ℂ V} (hc : Covariant J Q) (hz : ∀ j, J j j = 0) {ψ : V} (hJ : ∀ j k, J j k ψ = 0) :
    ∃ F : Submodule ℂ V, FiniteDimensional ℂ F ∧ Stable J (fun _ => True) F ∧ five Q ψ ∈ F := by
  obtain ⟨F₀, f0, s0, m0⟩ : ∃ F : Submodule ℂ V, FiniteDimensional ℂ F ∧ Stable J (fun _ => True) F ∧ ψ ∈ F :=
    ⟨Submodule.span ℂ {ψ}, inferInstance, fun j k _ _ w hw => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [map_smul, hJ, smul_zero]; exact Submodule.zero_mem _, Submodule.mem_span_singleton_self ψ⟩
  obtain ⟨F₁, f1, s1, m1⟩ := enlarge_charges hc hz f0 s0
  obtain ⟨F₂, f2, s2, m2⟩ := enlarge_charges hc hz f1 s1
  obtain ⟨F₃, f3, s3, m3⟩ := enlarge_charges hc hz f2 s2
  obtain ⟨F₄, f4, s4, m4⟩ := enlarge_charges hc hz f3 s3
  obtain ⟨F₅, f5, s5, m5⟩ := enlarge_charges hc hz f4 s4
  exact ⟨F₅, f5, s5, m5 0 _ (m4 1 _ (m3 2 _ (m2 3 _ (m1 4 _ m0))))⟩
end Algebra

section Core

/-- The fermion operators of colour `0`. -/
def fermi (A : AlgebraData 2) (α : Fin 16) : Module.End ℂ (Fermion 2) := (A.theta α (0 : Fin 3)).toLinearMap

/-- The conditions on the fermion vector. -/
def Suitable (s : Fermion 2) : Prop := (∀ j k : Fin 9, j ≠ k → FCP.CoreEstimate.fiberQuadratic M j k s = 0) ∧ (∀ g : GaugeGroup 2, (G).fermion g s = s) ∧
  five (fermi M) s ≠ 0

theorem of_all {V : Type*} [AddCommGroup V] [Module ℂ V] {S : Submodule ℂ V} {P : V → Prop} (h : ∀ g : S, P g.val) {v : V} (hv : v ∈ S) : P v := h ⟨v, hv⟩

theorem squares {V : Type*} (A B P N : V → V) (g : V) (hP : ∀ v, P v = A v) (hN : ∀ v, N v = B v) (h : P (P g) = N (N g)) : A (A g) = B (B g) := by
  rw [hP, hP, hN, hN] at h; exact h

/-- Equal squares, for any algebra data and core vector on which the weighted squares depend only on the spinor norm. -/
theorem square_of_weighted (A : AlgebraData 2) (g : SmoothCore 2) (h : ∀ w z : SpinIndex → ℝ, FCP.BFSSSU2PhysicalDomainL6G2.spinorSquareNorm w = FCP.BFSSSU2PhysicalDomainL6G2.spinorSquareNorm z →
      FCP.BFSSSU2PhysicalDomainL6G3.sourceAllSpinorCharge A w (FCP.BFSSSU2PhysicalDomainL6G3.sourceAllSpinorCharge A w g) =
        FCP.BFSSSU2PhysicalDomainL6G3.sourceAllSpinorCharge A z (FCP.BFSSSU2PhysicalDomainL6G3.sourceAllSpinorCharge A z g)) (a b : SpinIndex) :
    A.charge a (A.charge a g) = A.charge b (A.charge b g) := by
  have hn : FCP.BFSSSU2PhysicalDomainL6G2.spinorSquareNorm (fun i => FCP.BFSSCSQE0a.basisSpinor a i + 0 * FCP.BFSSCSQE0a.basisSpinor b i) =
      FCP.BFSSSU2PhysicalDomainL6G2.spinorSquareNorm (fun i => FCP.BFSSCSQE0a.basisSpinor b i + 0 * FCP.BFSSCSQE0a.basisSpinor a i) := by
    unfold FCP.BFSSSU2PhysicalDomainL6G2.spinorSquareNorm
    simp [FCP.BFSSCSQE0a.basisSpinor]
  have e : ∀ (a b : SpinIndex) (g : SmoothCore 2), FCP.BFSSSU2PhysicalDomainL6G3.sourceAllSpinorCharge A (fun i => FCP.BFSSCSQE0a.basisSpinor a i + 0 * FCP.BFSSCSQE0a.basisSpinor b i) g =
      A.charge a g := fun a b g => by
    have h := FCP.MixedAnticommutators.charge_pair_apply A a b 0 g
    rw [Complex.ofReal_zero, zero_smul, add_zero] at h; exact h
  exact squares (V := SmoothCore 2) (A.charge a) (A.charge b)
    (FCP.BFSSSU2PhysicalDomainL6G3.sourceAllSpinorCharge A (fun i => FCP.BFSSCSQE0a.basisSpinor a i + 0 * FCP.BFSSCSQE0a.basisSpinor b i))
    (FCP.BFSSSU2PhysicalDomainL6G3.sourceAllSpinorCharge A (fun i => FCP.BFSSCSQE0a.basisSpinor b i + 0 * FCP.BFSSCSQE0a.basisSpinor a i)) g (e a b) (e b a) (h _ _ hn)

theorem square_core (a b : SpinIndex) (f : (G).invariantCore) : (M).charge a ((M).charge a f.val) = (M).charge b ((M).charge b f.val) :=
  square_of_weighted M f.val (fun w z hn => FCP.MixedAnticommutators.square_ext (FCP.BFSSSU2PhysicalDomainL6G3.sourceAllSpinorCharge M w)
    (FCP.BFSSSU2PhysicalDomainL6G3.sourceAllSpinorCharge M z) f.val (FCP.BFSSCSQE0b0.weightedSquarePoint w z hn f)) a b

theorem square_eq (a b : SpinIndex) {f : SmoothCore 2} (hf : f ∈ (G).invariantCore) : (M).charge a ((M).charge a f) = (M).charge b ((M).charge b f) :=
  of_all (P := fun f => (M).charge a ((M).charge a f) = (M).charge b ((M).charge b f)) (square_core a b) hf

theorem rot_zero (j : Fin 9) : rot M j j = 0 := by
  have h1 := (FCP.FrameField.rot_rotations M).anti j j
  have h2 : (2 : ℂ) • rot M j j = 0 := by rw [two_smul]; nth_rewrite 1 [h1]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

attribute [local irreducible] FCP.CoreRotation.rotation in
theorem covariant_of (A : AlgebraData 2) (hA : ∀ k, A.gamma k = FCP.BFSSGamma9.gamma k) {Q : Fin 16 → Module.End ℂ (SmoothCore 2)} (hQ : ∀ α f, A.charge α f = Q α f) :
    Covariant (rot A) Q := fun j k hjk α v => by
  have h := FCP.CoreRotation.rotation_charge_commutator A hjk α v
  unfold FCP.RotationAlgebra.spinorCombination at h
  simp only [hA, hQ] at h
  rw [rot_eq _ hjk]
  exact h

theorem covariant : Covariant (rot M) charges := covariant_of M (fun _ => rfl) fun _ _ => rfl

theorem anti_eq {a b : SpinIndex} (hab : a ≠ b) {f : SmoothCore 2} (hf : f ∈ (G).invariantCore) :
    (M).charge a ((M).charge b f) + (M).charge b ((M).charge a f) = 0 :=
  of_all (P := fun f => (M).charge a ((M).charge b f) + (M).charge b ((M).charge a f) = 0) (FCP.MixedAnticommutators.mixed_anticommutator hab) hf

set_option maxRecDepth 4096 in
/-- A highest-weight vector with `N ≥ 3` in a finite-dimensional stable space is heavy. -/
theorem heavy_of_eqs {o i a b a' b' : Fin 9} {v : SmoothCore 2} {w : ℂ} {N : ℝ} (hN : 3 ≤ N) (h5 : Eqs (rot M) o i a b a' b' w (N : ℂ) v)
    {F : Submodule ℂ (SmoothCore 2)} (hf : FiniteDimensional ℂ F) (hs : Stable (rot M) (fun _ => True) F) (hv : v ∈ F) : v ∈ heavy o i a b a' b' := by
  have hle : generated (rot M) (fun _ => True) {v} ≤ F := generated_le (Set.singleton_subset_iff.mpr hv) hs
  have hfin : FiniteDimensional ℂ (generated (rot M) (fun _ => True) {v}) := Submodule.finiteDimensional_of_le hle
  refine ⟨_, ⟨hfin, generated_stable _ _ _, fun U hU hUs h1 => ?_⟩, mem_generated _ _ _ rfl⟩
  obtain ⟨u, hu, hu0, k1, k2, k3⟩ := cyclic_meets coreToL2 coreToL2_injective rot_symmetric h5 hfin U hU hUs h1
  exact ⟨u, hu, hu0, w, N, hN, k1, k2, k3⟩

theorem mem_physical {o i a b a' b' : Fin 9} {f : SmoothCore 2} (h1 : f ∈ heavy o i a b a' b') (h2 : f ∈ (G).invariantCore) : f ∈ physical o i a b a' b' :=
  ⟨h1, h2⟩

theorem charges_mem : ∀ α, ∀ v ∈ (G).invariantCore, charges α v ∈ (G).invariantCore := fun α _ hv => charge_invariant α hv
theorem charges_apply (α : SpinIndex) (f : SmoothCore 2) : charges α f = (M).charge α f := rfl
theorem charges_anti : ∀ a b, a ≠ b → ∀ v ∈ (G).invariantCore, charges a (charges b v) + charges b (charges a v) = 0 := by
  intro a b hab v hv
  rw [charges_apply, charges_apply, charges_apply, charges_apply]
  exact anti_eq hab hv
theorem charges_square : ∀ a b, ∀ v ∈ (G).invariantCore, charges a (charges a v) = charges b (charges b v) := by
  intro a b v hv
  rw [charges_apply, charges_apply, charges_apply, charges_apply]
  exact square_eq a b hv

/-- The product of five charges keeps gauge invariance. -/
theorem five_invariant {ψ : SmoothCore 2} (hψ : ψ ∈ (G).invariantCore) : five charges ψ ∈ (G).invariantCore :=
  five_mem charges_mem hψ

/-- The highest-weight equations with `N = 3`. -/
theorem five_highest {ψ : SmoothCore 2} (hψ : ψ ∈ (G).invariantCore) (hJ : ∀ j k, rot M j k ψ = 0) :
    Eqs (rot M) 0 7 1 3 2 5 (3 / 2) ((3 : ℝ) : ℂ) (five charges ψ) := by
  rw [Complex.ofReal_ofNat]
  exact five_eqs covariant hJ (repeated charges_mem charges_anti charges_square hψ)

/-- **The product of five charges on a rotation-invariant function is heavy**, if it is not zero. -/
theorem five_physical {ψ : SmoothCore 2} (hψ : ψ ∈ (G).invariantCore) (hJ : ∀ j k, rot M j k ψ = 0) : five charges ψ ∈ physical 0 7 1 3 2 5 := by
  obtain ⟨F, hf, hs, hin⟩ := five_finite covariant rot_zero hJ
  have h1 := heavy_of_eqs (le_refl 3) (five_highest hψ hJ) hf hs hin
  exact mem_physical h1 (five_invariant hψ)
end Core

#print axioms repeated
#print axioms square_eq
#print axioms five_physical
end
end FCP.SingletWitness
