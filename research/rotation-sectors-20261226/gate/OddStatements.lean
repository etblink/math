import OddTarget

/-! DRAFT for a qualification contract, not qualified. The statements about odd `ℓ` with their definitions written out. No mathematics is added.

`H₀` is the original relative SU(2) Hamiltonian on the gauge-invariant states `P₀`; `J i j` is the generator of rotations in the plane `(i, j)` on smooth compactly supported functions; `toL2` is the inclusion into `L²`. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.OddStatements
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.ReducedSpectrum FCP.OddTarget FCP.OddLevel FCP.PhysicalSpectrum
open FCP.BFSSSU2PhysicalDomainL6H5E8BE

local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData
local notation "P₀" => FCP.BFSSSU2GaugeG4J.pairedGaugeData.physicalSpace
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian FCP.BFSSSU2GaugeG1A.pairedAlgebraData FCP.BFSSSU2GaugeG4J.pairedGaugeData
local notation "J" => FCP.SliceTypeBound.rot FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "toL2" => coreToL2 (N := 2)

section Unfold
theorem meets_iff {V : Type*} [AddCommGroup V] [Module ℂ V] (T : Fin 9 → Fin 9 → Module.End ℂ V) (ℓ : {ℓ : ℤ // Odd ℓ}) (W : Submodule ℂ V) : FCP.HeavySplit.Meets T (single T ℓ) W ↔
    ∀ U : Submodule ℂ V, U ≤ W → (∀ i j, ∀ w ∈ U, T i j w ∈ U) → U ≠ ⊥ → ∃ v ∈ U, v ≠ 0 ∧ T 8 7 v = ((ℓ : ℤ) : ℂ) • v ∧
      (∀ k, k ≠ 8 → k ≠ 7 → T 8 k v = (-Complex.I) • T 7 k v) ∧ ∀ i j, i ≠ 8 → i ≠ 7 → j ≠ 8 → j ≠ 7 → T i j v = 0 := by
  refine forall_congr' fun U => forall_congr' fun _ => ⟨fun h hs h0 => ?_, fun h hs h0 => ?_⟩
  · obtain ⟨v, h1, h2, _, h3⟩ := h (fun i j _ _ w hw => hs i j w hw) h0
    exact ⟨v, h1, h2, (single_iff _ ℓ v).mp h3⟩
  · obtain ⟨v, h1, h2, h3⟩ := h (fun i j w hw => hs i j trivial trivial w hw) h0
    exact ⟨v, h1, h2, (), (single_iff _ ℓ v).mpr h3⟩

theorem stable_iff {V : Type*} [AddCommGroup V] [Module ℂ V] (T : Fin 9 → Fin 9 → Module.End ℂ V) (W : Submodule ℂ V) : FCP.WeightRestriction.Stable T (fun _ => True) W ↔ ∀ i j, ∀ w ∈ W, T i j w ∈ W :=
  ⟨fun h i j w hw => h i j trivial trivial w hw, fun h i j _ _ w hw => h i j w hw⟩

theorem weak_iff {V E : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℂ E] (T : Fin 9 → Fin 9 → Module.End ℂ V) (e : V →ₗ[ℂ] E) (w : ℂ) (u : E) : WeakHW T e w u ↔ (∀ φ, inner ℂ (e (T 8 7 φ)) u = w * inner ℂ (e φ) u) ∧
    (∀ k, k ≠ 8 → k ≠ 7 → ∀ φ, inner ℂ (e (T 8 k φ)) u = (-Complex.I) * inner ℂ (e (T 7 k φ)) u) ∧ ∀ i j, i ≠ 8 → i ≠ 7 → j ≠ 8 → j ≠ 7 → ∀ φ, inner ℂ (e (T i j φ)) u = 0 := Iff.rfl

theorem values {K : Type*} [AddCommGroup K] [Module ℂ K] {E : ℝ → Submodule ℂ K} {S : Submodule ℂ K} {P : ℝ → K → Prop} (key : ∀ l u, u ∈ E l ↔ P l u ∧ u ∈ S) {Z : Set ℂ} (hZ : Z = {z : ℂ | ∃ l : ℝ, z = l ∧ E l ≠ ⊥})
    (h1 : {l | E l ≠ ⊥}.Infinite) (h2 : ∀ L : ℝ, {l | l ≤ L ∧ E l ≠ ⊥}.Finite) (h3 : ∃ ε > 0, ∀ l, E l ≠ ⊥ → ε ≤ l) :
    ∃ Λ : Set ℝ, (∀ l, l ∈ Λ ↔ ∃ u ∈ S, u ≠ 0 ∧ P l u) ∧ Z = {z : ℂ | ∃ l ∈ Λ, z = (l : ℝ)} ∧ Λ.Infinite ∧ (∀ L, {l ∈ Λ | l ≤ L}.Finite) ∧ ∃ ε > 0, ∀ l ∈ Λ, ε ≤ l := by
  refine ⟨{l | E l ≠ ⊥}, fun l => ?_, ?_, h1, fun L => (h2 L).subset fun l h => ⟨h.2, h.1⟩, h3⟩
  · exact (Submodule.ne_bot_iff _).trans ⟨fun ⟨u, a, b⟩ => ⟨u, ((key l u).mp a).2, b, ((key l u).mp a).1⟩, fun ⟨u, a, b, c⟩ => ⟨u, (key l u).mpr ⟨c, a⟩, b⟩⟩
  · rw [hZ]; ext z; exact ⟨fun ⟨l, a, b⟩ => ⟨l, b, a⟩, fun ⟨l, a, b⟩ => ⟨l, b, a⟩⟩
end Unfold

variable (ℓ : {ℓ : ℤ // Odd ℓ})

/-- The core functions: gauge invariant, and in a finite-dimensional rotation-stable space every nonzero stable subspace of which contains a nonzero highest-weight vector of type `(ℓ,0,0,0)`. -/
theorem mem_core (f : SmoothCore 2) : f ∈ phys ℓ ↔ (∃ W : Submodule ℂ (SmoothCore 2), FiniteDimensional ℂ W ∧ (∀ i j, ∀ w ∈ W, J i j w ∈ W) ∧
    (∀ U : Submodule ℂ (SmoothCore 2), U ≤ W → (∀ i j, ∀ w ∈ U, J i j w ∈ U) → U ≠ ⊥ → ∃ v ∈ U, v ≠ 0 ∧ J 8 7 v = ((ℓ : ℤ) : ℂ) • v ∧
      (∀ k, k ≠ 8 → k ≠ 7 → J 8 k v = (-Complex.I) • J 7 k v) ∧ ∀ i j, i ≠ 8 → i ≠ 7 → j ≠ 8 → j ≠ 7 → J i j v = 0) ∧ f ∈ W) ∧ f ∈ (G).invariantCore := by
  have h : f ∈ phys ℓ ↔ f ∈ level ℓ ∧ f ∈ (G).invariantCore := Iff.rfl
  rw [h, level_iff]
  simp only [meets_iff, stable_iff]

/-- The space: the closure in `L²` of the core functions. -/
theorem mem_space (u : P₀) : u ∈ S ℓ ↔ (u : FullL2 2) ∈ closure (toL2 '' {f | f ∈ phys ℓ}) := mem_S ℓ u

/-- **T1.** The core functions of each positive odd `ℓ` form an infinite-dimensional space. -/
theorem T1 (hp : 0 < (ℓ : ℤ)) : ¬ FiniteDimensional ℂ (phys ℓ) := phys_infinite ℓ hp

/-- **T2.** Every gauge-invariant state satisfying the highest-weight equations weakly is in the space. -/
theorem T2 (u : P₀) (h1 : ∀ φ, inner ℂ (toL2 (J 8 7 φ)) (u : FullL2 2) = ((ℓ : ℤ) : ℂ) * inner ℂ (toL2 φ) (u : FullL2 2))
    (h2 : ∀ k, k ≠ 8 → k ≠ 7 → ∀ φ, inner ℂ (toL2 (J 8 k φ)) (u : FullL2 2) = (-Complex.I) * inner ℂ (toL2 (J 7 k φ)) (u : FullL2 2))
    (h3 : ∀ i j, i ≠ 8 → i ≠ 7 → j ≠ 8 → j ≠ 7 → ∀ φ, inner ℂ (toL2 (J i j φ)) (u : FullL2 2) = 0) : u ∈ S ℓ := weak_mem ℓ u ((weak_iff _ _ _ _).mpr ⟨h1, h2, h3⟩)

/-- **T3.** The space is stable under all rotations. -/
theorem T3 (g : FCP.BFSSP3AuxHardyG18HBD33.PairedRotationGroup) {u : P₀} (hu : u ∈ S ℓ) : FCP.PartialWaves.actP g u ∈ S ℓ := S_rotation ℓ g hu

/-- **T4.** It is the range of an orthogonal projection that commutes with `H₀`. -/
theorem T4 : (∀ u, proj ℓ u = u ↔ u ∈ S ℓ) ∧ (∀ u, proj ℓ u ∈ S ℓ) ∧ (∀ u w, inner ℂ (proj ℓ u) w = inner ℂ u (proj ℓ w)) ∧ ∀ u : (H₀).domain, ∃ w : (H₀).domain, (w : P₀) = proj ℓ u ∧ H₀ w = proj ℓ (H₀ u) :=
  ⟨proj_iff ℓ, fun u => (proj_iff ℓ _).mp (FCP.EigenSplit.pr_idem u), proj_symm ℓ, proj_commutes ℓ⟩

/-- **T5.** The restriction is self-adjoint. -/
theorem T5 : IsSelfAdjoint (Hodd ℓ) := Hodd_selfAdjoint ℓ

/-- **T6. Purely discrete, positive spectrum.** The spectrum of the restriction, as a set of complex numbers, is the set `Λ` of the eigenvalues of `H₀` with an eigenvector in the space. `Λ` is infinite, has finitely many elements below any bound, and is bounded below by some `ε > 0`. -/
theorem T6 (hp : 0 < (ℓ : ℤ)) : ∃ Λ : Set ℝ, (∀ l, l ∈ Λ ↔ ∃ u ∈ S ℓ, u ≠ 0 ∧ IsEigen l (u : FullL2 2)) ∧ spectrumSet (Hodd ℓ) = {z : ℂ | ∃ l ∈ Λ, z = (l : ℝ)} ∧ Λ.Infinite ∧ (∀ L, {l ∈ Λ | l ≤ L}.Finite) ∧ ∃ ε > 0, ∀ l ∈ Λ, ε ≤ l :=
  values (mem_F ℓ) (Hodd_spectrum ℓ) (F_infinite ℓ hp) (F_discrete ℓ) (F_positive ℓ)

/-- **T7.** Finite multiplicities, and the eigenvectors span a dense subspace. -/
theorem T7 : ∃ E : ℝ → Submodule ℂ P₀, (∀ l u, u ∈ E l ↔ IsEigen l (u : FullL2 2) ∧ u ∈ S ℓ) ∧ (∀ l, FiniteDimensional ℂ (E l)) ∧ (⨆ l, E l).topologicalClosure = S ℓ := ⟨F ℓ, mem_F ℓ, F_finite ℓ, span_eq ℓ⟩

#print axioms mem_core
#print axioms mem_space
#print axioms T1
#print axioms T2
#print axioms T3
#print axioms T4
#print axioms T5
#print axioms T6
#print axioms T7
end
end FCP.OddStatements
