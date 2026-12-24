import OriginalEigenvectors
import PhysicalNonzero

/-! LOCAL CANDIDATE, not qualified. Eigenvectors of the original Hamiltonian.

`H` is the upstream self-adjoint operator `originalMinimalPhysicalNormalizedHamiltonian` on the gauge-invariant space. `D` is the space of gauge-invariant core
functions built from rotation types with `N ≥ 3`, and `S` its closure in `L²`. Then the eigenvectors of `H` that lie in `S` span a dense subspace of `S`. There are
infinitely many eigenvalues on `S`; all are positive, there is a smallest one, each has finite multiplicity in `S`, and finitely many lie below any bound.

So `H` has normalizable eigenvectors of positive energy. Nothing is said about the part of the space orthogonal to `S` (types with `λ₂ + λ₃ ≤ 2`): the smallest
eigenvalue on `S` is not a gap and not the ground-state energy of `H`, and no zero-energy state is found or excluded. -/
set_option autoImplicit false

namespace FCP.PhysicalSpectrum
noncomputable section
open MeasureTheory Filter Topology OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.FormSpectrum FCP.HeavySpectrum FCP.HeavySpace FCP.HeavySplit FCP.OriginalEigenvectors FCP.PhysicalNonzero
open FCP.BFSSSU2PhysicalDomainL6H5E8BE

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData

section Abstract
variable {V E κ : Type*} [Fintype κ] [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {e : V →ₗ[ℂ] E} {Q : κ → Module.End ℂ V} {D D' : Submodule ℂ V}

/-- **Eigenvectors for `D` are the eigenvectors for `D'` in the closure of `D`.** -/
theorem eig_eq (hc : IsCompactOperator (emb e Q D)) (h : ∀ l, eig e Q D l ≤ eig e Q D' l) (l : ℝ) : eig e Q D l = eig e Q D' l ⊓ (D.map e).topologicalClosure := by
  refine le_antisymm (le_inf (h l) (eig_le_closure l)) fun u hu => ?_
  have := eig_finite hc l
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := eig e Q D l) u
  have hq1 : q ∈ eig e Q D' l := by
    have h1 := Submodule.sub_mem _ hu.1 (h l hp)
    rwa [add_sub_cancel_left] at h1
  have hq2 : q ∈ (⨆ l : ℝ, eig e Q D l).topologicalClosure := by
    have h1 := Submodule.sub_mem _ hu.2 (eig_le_closure l hp)
    rw [eig_complete hc]
    rwa [add_sub_cancel_left] at h1
  have hq3 : q ∈ (⨆ l : ℝ, eig e Q D l)ᗮ := by
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro l'
    by_cases hl : l' = l
    · rw [hl]; exact hq
    · exact (Submodule.mem_orthogonal _ _).mpr fun v hv => eig_orthogonal hl (h l' hv) hq1
  rw [← Submodule.orthogonal_closure] at hq3
  have hq0 : q = 0 := inner_self_eq_zero.mp (((Submodule.mem_orthogonal _ _).mp hq3 q hq2 : inner ℂ q q = 0))
  rw [hq0, add_zero]; exact hp

/-- Infinitely many eigenvalues, if `D` is infinite dimensional. -/
theorem eig_infinite (he : Function.Injective e) (hc : IsCompactOperator (emb e Q D)) (hD : ¬ FiniteDimensional ℂ D) : {l : ℝ | eig e Q D l ≠ ⊥}.Infinite := fun hf => hD (by
  have h1 : (⨆ l : ℝ, eig e Q D l) = ⨆ l : {l : ℝ | eig e Q D l ≠ ⊥}, eig e Q D l := by
    refine le_antisymm (iSup_le fun l => ?_) (iSup_le fun l => le_iSup (fun l => eig e Q D l) (l : ℝ))
    by_cases h : eig e Q D l = ⊥
    · rw [h]; exact bot_le
    · exact le_iSup (fun l : {l : ℝ | eig e Q D l ≠ ⊥} => eig e Q D l) ⟨l, h⟩
  have := hf.to_subtype
  have h2 : ∀ l, FiniteDimensional ℂ (eig e Q D l) := eig_finite hc
  have h3 : FiniteDimensional ℂ (⨆ l : ℝ, eig e Q D l : Submodule ℂ E) := by rw [h1]; exact Submodule.finiteDimensional_iSup _
  have h4 : D.map e ≤ ⨆ l : ℝ, eig e Q D l := by
    rw [← (Submodule.closed_of_finiteDimensional (⨆ l : ℝ, eig e Q D l)).submodule_topologicalClosure_eq, eig_complete hc]
    exact Submodule.le_topologicalClosure _
  have h5 : FiniteDimensional ℂ (D.map e) := Submodule.finiteDimensional_of_le h4
  exact (Submodule.equivMapOfInjective e he D).symm.finiteDimensional)
end Abstract

variable {o i a b a' b' : Fin 9}

theorem charges_eq : charges = chargeEnd M := rfl

/-- Heavy eigenvectors are eigenvectors of the form closed from the whole gauge-invariant core. -/
theorem physical_eig_le (l : ℝ) : eig (coreToL2 (N := 2)) charges (physical o i a b a' b') l ≤ eig (coreToL2 (N := 2)) charges (G).invariantCore l := by
  refine eig_le inf_le_right (fun φ hφ => ?_) l
  obtain ⟨ψ, h1, h2, h3, h4⟩ := FCP.Approximation.exists_approximation φ
  refine ⟨ψ, fun n => ?_, h3, h4⟩
  obtain ⟨f, hf, g, h5, h6⟩ := heavy_split (o := o) (i := i) (a := a) (b := b) (a' := a') (b' := b') (h1 n) (h2 hφ n)
  exact ⟨f, hf, g, h5, fun k hk => h6 k hk.1⟩

/-- Compactness on the gauge-invariant heavy functions. -/
theorem physical_compact (hax : FCP.FrozenForm.Axes o a b a' b') (hio : i ≠ o) :
    IsCompactOperator (emb (coreToL2 (N := 2)) charges (physical o i a b a' b')) := by
  refine emb_compact _ _ _ ((heavy_totallyBounded hax hio 1 2).subset ?_)
  rintro _ ⟨f, ⟨h1, h2, h3⟩, rfl⟩
  refine ⟨f, ⟨h1.1, ?_, ?_⟩, rfl⟩
  · have h4 : (M).coreForm f = 1 / 16 * ∑ α : SpinIndex, ‖coreToL2 (charges α f)‖ ^ 2 := rfl
    rw [h4]; linarith
  · rw [← coreToL2_norm_sq]; linarith

/-- `u` is an eigenvector (or zero) of the original Hamiltonian with eigenvalue `l`. -/
def IsEigen (l : ℝ) (u : FullL2 2) : Prop := ∃ x : (originalMinimalPhysicalNormalizedHamiltonian M G).domain, ((x : (G).physicalSpace) : FullL2 2) = u ∧
  originalMinimalPhysicalNormalizedHamiltonian M G x = (l : ℂ) • (x : (G).physicalSpace)

/-- **Eigenvectors of the original Hamiltonian in the heavy sector.** -/
theorem physical_spectrum (o i a b a' b' : Fin 9) (hn : [o, i, a, b, a', b'].Nodup) : ∃ D : Submodule ℂ (SmoothCore 2),
    (∀ f, f ∈ D ↔ FCP.HeavySector.InD o i a b a' b' f ∧ f ∈ (G).invariantCore) ∧ ¬ FiniteDimensional ℂ D ∧
    ∃ E : ℝ → Submodule ℂ (FullL2 2), (∀ l u, u ∈ E l ↔ IsEigen l u ∧ u ∈ (D.map coreToL2).topologicalClosure) ∧
      (⨆ l, E l).topologicalClosure = (D.map coreToL2).topologicalClosure ∧ (∀ l, FiniteDimensional ℂ (E l)) ∧
      {l | E l ≠ ⊥}.Infinite ∧ (∀ L : ℝ, {l | l ≤ L ∧ E l ≠ ⊥}.Finite) ∧ ∃ l₀ : ℝ, 0 < l₀ ∧ E l₀ ≠ ⊥ ∧ ∀ l, E l ≠ ⊥ → l₀ ≤ l := by
  have hn' := hn
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hn'
  obtain ⟨⟨oi, oa, ob, oa', ob'⟩, -, ⟨ab, aa', ab'⟩, ⟨ba', bb'⟩, a'b'⟩ := hn'
  have hax : FCP.FrozenForm.Axes o a b a' b' := ⟨by simp [oa, ob, oa', ob', ab, aa', ab', ba', bb', a'b']⟩
  have hc := physical_compact hax (Ne.symm oi)
  have hinf := physical_infinite hn
  have hle : ∀ f, f ∈ physical o i a b a' b' → f ∈ heavy o i a b a' b' := fun f hf => hf.1
  obtain ⟨ε, hε, h4⟩ := heavy_positive hax (Ne.symm oi)
  have hge : ∀ l, eig (coreToL2 (N := 2)) charges (physical o i a b a' b') l ≠ ⊥ → ε ≤ l := fun l hl => eig_ge (fun f hf => h4 f (hle f hf)) hl
  have h5 := eig_infinite FCP.TypeStates.coreToL2_injective hc hinf
  refine ⟨physical o i a b a' b', fun f => and_congr_left fun _ => FCP.HeavySector.inD_iff hn f, hinf, eig (coreToL2 (N := 2)) charges (physical o i a b a' b'),
    fun l u => ?_, eig_complete hc, eig_finite hc, h5, eig_discrete hc, ?_⟩
  · rw [eig_eq hc physical_eig_le l]
    exact and_congr_left fun _ => eig_iff_hamiltonian M G l u
  · obtain ⟨L, hL⟩ := h5.nonempty
    obtain ⟨l₀, ⟨hl1, hl2⟩, hmin⟩ := Set.exists_min_image _ id (eig_discrete hc L) ⟨L, le_refl L, hL⟩
    refine ⟨l₀, lt_of_lt_of_le hε (hge l₀ hl2), hl2, fun l hl => ?_⟩
    by_cases h8 : l ≤ L
    · exact hmin l ⟨h8, hl⟩
    · exact hl1.trans (not_le.mp h8).le

/-- **The original Hamiltonian has normalizable eigenvectors, with infinitely many positive eigenvalues, unbounded above.** -/
theorem exists_eigenvectors (L : ℝ) : ∃ l : ℝ, L < l ∧ 0 < l ∧ ∃ u : FullL2 2, u ≠ 0 ∧ IsEigen l u := by
  obtain ⟨D, -, -, E, h1, -, -, h2, h3, l₀, h4, -, h5⟩ := physical_spectrum 0 1 2 3 4 5 (by decide)
  obtain ⟨l, hl, hl'⟩ := h2.exists_notMem_finite (h3 L)
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hl
  exact ⟨l, not_le.mp fun h => hl' ⟨h, hl⟩, h4.trans_le (h5 l hl), u, hu0, ((h1 l u).mp hu).1⟩

#print axioms eig_eq
#print axioms physical_spectrum
#print axioms exists_eigenvectors
end
end FCP.PhysicalSpectrum
