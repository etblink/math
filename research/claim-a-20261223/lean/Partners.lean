import PhysicalSpectrum
import ClosedMultiplet

/-! LOCAL CANDIDATE, not qualified. Superpartners of heavy eigenvectors.

Each closed charge commutes with `H`, so it maps eigenvectors of `H` to eigenvectors with the same eigenvalue. The partners of a heavy eigenvector may have rotation
types that are not heavy. `partner`: if some product of charges, applied to a gauge-invariant core function `φ`, is not orthogonal to the heavy sector, then `φ` is not
orthogonal to the eigenvectors of `H` with positive eigenvalue. `partner_light`: if `φ` is orthogonal to the heavy functions, there is such an eigenvector orthogonal to all of them.
`partner_singlet`: if `φ` is rotation invariant, there is a rotation-invariant one.

These are implications. No `φ` with the required property is exhibited here. Nothing about zero energy. -/
set_option autoImplicit false

namespace FCP.Partners
noncomputable section
open Filter Topology OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.FormSpectrum FCP.HeavySpectrum FCP.HeavySpace FCP.HeavySplit FCP.PhysicalSpectrum FCP.OriginalEigenvectors
open FCP.BFSSSU2PhysicalDomainL6H5E8AU FCP.BFSSSU2PhysicalDomainL6H5E8AY FCP.BFSSSU2PhysicalDomainL6H5E8BE

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData

section Abstract
variable {V E κ : Type*} [Fintype κ] [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {e : V →ₗ[ℂ] E} {Q : κ → Module.End ℂ V} {D : Submodule ℂ V}

omit [Fintype κ] in
/-- Symmetric charges on the closed graph. -/
theorem graph_adjoint (hs : ∀ α f g, inner ℂ (e (Q α f)) (e g) = inner ℂ (e f) (e (Q α g))) {q : E × (κ → E)} (hq : q ∈ pairGraph e Q D) (α : κ) (φ : V) :
    inner ℂ (e (Q α φ)) q.1 = inner ℂ (e φ) (q.2 α) :=
  pair_induction (e := e) (Q := Q) (D := D) (p := fun q => inner ℂ (e (Q α φ)) q.1 = inner ℂ (e φ) (q.2 α)) (isClosed_eq (by fun_prop) (by fun_prop))
    (fun f _ => hs α φ f) hq

/-- A product of charges. -/
def word (Q : κ → Module.End ℂ V) : List κ → V → V
  | [], v => v
  | α :: w, v => Q α (word Q w v)

omit [Fintype κ] in
/-- Moving a product of charges to an eigenvector. -/
theorem word_adjoint {K : Submodule ℂ E} (hK : ∀ α, ∀ u ∈ K, ∃ u' ∈ K, ∀ φ ∈ D, inner ℂ (e (Q α φ)) u = inner ℂ (e φ) u') (hD : ∀ α, ∀ φ ∈ D, Q α φ ∈ D)
    (w : List κ) : (∀ φ ∈ D, word Q w φ ∈ D) ∧ ∀ u ∈ K, ∃ u' ∈ K, ∀ φ ∈ D, inner ℂ (e (word Q w φ)) u = inner ℂ (e φ) u' := by
  induction w with
  | nil => exact ⟨fun φ hφ => hφ, fun u hu => ⟨u, hu, fun φ _ => rfl⟩⟩
  | cons α w ih =>
    refine ⟨fun φ hφ => hD α _ (ih.1 φ hφ), fun u hu => ?_⟩
    obtain ⟨u₁, h1, h2⟩ := hK α u hu
    obtain ⟨u₂, h3, h4⟩ := ih.2 u₁ h1
    exact ⟨u₂, h3, fun φ hφ => (h2 _ (ih.1 φ hφ)).trans (h4 φ hφ)⟩

/-- A vector not orthogonal to `h ∈ D₀` is not orthogonal to some eigenvector. -/
theorem exists_eigenvector [CompleteSpace E] {D₀ : Submodule ℂ V} (hc : IsCompactOperator (emb e Q D₀)) {x : E} {h : V} (hh : h ∈ D₀) (hx : inner ℂ x (e h) ≠ (0 : ℂ)) :
    ∃ l : ℝ, ∃ u ∈ eig e Q D₀ l, inner ℂ x u ≠ (0 : ℂ) := by
  by_contra hno
  push Not at hno
  have h1 : (⨆ l : ℝ, eig e Q D₀ l) ≤ (Submodule.span ℂ {x})ᗮ := iSup_le fun l u hu => Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hno l u hu)
  have h2 : e h ∈ (⨆ l : ℝ, eig e Q D₀ l).topologicalClosure := by
    rw [eig_complete hc]; exact Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem hh)
  exact hx (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (Submodule.topologicalClosure_minimal _ h1 (Submodule.isClosed_orthogonal _) h2))

/-- Removing the heavy part of an eigenvector. -/
theorem eigenvector_split [CompleteSpace E] {D₀ : Submodule ℂ V} (hc : IsCompactOperator (emb e Q D₀)) (hle : ∀ l, eig e Q D₀ l ≤ eig e Q D l) {l : ℝ} {u : E}
    (hu : u ∈ eig e Q D l) : ∃ p ∈ eig e Q D₀ l, u - p ∈ eig e Q D l ∧ ∀ h ∈ D₀, inner ℂ (e h) (u - p) = (0 : ℂ) := by
  have := eig_finite hc l
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := eig e Q D₀ l) u
  have hq1 : q ∈ eig e Q D l := by
    have h1 := Submodule.sub_mem _ hu (hle l hp)
    rwa [add_sub_cancel_left] at h1
  refine ⟨p, hp, by rwa [add_sub_cancel_left], fun h hh => ?_⟩
  rw [add_sub_cancel_left]
  have hq3 : q ∈ (⨆ l : ℝ, eig e Q D₀ l)ᗮ := by
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro l'
    by_cases hl : l' = l
    · rw [hl]; exact hq
    · exact (Submodule.mem_orthogonal _ _).mpr fun v hv => eig_orthogonal hl (hle l' hv) hq1
  rw [← Submodule.orthogonal_closure, eig_complete hc] at hq3
  exact (Submodule.mem_orthogonal _ _).mp hq3 _ (Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem hh))
end Abstract

/-- Eigenvectors of `H`, as a subspace of `L²`. -/
def eigenvectors (l : ℝ) : Submodule ℂ (FullL2 2) := eig (coreToL2 (N := 2)) charges (G).invariantCore l

theorem mem_eigenvectors (l : ℝ) (u : FullL2 2) : u ∈ eigenvectors l ↔ IsEigen l u := eig_iff_hamiltonian M G l u

/-- **A charge maps eigenvectors to eigenvectors.** -/
theorem charge_step (l : ℝ) (α : SpinIndex) : ∀ u ∈ eigenvectors l, ∃ u' ∈ eigenvectors l, ∀ φ ∈ (G).invariantCore,
    inner ℂ (coreToL2 (charges α φ)) u = inner ℂ (coreToL2 φ) u' := fun u hu => by
  obtain ⟨x, rfl, hx⟩ := (mem_eigenvectors l u).mp hu
  have hd := FCP.BFSSCSQF2.source_hamiltonian_domain_le M G x.2
  let v : (originalMinimalPhysicalHilbertChargeColumn M G).domain := ⟨x, hd⟩
  have h1 : (x : (G).physicalSpace) ∈ FCP.ClosedMultiplet.eigenspace (originalMinimalPhysicalNormalizedHamiltonian M G) (l : ℂ) :=
    FCP.ClosedMultiplet.mem_eigenspace.mpr ⟨x.2, hx⟩
  have h2 := FCP.ClosedMultiplet.eigenvector_step (FCP.BFSSCSQF2.paired_native_common_square α) h1 (FCP.BFSSCSQF1.pairedIndividualInput α v).2
  obtain ⟨h3, h4⟩ := FCP.ClosedMultiplet.mem_eigenspace.mp h2
  refine ⟨_, (mem_eigenvectors l _).mpr ⟨⟨_, h3⟩, rfl, h4⟩, fun φ _ => ?_⟩
  have h5 := column_graph M G v
  rw [graph_eq] at h5
  have h6 := graph_adjoint (e := coreToL2 (N := 2)) (Q := chargeEnd M) (D := (G).invariantCore) (fun α f g => (M).charge_symmetric α f g) h5 α φ
  refine h6.trans ?_
  exact congrArg (fun z => inner ℂ (coreToL2 φ) z) (FCP.BFSSCSQF1.paired_native_output α v)

variable {o i a b a' b' : Fin 9}

/-- **Partners.** -/
theorem partner (hax : FCP.FrozenForm.Axes o a b a' b') (hio : i ≠ o) (w : List SpinIndex) {φ : SmoothCore 2} (hφ : φ ∈ (G).invariantCore) {h : SmoothCore 2}
    (hh : h ∈ physical o i a b a' b') (hw : inner ℂ (coreToL2 (word charges w φ)) (coreToL2 h) ≠ (0 : ℂ)) :
    ∃ l : ℝ, 0 < l ∧ ∃ u ∈ eigenvectors l, inner ℂ (coreToL2 φ) u ≠ (0 : ℂ) := by
  have hc := physical_compact hax hio
  obtain ⟨ε, hε, h4⟩ := heavy_positive hax hio
  have hle : ∀ f, f ∈ physical o i a b a' b' → f ∈ heavy o i a b a' b' := fun f hf => hf.1
  obtain ⟨l, u, hu, hne⟩ := exists_eigenvector hc hh hw
  have hl : 0 < l := hε.trans_le (eig_ge (fun f hf => h4 f (hle f hf)) fun h0 => hne (by
    have h1 : u ∈ (⊥ : Submodule ℂ (FullL2 2)) := h0 ▸ hu
    rw [(Submodule.mem_bot ℂ).mp h1, inner_zero_right]))
  obtain ⟨u', hu', h5⟩ := (word_adjoint (e := coreToL2 (N := 2)) (Q := charges) (D := (G).invariantCore) (charge_step l) (fun α φ hφ => charge_invariant α hφ) w).2 u
    (physical_eig_le l hu)
  exact ⟨l, hl, u', hu', by rw [← h5 φ hφ]; exact hne⟩

/-- **Light partners:** an eigenvector orthogonal to every gauge-invariant heavy function. -/
theorem partner_light (hax : FCP.FrozenForm.Axes o a b a' b') (hio : i ≠ o) (w : List SpinIndex) {φ : SmoothCore 2} (hφ : φ ∈ (G).invariantCore)
    (hl : ∀ h ∈ physical o i a b a' b', inner ℂ (coreToL2 φ) (coreToL2 h) = (0 : ℂ)) {h : SmoothCore 2}
    (hh : h ∈ physical o i a b a' b') (hw : inner ℂ (coreToL2 (word charges w φ)) (coreToL2 h) ≠ (0 : ℂ)) :
    ∃ l : ℝ, 0 < l ∧ ∃ u : FullL2 2, u ≠ 0 ∧ IsEigen l u ∧ ∀ h ∈ physical o i a b a' b', inner ℂ (coreToL2 h) u = (0 : ℂ) := by
  have hc := physical_compact hax hio
  obtain ⟨l, hl0, u, hu, hne⟩ := partner hax hio w hφ hh hw
  obtain ⟨p, hp, h1, h2⟩ := eigenvector_split hc physical_eig_le hu
  refine ⟨l, hl0, u - p, fun h0 => hne ?_, (mem_eigenvectors l _).mp h1, h2⟩
  -- otherwise `u` is heavy, and `φ` is orthogonal to it
  have h3 : u ∈ ((physical o i a b a' b').map coreToL2).topologicalClosure := by rw [sub_eq_zero.mp h0]; exact eig_le_closure l hp
  have h4 : (physical o i a b a' b').map coreToL2 ≤ (Submodule.span ℂ {coreToL2 φ})ᗮ := by
    rintro _ ⟨k, hk, rfl⟩; exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hl k hk)
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (Submodule.topologicalClosure_minimal _ h4 (Submodule.isClosed_orthogonal _) h3)

/-- The rotation average of an eigenvector is an eigenvector. -/
theorem average_eigen {l : ℝ} {u : FullL2 2} (hu : IsEigen l u) : IsEigen l (FCP.BFSSP3AuxHardyG18HBD33.pairedRotationHaarProjection u) := by
  obtain ⟨x, rfl, hx⟩ := hu
  obtain ⟨v, hv⟩ := FCP.BFSSP3AuxHardyG18HBD33.pairedRotationHaarProjection_physicalHamiltonian x
  have h1 := congrArg Prod.fst hv
  have h2 := congrArg Prod.snd hv
  refine ⟨v, h1, Subtype.ext ?_⟩
  refine h2.trans ?_
  rw [hx]
  refine (map_smul _ (l : ℂ) ((x : (G).physicalSpace) : FullL2 2)).trans ?_
  exact congrArg (fun z => (l : ℂ) • z) h1.symm

/-- **Rotation-invariant partners.** -/
theorem partner_singlet (hax : FCP.FrozenForm.Axes o a b a' b') (hio : i ≠ o) (w : List SpinIndex) {φ : SmoothCore 2} (hφ : φ ∈ (G).invariantCore)
    (hr : FCP.BFSSP3AuxHardyG18HBD33.pairedRotationHaarProjection (coreToL2 φ) = coreToL2 φ) {h : SmoothCore 2}
    (hh : h ∈ physical o i a b a' b') (hw : inner ℂ (coreToL2 (word charges w φ)) (coreToL2 h) ≠ (0 : ℂ)) :
    ∃ l : ℝ, 0 < l ∧ ∃ u : FullL2 2, u ≠ 0 ∧ IsEigen l u ∧ FCP.BFSSP3AuxHardyG18HBD33.pairedRotationHaarProjection u = u := by
  obtain ⟨l, hl0, u, hu, hne⟩ := partner hax hio w hφ hh hw
  refine ⟨l, hl0, _, fun h0 => hne ?_, average_eigen ((mem_eigenvectors l u).mp hu), FCP.BFSSP3AuxHardyG18HBD33.pairedRotationHaarProjection_idempotent u⟩
  have h1 := FCP.BFSSP3AuxHardyG18HBD33.pairedRotationHaarProjection_residual_orthogonal u (coreToL2 φ) (by
    rw [← hr]; exact FCP.BFSSP3AuxHardyG18HBD33.pairedRotationHaarProjection_mem_fixed _)
  rw [h0, sub_zero] at h1
  rw [← inner_conj_symm, h1, map_zero]

#print axioms charge_step
#print axioms partner
#print axioms partner_light
#print axioms partner_singlet
end
end FCP.Partners
