import SingletShells
import Partners
import PositiveEigenvalues

/-! LOCAL CANDIDATE, not qualified. Rotation-invariant bound states with unbounded energies.

`main_theorem`: if there is a `Suitable` fermion vector, the original Hamiltonian has an orthonormal sequence of rotation-invariant eigenvectors in its domain, with positive
eigenvalues tending to infinity. The hypothesis is a finite one, about one vector of the 48-mode Fock space; it is discharged in a separate module.

Nothing about zero energy, a gap, or eigenvalues of any other type. -/
set_option autoImplicit false

namespace FCP.SingletBoundStates
noncomputable section
open Filter Topology OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2PhysicalDomainL6H5E8BE FCP.SliceTypeBound FCP.FormSpectrum FCP.HeavySpectrum FCP.HeavySpace FCP.HeavySplit FCP.PhysicalSpectrum FCP.Partners FCP.FiveCharges FCP.SingletWitness FCP.SingletShells

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData

section Abstract
variable {V E : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℂ E] {e : V →ₗ[ℂ] E} {D : Submodule ℂ V} {K : Submodule ℂ E}

/-- `T` can be moved to a vector of `K`. -/
def Moves (e : V →ₗ[ℂ] E) (D : Submodule ℂ V) (K : Submodule ℂ E) (T : Module.End ℂ V) : Prop :=
  (∀ φ ∈ D, T φ ∈ D) ∧ ∀ u ∈ K, ∃ u' ∈ K, ∀ φ ∈ D, inner ℂ (e (T φ)) u = inner ℂ (e φ) u'

theorem moves_D {Q : Fin 16 → Module.End ℂ V} (h : ∀ α, Moves e D K (Q α)) (m : Fin 5) : Moves e D K (FiveCharges.D Q m) := by
  refine ⟨fun φ hφ => ?_, fun u hu => ?_⟩
  · rw [D_apply]; exact D.add_mem ((h _).1 φ hφ) (D.smul_mem _ ((h _).1 φ hφ))
  · obtain ⟨u₁, h1, h2⟩ := (h (lab m)).2 u hu
    obtain ⟨u₂, h3, h4⟩ := (h (lab' m)).2 u hu
    refine ⟨u₁ + starRingEnd ℂ (ph m) • u₂, K.add_mem h1 (K.smul_mem _ h3), fun φ hφ => ?_⟩
    rw [D_apply, map_add, map_smul, inner_add_left, inner_smul_left, h2 φ hφ, h4 φ hφ, inner_add_right, inner_smul_right]

theorem moves_comp {S T : Module.End ℂ V} (hS : Moves e D K S) (hT : Moves e D K T) : ∀ u ∈ K, ∃ u' ∈ K, ∀ φ ∈ D, inner ℂ (e (S (T φ))) u = inner ℂ (e φ) u' := fun u hu => by
  obtain ⟨u₁, h1, h2⟩ := hS.2 u hu
  obtain ⟨u₂, h3, h4⟩ := hT.2 u₁ h1
  exact ⟨u₂, h3, fun φ hφ => (h2 _ (hT.1 φ hφ)).trans (h4 φ hφ)⟩

/-- The product of five charges can be moved to an eigenvector. -/
theorem moves_five {Q : Fin 16 → Module.End ℂ V} (h : ∀ α, Moves e D K (Q α)) : ∀ u ∈ K, ∃ u' ∈ K, ∀ φ ∈ D, inner ℂ (e (five Q φ)) u = inner ℂ (e φ) u' := by
  have d := moves_D h
  have c : ∀ {S T : Module.End ℂ V}, Moves e D K S → Moves e D K T → Moves e D K (S * T) := fun hS hT => ⟨fun φ hφ => hS.1 _ (hT.1 φ hφ), moves_comp hS hT⟩
  exact (c (d 0) (c (d 1) (c (d 2) (c (d 3) (d 4))))).2

/-- Core vectors orthogonal to all eigenvectors with large eigenvalue lie in a finite-dimensional space. -/
theorem finite_of_bounded [CompleteSpace E] {κ : Type*} [Fintype κ] {Q : κ → Module.End ℂ V} (hc : IsCompactOperator (emb e Q D)) (L : ℝ) :
    ∃ F : Submodule ℂ E, FiniteDimensional ℂ F ∧ ∀ w ∈ D, (∀ l, L < l → ∀ u ∈ eig e Q D l, inner ℂ (e w) u = (0 : ℂ)) → e w ∈ F := by
  have hS := eig_discrete hc L
  have : Finite {l : ℝ | l ≤ L ∧ eig e Q D l ≠ ⊥} := hS
  have hfin : ∀ l : {l : ℝ | l ≤ L ∧ eig e Q D l ≠ ⊥}, FiniteDimensional ℂ (eig e Q D l.1) := fun l => eig_finite hc l.1
  let F : Submodule ℂ E := ⨆ l : {l : ℝ | l ≤ L ∧ eig e Q D l ≠ ⊥}, eig e Q D l.1
  have hF : FiniteDimensional ℂ F := Submodule.finite_iSup _
  refine ⟨F, hF, fun w hw h => ?_⟩
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.exists_add_mem_mem_orthogonal (K := F) (e w)
  have hsub : F ≤ ⨆ l : ℝ, eig e Q D l := iSup_le fun l => le_iSup (fun l : ℝ => eig e Q D l) l.1
  have h1 : q ∈ (⨆ l : ℝ, eig e Q D l)ᗮ := by
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro l
    refine (Submodule.mem_orthogonal' _ _).mpr fun u hu => ?_
    by_cases hl : l ≤ L
    · by_cases h0 : eig e Q D l = ⊥
      · rw [h0] at hu; rw [(Submodule.mem_bot ℂ).mp hu, inner_zero_right]
      · exact (Submodule.mem_orthogonal' _ _).mp hq u (Submodule.mem_iSup_of_mem (p := fun l : {l : ℝ | l ≤ L ∧ eig e Q D l ≠ ⊥} => eig e Q D l.1) ⟨l, hl, h0⟩ hu)
    · have h2 : F ≤ (eig e Q D l)ᗮ := iSup_le fun l' v hv => (Submodule.mem_orthogonal _ _).mpr fun u hu =>
        eig_orthogonal (fun h3 => hl (le_of_eq_of_le h3 l'.2.1)) hu hv
      have h3 := h l (not_le.mp hl) u hu
      rw [hpq, inner_add_left, (Submodule.mem_orthogonal' _ _).mp (h2 hp) u hu, zero_add] at h3
      exact h3
  have h2 : q ∈ (⨆ l : ℝ, eig e Q D l).topologicalClosure := by
    have h3 : e w ∈ (⨆ l : ℝ, eig e Q D l).topologicalClosure := by rw [eig_complete hc]; exact Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem hw)
    have h4 := Submodule.sub_mem _ h3 (Submodule.le_topologicalClosure _ (hsub hp))
    rwa [hpq, add_sub_cancel_left] at h4
  rw [← Submodule.orthogonal_closure] at h1
  have h3 : q = 0 := inner_self_eq_zero.mp ((Submodule.mem_orthogonal' _ _).mp h1 q h2)
  rw [hpq, h3, add_zero]; exact hp
end Abstract

/-- Nonzero functions with disjoint supports are linearly independent. -/
theorem independent_of_disjoint {X : Type*} {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (ev : X → V →ₗ[ℂ] W) (w : ℕ → V)
    (h0 : ∀ n, ∃ x, ev x (w n) ≠ 0) (hd : ∀ n m x, n ≠ m → ev x (w n) ≠ 0 → ev x (w m) = 0) : LinearIndependent ℂ w := by
  rw [linearIndependent_iff']
  intro t c hs n hn
  obtain ⟨x, hx⟩ := h0 n
  have h1 := congrArg (ev x) hs
  rw [map_sum, map_zero, Finset.sum_eq_single n (fun m _ hm => by rw [map_smul, hd n m x (Ne.symm hm) hx, smul_zero]) (fun h => absurd hn h), map_smul] at h1
  exact (smul_eq_zero.mp h1).resolve_right hx

/-- Different shells are disjoint. -/
theorem shells_disjoint {n m : ℕ} (h : n ≠ m) {x : Boson 2} (hx : x ∉ outside n) : x ∈ outside m := by
  unfold outside at hx ⊢
  simp only [Set.mem_ofPred_eq, not_or, not_lt] at hx ⊢
  obtain ⟨h1, h2⟩ := hx
  rcases lt_or_gt_of_ne h with h3 | h3
  · left
    have h4 : (16 : ℝ) ^ (n + 1) ≤ 16 ^ m := pow_le_pow_right₀ (by norm_num) h3
    rw [pow_succ] at h4
    have h5 : (0 : ℝ) < 16 ^ n := by positivity
    linarith
  · right
    have h4 : (16 : ℝ) ^ (m + 1) ≤ 16 ^ n := pow_le_pow_right₀ (by norm_num) h3
    rw [pow_succ] at h4
    have h5 : (0 : ℝ) < 16 ^ m := by positivity
    linarith

/-- Evaluation of a core function. -/
def evaluate (x : Boson 2) : SmoothCore 2 →ₗ[ℂ] Fermion 2 where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

local notation "avg" => FCP.BFSSP3AuxHardyG18HBD33.pairedRotationHaarProjection

/-- A core function killed by all rotation generators is fixed by the rotation average. -/
theorem average_core {ψ : SmoothCore 2} (h : ∀ j k, rot M j k ψ = 0) : avg (coreToL2 ψ) = coreToL2 ψ := by
  refine FCP.ZeroModeInvariance.group_fixed _ fun i hi φ => ?_
  have h1 := FCP.TypeStates.rot_symmetric i 8 φ ψ
  rw [h i 8, map_zero, inner_zero_right, rot_eq _ hi] at h1
  exact h1

/-- The average moves across the inner product with a fixed vector. -/
theorem inner_average {x : FullL2 2} (hx : avg x = x) (u : FullL2 2) : inner ℂ x (avg u) = inner ℂ x u := by
  have h1 := FCP.BFSSP3AuxHardyG18HBD33.pairedRotationHaarProjection_residual_orthogonal u x (by
    rw [← hx]; exact FCP.BFSSP3AuxHardyG18HBD33.pairedRotationHaarProjection_mem_fixed _)
  rw [inner_sub_left, sub_eq_zero] at h1
  rw [← inner_conj_symm, ← h1, inner_conj_symm]

/-- The product of five charges can be moved to an eigenvector of `H`. -/
theorem five_moves (l : ℝ) : ∀ u ∈ eigenvectors l, ∃ u' ∈ eigenvectors l, ∀ φ ∈ (G).invariantCore, inner ℂ (coreToL2 (five charges φ)) u = inner ℂ (coreToL2 φ) u' :=
  moves_five (e := coreToL2 (N := 2)) (Q := charges) (D := (G).invariantCore) (K := eigenvectors l) fun α => ⟨fun _ hφ => charge_invariant α hφ, charge_step l α⟩

/-- Nonzero core functions on different shells are linearly independent, also in `L²`. -/
theorem shells_independent (w : ℕ → SmoothCore 2) (h0 : ∀ n, w n ≠ 0) (hw : ∀ n, ∀ x ∈ outside n, w n x = 0) : LinearIndependent ℂ fun n => coreToL2 (w n) :=
  (independent_of_disjoint evaluate w (fun n => by
      by_contra hall
      push Not at hall
      exact h0 n (DFunLike.ext _ _ hall))
    (fun n m x hnm hx => hw m x (shells_disjoint hnm fun ho => hx (hw n x ho)))).map' coreToL2 (LinearMap.ker_eq_bot.mpr FCP.TypeStates.coreToL2_injective)

/-- An infinite independent family does not lie in a finite-dimensional space. -/
theorem not_all_mem {E : Type*} [AddCommGroup E] [Module ℂ E] {w : ℕ → E} (hw : LinearIndependent ℂ w) (F : Submodule ℂ E) [FiniteDimensional ℂ F] : ¬ ∀ n, w n ∈ F := fun h =>
  Module.Finite.not_linearIndependent_of_infinite _ (LinearIndependent.of_comp F.subtype (v := fun n => (⟨w n, h n⟩ : F)) hw)

/-- If there is no rotation-invariant eigenvector with eigenvalue `l`, the product of five charges on an invariant function is orthogonal to the heavy eigenvectors. -/
theorem orthogonal_of_none {l : ℝ} (hno : ∀ u, IsEigen l u → avg u = u → u = 0) {ψ : SmoothCore 2} (h1 : ψ ∈ (G).invariantCore) (h2 : ∀ j k, rot M j k ψ = 0)
    {u : FullL2 2} (hu : u ∈ eigenvectors l) : inner ℂ (coreToL2 (five charges ψ)) u = (0 : ℂ) := by
  obtain ⟨u', hu', h5⟩ := five_moves l u hu
  rw [h5 _ h1, ← inner_average (average_core h2),
    hno _ (average_eigen ((mem_eigenvectors l u').mp hu')) (FCP.BFSSP3AuxHardyG18HBD33.pairedRotationHaarProjection_idempotent u'), inner_zero_right]

theorem bounded_heavy (L : ℝ) : ∃ F : Submodule ℂ (FullL2 2), FiniteDimensional ℂ F ∧ ∀ w ∈ physical 0 7 1 3 2 5,
    (∀ l, L < l → ∀ u ∈ eigenvectors l, inner ℂ (coreToL2 w) u = (0 : ℂ)) → coreToL2 w ∈ F := by
  obtain ⟨F, hF, h⟩ := finite_of_bounded (physical_compact (o := 0) (i := 7) (a := 1) (b := 3) (a' := 2) (b' := 5) ⟨by decide⟩ (by decide)) L
  exact ⟨F, hF, fun w hw h1 => h w hw fun l hl u hu => h1 l hl u (physical_eig_le l hu)⟩

/-- One function for each shell. -/
def Witness (n : ℕ) (w : SmoothCore 2) : Prop := w ≠ 0 ∧ (∀ x ∈ outside n, w x = 0) ∧ w ∈ physical 0 7 1 3 2 5 ∧
  ∀ l, (∀ u, IsEigen l u → avg u = u → u = 0) → ∀ u ∈ eigenvectors l, inner ℂ (coreToL2 w) u = (0 : ℂ)

theorem exists_witness {s : Fermion 2} (hs : Suitable s) (n : ℕ) : ∃ w, Witness n w := by
  obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_shell hs n
  exact ⟨five charges ψ, h3, h4, five_physical h1 h2, fun l hno u hu => orthogonal_of_none hno h1 h2 hu⟩

theorem not_none {w : ℕ → SmoothCore 2} (hw : ∀ n, Witness n (w n)) (L : ℝ) : ¬ ∀ l, L < l → ∀ u, IsEigen l u → avg u = u → u = 0 := fun hno => by
  obtain ⟨F, hF, hF1⟩ := bounded_heavy L
  exact not_all_mem (shells_independent w (fun n => (hw n).1) (fun n => (hw n).2.1)) F fun n => hF1 _ (hw n).2.2.1 fun l hl u hu => (hw n).2.2.2 l (hno l hl) u hu

/-- **Rotation-invariant bound states with arbitrarily large eigenvalue.** -/
theorem exists_invariant {s : Fermion 2} (hs : Suitable s) (L : ℝ) : ∃ l : ℝ, L < l ∧ 0 < l ∧ ∃ u : FullL2 2, u ≠ 0 ∧ IsEigen l u ∧ avg u = u := by
  obtain ⟨w, hw⟩ := Classical.skolem.mp (exists_witness hs)
  by_contra hno
  refine not_none hw (max L 0) fun l hl u h1 h2 => ?_
  by_contra h0
  exact hno ⟨l, (le_max_left _ _).trans_lt hl, (le_max_right _ _).trans_lt hl, u, h0, h1, h2⟩

/-- **Rotation-invariant bound states.** An orthonormal sequence of rotation-invariant eigenvectors in the domain of the original Hamiltonian, with positive eigenvalues
tending to infinity. -/
theorem main_theorem {s : Fermion 2} (hs : Suitable s) : ∃ (Ψ : ℕ → (originalMinimalPhysicalNormalizedHamiltonian M G).domain) (E : ℕ → ℝ),
    Orthonormal ℂ (fun j => ((Ψ j : (G).physicalSpace) : FullL2 2)) ∧ (∀ j, 0 < E j) ∧ Tendsto E atTop atTop ∧
    (∀ j, originalMinimalPhysicalNormalizedHamiltonian M G (Ψ j) = (E j : ℂ) • (Ψ j : (G).physicalSpace)) ∧
    ∀ j, avg ((Ψ j : (G).physicalSpace) : FullL2 2) = ((Ψ j : (G).physicalSpace) : FullL2 2) := by
  obtain ⟨E, hm, h1, h2, h3⟩ := FCP.PositiveEigenvalues.exists_sequence (P := fun l => ∃ u : FullL2 2, u ≠ 0 ∧ IsEigen l u ∧ avg u = u) (exists_invariant hs)
  choose u hu h hr using h3
  let c : ℕ → ℂ := fun j => ((‖u j‖⁻¹ : ℝ) : ℂ)
  have hv : ∀ j, c j • u j ∈ eigenvectors (E j) := fun j => Submodule.smul_mem _ _ ((mem_eigenvectors _ _).mpr (h j))
  choose Ψ e1 e2 using fun j => (mem_eigenvectors _ _).mp (hv j)
  refine ⟨Ψ, E, ⟨fun j => ?_, fun j k hjk => ?_⟩, h1, h2, e2, fun j => ?_⟩
  · change ‖((Ψ j : (G).physicalSpace) : FullL2 2)‖ = 1
    rw [e1, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hu j))]
  · change inner ℂ ((Ψ j : (G).physicalSpace) : FullL2 2) ((Ψ k : (G).physicalSpace) : FullL2 2) = 0
    rw [e1, e1]
    exact eig_orthogonal (hm.injective.ne hjk) (hv j) (hv k)
  · rw [e1, map_smul, hr]

#print axioms finite_of_bounded
#print axioms average_core
#print axioms exists_invariant
#print axioms main_theorem
end
end FCP.SingletBoundStates
