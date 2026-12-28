import DiscretePart
import Sector

/-! LOCAL CANDIDATE, not qualified. `PROOF_OBLIGATION` of `research/multiplets-20261227`: the discrete part of the original paired SU(2) Hamiltonian with the odd sectors included.

`main_theorem`: let `K` be the smallest closed subspace of the physical space that contains the heavy core functions of CLA7 and the core functions of odd type, and is stable under the sixteen closed charges. It reduces the charges and `H`, `H` has discrete, positive spectrum on it, and on its complement the spectrum is still `[0, ∞)`. -/
set_option autoImplicit false

namespace FCP.ExtendedPart
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.FormSpectrum FCP.HeavySpace FCP.HeavySpectrum FCP.HeavySplit FCP.PhysicalSpectrum FCP.OriginalEigenvectors FCP.ChargeClosure FCP.ClosedMultiplet FCP.DiscretePart
open FCP.BFSSNAG0 FCP.BFSSNAG1 FCP.BFSSNAG2 FCP.BFSSCSQF0 FCP.BFSSCSQF1 FCP.BFSSCSQF2 FCP.BFSSICDA0 FCP.BFSSICDB0 FCP.BFSSICDC0
open FCP.BFSSSU2PhysicalDomainL6H5E8AU FCP.BFSSSU2PhysicalDomainL6H5E8AY FCP.BFSSSU2PhysicalDomainL6H5E8BC FCP.BFSSSU2PhysicalDomainL6H5E8BE

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData
local notation "A₀" => individualPhysicalOperator M G
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian M G

/-! ### Two families of eigenvectors together. -/
section Join
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {κ : Type*} {A : κ → E →ₗ.[ℂ] E} {H : E →ₗ.[ℂ] E} {F F' : ℝ → Submodule ℂ E} {ε ε' : ℝ}

theorem setting_sup (h : Setting A H F ε) (h' : Setting A H F' ε') : Setting A H (fun l => F l ⊔ F' l) (min ε ε') where
  sq := h.sq
  anti := h.anti
  closedA := h.closedA
  symmA := h.symmA
  closedH := h.closedH
  symmH := h.symmH
  eig l := sup_le (h.eig l) (h'.eig l)
  fin l := by have := h.fin l; have := h'.fin l; infer_instance
  disc L := ((h.disc L).union (h'.disc L)).subset fun l hl => by
    by_cases h0 : F l = ⊥
    · exact Or.inr ⟨hl.1, fun h1 => hl.2 (by rw [h0, h1, sup_idem])⟩
    · exact Or.inl ⟨hl.1, h0⟩
  pos := lt_min h.pos h'.pos
  ge l hl := by
    by_cases h0 : F l = ⊥
    · exact (min_le_right _ _).trans (h'.ge l fun h1 => hl (by rw [h0, h1, sup_idem]))
    · exact (min_le_left _ _).trans (h.ge l h0)

theorem closure_sup {S S' : Submodule ℂ E} (h : S ≤ (⨆ l, F l).topologicalClosure) (h' : S' ≤ (⨆ l, F' l).topologicalClosure) : S ⊔ S' ≤ (⨆ l, F l ⊔ F' l).topologicalClosure :=
  sup_le (h.trans (Submodule.topologicalClosure_mono (iSup_mono fun _ => le_sup_left))) (h'.trans (Submodule.topologicalClosure_mono (iSup_mono fun _ => le_sup_right)))

/-- In a discrete part, only finitely many of a family of mutually orthogonal subspaces have an eigenvector below a bound. -/
theorem finite_family {S : Set E} {K : Submodule ℂ E} (h : FCP.ChargeClosure.DiscretePart A H S K) {ι : Type*} (W : ι → Submodule ℂ E) (hW : ∀ i, W i ≤ K) (ho : ∀ i j, i ≠ j → ∀ u ∈ W i, ∀ v ∈ W j, inner ℂ u v = (0 : ℂ)) (L : ℝ) :
    {i | ∃ l ≤ L, eigenspace H (l : ℂ) ⊓ W i ≠ ⊥}.Finite := by
  let T := {l : ℝ | l ≤ L ∧ eigenspace H (l : ℂ) ⊓ K ≠ ⊥}
  have hT : Finite T := (h.discrete L).to_subtype
  have hf : ∀ l : T, FiniteDimensional ℂ ↥(eigenspace H ((l : ℝ) : ℂ) ⊓ K) := fun l => h.finite l
  let P : Submodule ℂ E := ⨆ l : T, eigenspace H ((l : ℝ) : ℂ) ⊓ K
  have hP : FiniteDimensional ℂ P := Submodule.finiteDimensional_iSup _
  let I := {i | ∃ l ≤ L, eigenspace H (l : ℂ) ⊓ W i ≠ ⊥}
  have hv : ∀ i : I, ∃ v ∈ W i, v ≠ 0 ∧ v ∈ P := fun ⟨i, l, hl, h0⟩ => by
    obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    have h1 : v ∈ eigenspace H (l : ℂ) ⊓ K := ⟨hv.1, hW i hv.2⟩
    have h2 : l ∈ T := ⟨hl, fun hb => v0 (by rw [hb] at h1; exact (Submodule.mem_bot ℂ).mp h1)⟩
    exact ⟨v, hv.2, v0, Submodule.mem_iSup_of_mem (p := fun l : T => eigenspace H ((l : ℝ) : ℂ) ⊓ K) ⟨l, h2⟩ h1⟩
  choose v hv1 hv2 hv3 using hv
  have h1 : LinearIndependent ℂ (fun i : I => (⟨v i, hv3 i⟩ : P)) := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun i hi => hv2 i (congrArg Subtype.val hi)) fun i j hij => ?_
    exact ho i j (fun h => hij (Subtype.ext h)) _ (hv1 i) _ (hv1 j)
  have : Finite I := h1.finite
  exact Set.toFinite I
end Join

/-! ### The odd functions. -/

/-- The eigenvectors of odd type, in the physical space. -/
def oddEig (l : ℝ) : Submodule ℂ (G).physicalSpace := (eig (coreToL2 (N := 2)) charges FCP.OddSpace.oddPhysical l).comap (G).physicalSpace.subtype

/-- The core functions of odd type, in the physical space. -/
def oddCore : Submodule ℂ (G).physicalSpace := (FCP.OddSpace.oddPhysical.map coreToL2).comap (G).physicalSpace.subtype

theorem odd_le (l : ℝ) : eig (coreToL2 (N := 2)) charges FCP.OddSpace.oddPhysical l ≤ (G).physicalSpace := fun u hu => by
  obtain ⟨x, rfl, -⟩ := (FCP.Partners.mem_eigenvectors l u).mp (FCP.OddSpectrum.odd_eig_le l hu)
  exact (x : (G).physicalSpace).property

theorem oddEig_le (l : ℝ) : oddEig l ≤ eigenspace H₀ (l : ℂ) := fun u hu => by
  obtain ⟨x, h1, h2⟩ := (FCP.Partners.mem_eigenvectors l u).mp (FCP.OddSpectrum.odd_eig_le l hu)
  have h3 : (x : (G).physicalSpace) = u := Subtype.ext h1
  rw [← h3]; exact mem_eigenspace.mpr ⟨x.property, h2⟩

theorem oddCore_le : FCP.OddSpace.oddPhysical.map coreToL2 ≤ (G).physicalSpace := by
  rintro _ ⟨f, hf, rfl⟩
  exact hf.2

theorem odd_setting : ∃ ε, Setting A₀ H₀ oddEig ε := by
  let : CompleteSpace (G).physicalSpace := (G).physicalSpace_closed.isComplete.completeSpace_coe
  have hc := FCP.OddSpectrum.compact
  obtain ⟨ε, hε, h4⟩ := FCP.OddSpectrum.odd_positive
  have hH := originalMinimalPhysicalNormalizedHamiltonian_selfAdjoint M G
  refine ⟨ε, paired_native_common_square, fun a b hab u u' hu hBu hAu => closed_anticommute hab u u' hu hBu hAu, fun a => (paired_native_selfAdjoint a).isClosed, closed_symmetric, hH.isClosed, fun x y => ?_, oddEig_le,
    fun l => ?_, fun L => ?_, hε, fun l hl => ?_⟩
  · have h1 := LinearPMap.adjoint_isFormalAdjoint hH.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp hH] at h1
    exact h1 x y
  · have := eig_finite hc l
    exact pull_finite
  · exact (eig_discrete hc L).subset fun l hl => ⟨hl.1, pull_bot hl.2⟩
  · exact eig_ge h4 (pull_bot hl)

theorem oddCore_closure : oddCore ≤ (⨆ l, oddEig l).topologicalClosure := by
  unfold oddCore oddEig
  rw [← pull_iSup odd_le]
  refine pull_closure (iSup_le odd_le) ?_
  rw [eig_complete FCP.OddSpectrum.compact]; exact Submodule.le_topologicalClosure _

theorem oddEig_closure (l : ℝ) : oddEig l ≤ oddCore.topologicalClosure := pull_closure oddCore_le (eig_le_closure l)

variable {o i a b a' b' : Fin 9}

/-- **M1, M3. The discrete part with the odd types.** -/
theorem main_theorem (hax : FCP.FrozenForm.Axes o a b a' b') (hio : i ≠ o) : ∃ K : Submodule ℂ (G).physicalSpace, FCP.ChargeClosure.DiscretePart A₀ H₀ (heavyCore o i a b a' b' ⊔ oddCore : Submodule ℂ (G).physicalSpace) K := by
  let : CompleteSpace (G).physicalSpace := (G).physicalSpace_closed.isComplete.completeSpace_coe
  obtain ⟨ε, h⟩ := heavy_setting (i := i) hax hio
  obtain ⟨ε', h'⟩ := odd_setting
  exact ⟨_, discretePart (setting_sup h h') FCP.FullSpectrum.main_theorem (closure_sup (core_closure hax hio) oddCore_closure)
    fun l => sup_le ((eig_closure l).trans (Submodule.topologicalClosure_mono le_sup_left)) ((oddEig_closure l).trans (Submodule.topologicalClosure_mono le_sup_right))⟩

/-- **M2.** It contains the discrete part of CLA7. -/
theorem contains_heavy {K K' : Submodule ℂ (G).physicalSpace} (h : FCP.ChargeClosure.DiscretePart A₀ H₀ (heavyCore o i a b a' b') K) (h' : FCP.ChargeClosure.DiscretePart A₀ H₀ (heavyCore o i a b a' b' ⊔ oddCore : Submodule ℂ (G).physicalSpace) K') : K ≤ K' :=
  h.minimal K' h'.closed ((show heavyCore o i a b a' b' ≤ heavyCore o i a b a' b' ⊔ oddCore from le_sup_left).trans h'.contains) fun α u hu => (h'.charges α).stable u hu

/-- **M2.** It contains every sector of odd type. -/
theorem contains_sector {K : Submodule ℂ (G).physicalSpace} (h : FCP.ChargeClosure.DiscretePart A₀ H₀ (heavyCore o i a b a' b' ⊔ oddCore : Submodule ℂ (G).physicalSpace) K) {n : ℕ} (hn : Odd n) : FCP.Sector.K n ≤ K := by
  rw [FCP.Sector.K_odd ⟨(n : ℤ), (Int.odd_coe_nat n).mpr hn⟩ n rfl]
  refine Submodule.topologicalClosure_minimal _ (fun u hu => h.contains ?_) h.closed
  obtain ⟨f, hf, h1⟩ := hu
  exact (le_sup_right : oddCore ≤ heavyCore o i a b a' b' ⊔ oddCore) ⟨f, FCP.OddLevel.phys_le _ hf, h1⟩

/-- **M3.** Zero-energy states are orthogonal to it. -/
theorem zero_mode {K : Submodule ℂ (G).physicalSpace} (h : FCP.ChargeClosure.DiscretePart A₀ H₀ (heavyCore o i a b a' b' ⊔ oddCore : Submodule ℂ (G).physicalSpace) K) (u : (H₀).domain) (hu : H₀ u = 0) : (u : (G).physicalSpace) ∈ Kᗮ := h.zero_mode u hu

/-- **M4.** One bound for all odd sectors, and only finitely many odd sectors with an eigenvalue below a given energy. -/
theorem odd_uniform (hax : FCP.FrozenForm.Axes o a b a' b') (hio : i ≠ o) : (∃ ε > 0, ∀ n : ℕ, Odd n → ∀ l : ℝ, eigenspace H₀ (l : ℂ) ⊓ FCP.Sector.K n ≠ ⊥ → ε ≤ l) ∧
    ∀ L : ℝ, {n : ℕ | Odd n ∧ ∃ l ≤ L, eigenspace H₀ (l : ℂ) ⊓ FCP.Sector.K n ≠ ⊥}.Finite := by
  obtain ⟨K, h⟩ := main_theorem (i := i) hax hio
  constructor
  · obtain ⟨ε, h1, h2⟩ := h.positive
    exact ⟨ε, h1, fun n hn l h0 => h2 l fun hb => h0 (le_bot_iff.mp ((inf_le_inf_left _ (contains_sector h hn)).trans hb.le))⟩
  · intro L
    have h1 := finite_family h (fun n : {n : ℕ // Odd n} => FCP.Sector.K n) (fun n => contains_sector h n.2) (fun n m hnm u hu v hv => FCP.Sector.K_orthogonal (fun e => hnm (Subtype.ext e)) hu hv) L
    exact (h1.image Subtype.val).subset fun n hn => ⟨⟨n, hn.1⟩, hn.2, rfl⟩

#print axioms setting_sup
#print axioms finite_family
#print axioms odd_setting
#print axioms main_theorem
#print axioms contains_heavy
#print axioms contains_sector
#print axioms zero_mode
#print axioms odd_uniform
end
end FCP.ExtendedPart
