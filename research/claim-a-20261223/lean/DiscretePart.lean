import ChargeClosure
import SpectrumIff
import PhysicalSpectrum

/-! LOCAL CANDIDATE, not qualified. The discrete part of the original paired SU(2) Hamiltonian.

`main_theorem`: let `K` be the smallest closed subspace of the physical space that contains all gauge-invariant heavy core functions (rotation types with `λ₂ + λ₃ ≥ 3`) and is stable under the sixteen closed charges.
`K` reduces every charge and `H`. On `K` the Hamiltonian has purely discrete, strictly positive spectrum: finite multiplicities, finitely many eigenvalues below any energy, complete eigenvectors.
On the orthogonal complement of `K` the spectrum is still `[0, ∞)`. Every zero-energy state would lie in that complement. No rotation label of the complement is identified here. -/
set_option autoImplicit false

namespace FCP.DiscretePart
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.FormSpectrum FCP.HeavySpace FCP.HeavySpectrum FCP.HeavySplit FCP.PhysicalSpectrum FCP.OriginalEigenvectors FCP.ChargeClosure FCP.ClosedMultiplet
open FCP.BFSSNAG0 FCP.BFSSNAG1 FCP.BFSSNAG2 FCP.BFSSCSQF0 FCP.BFSSCSQF1 FCP.BFSSCSQF2 FCP.BFSSICDA0 FCP.BFSSICDB0 FCP.BFSSICDC0
open FCP.BFSSSU2PhysicalDomainL6H5E8AU FCP.BFSSSU2PhysicalDomainL6H5E8AY FCP.BFSSSU2PhysicalDomainL6H5E8BC FCP.BFSSSU2PhysicalDomainL6H5E8BE

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData
local notation "A₀" => individualPhysicalOperator M G
local notation "H₀" => originalMinimalPhysicalNormalizedHamiltonian M G

section Pull
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {X : Submodule ℂ E}

theorem map_pull {F : Submodule ℂ E} (h : F ≤ X) : (F.comap X.subtype).map X.subtype = F := by
  rw [Submodule.map_comap_eq, Submodule.range_subtype]; exact inf_eq_right.mpr h

theorem pull_finite {F : Submodule ℂ E} [FiniteDimensional ℂ F] : FiniteDimensional ℂ (F.comap X.subtype) :=
  Module.Finite.of_injective ((X.subtype.comp (F.comap X.subtype).subtype).codRestrict F fun x => x.property)
    fun _ _ hxy => Subtype.ext (Subtype.ext (congrArg (fun z : F => (z : E)) hxy))

theorem pull_bot {F : Submodule ℂ E} (h : F.comap X.subtype ≠ ⊥) : F ≠ ⊥ := fun h0 => h (by
  rw [h0]; exact (Submodule.comap_bot _).trans (Submodule.ker_subtype X))

/-- Closures in a subspace. -/
theorem pull_closure {S T : Submodule ℂ E} (h : T ≤ X) (hST : S ≤ T.topologicalClosure) : S.comap X.subtype ≤ (T.comap X.subtype).topologicalClosure := fun x hx => by
  change x ∈ closure ((T.comap X.subtype : Submodule ℂ X) : Set X)
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  have e : (Subtype.val '' ((T.comap X.subtype : Submodule ℂ X) : Set X)) = (T : Set E) := congrArg (fun Z : Submodule ℂ E => (Z : Set E)) (map_pull h)
  exact (congrArg (fun Z : Set E => (x : E) ∈ closure Z) e).mpr (hST hx)

theorem pull_iSup {F : ℝ → Submodule ℂ E} (h : ∀ l, F l ≤ X) : (⨆ l, F l).comap X.subtype = ⨆ l, (F l).comap X.subtype := by
  apply Submodule.map_injective_of_injective X.injective_subtype
  rw [map_pull (iSup_le h), Submodule.map_iSup]
  exact iSup_congr fun l => (map_pull (h l)).symm
end Pull

variable {o i a b a' b' : Fin 9}

/-- The heavy eigenvectors, in the physical space. -/
def heavyEig (o i a b a' b' : Fin 9) (l : ℝ) : Submodule ℂ (G).physicalSpace := (eig (coreToL2 (N := 2)) charges (physical o i a b a' b') l).comap (G).physicalSpace.subtype

/-- The heavy core functions, in the physical space. -/
def heavyCore (o i a b a' b' : Fin 9) : Submodule ℂ (G).physicalSpace := ((physical o i a b a' b').map coreToL2).comap (G).physicalSpace.subtype

theorem heavy_le (l : ℝ) : eig (coreToL2 (N := 2)) charges (physical o i a b a' b') l ≤ (G).physicalSpace := fun u hu => by
  obtain ⟨x, rfl, -⟩ := (FCP.Partners.mem_eigenvectors l u).mp (physical_eig_le l hu)
  exact (x : (G).physicalSpace).property

theorem heavyEig_le (l : ℝ) : heavyEig o i a b a' b' l ≤ eigenspace H₀ (l : ℂ) := fun u hu => by
  obtain ⟨x, h1, h2⟩ := (FCP.Partners.mem_eigenvectors l u).mp (physical_eig_le l hu)
  have h3 : (x : (G).physicalSpace) = u := Subtype.ext h1
  rw [← h3]; exact mem_eigenspace.mpr ⟨x.property, h2⟩

theorem core_le : (physical o i a b a' b').map coreToL2 ≤ (G).physicalSpace := by
  rintro _ ⟨f, hf, rfl⟩
  exact hf.2

theorem heavy_setting (hax : FCP.FrozenForm.Axes o a b a' b') (hio : i ≠ o) : ∃ ε, Setting A₀ H₀ (heavyEig o i a b a' b') ε := by
  let : CompleteSpace (G).physicalSpace := (G).physicalSpace_closed.isComplete.completeSpace_coe
  have hc := physical_compact hax hio
  obtain ⟨ε, hε, h4⟩ := heavy_positive hax hio
  have hle : ∀ f, f ∈ physical o i a b a' b' → f ∈ heavy o i a b a' b' := fun f hf => hf.1
  have hH := originalMinimalPhysicalNormalizedHamiltonian_selfAdjoint M G
  refine ⟨ε, paired_native_common_square, fun a b hab u u' hu hBu hAu => closed_anticommute hab u u' hu hBu hAu, fun a => (paired_native_selfAdjoint a).isClosed, closed_symmetric, hH.isClosed, fun x y => ?_, heavyEig_le,
    fun l => ?_, fun L => ?_, hε, fun l hl => ?_⟩
  · have h1 := LinearPMap.adjoint_isFormalAdjoint hH.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp hH] at h1
    exact h1 x y
  · have := eig_finite hc l
    exact pull_finite
  · exact (eig_discrete hc L).subset fun l hl => ⟨hl.1, pull_bot hl.2⟩
  · exact eig_ge (fun f hf => h4 f (hle f hf)) (pull_bot hl)

theorem core_closure (hax : FCP.FrozenForm.Axes o a b a' b') (hio : i ≠ o) : heavyCore o i a b a' b' ≤ (⨆ l, heavyEig o i a b a' b' l).topologicalClosure := by
  unfold heavyCore heavyEig
  rw [← pull_iSup heavy_le]
  refine pull_closure (iSup_le heavy_le) ?_
  rw [eig_complete (physical_compact hax hio)]; exact Submodule.le_topologicalClosure _

theorem eig_closure (l : ℝ) : heavyEig o i a b a' b' l ≤ (heavyCore o i a b a' b').topologicalClosure := pull_closure core_le (eig_le_closure l)

/-- **The discrete part of the original Hamiltonian.** Take six different axes `o, i, a, b, a', b'` (they define the rotation labels). There is a subspace `K` of the physical space, the smallest closed one that contains
the heavy core functions and is stable under the charges, with all the properties listed in `ChargeClosure.DiscretePart`. -/
theorem main_theorem (hax : FCP.FrozenForm.Axes o a b a' b') (hio : i ≠ o) : ∃ K : Submodule ℂ (G).physicalSpace, FCP.ChargeClosure.DiscretePart A₀ H₀ (heavyCore o i a b a' b') K := by
  let : CompleteSpace (G).physicalSpace := (G).physicalSpace_closed.isComplete.completeSpace_coe
  obtain ⟨ε, h⟩ := heavy_setting hax hio
  exact ⟨_, discretePart h FCP.FullSpectrum.main_theorem (core_closure hax hio) eig_closure⟩

/-- Zero-energy states of `H`, if there are any, are orthogonal to `K`, in particular to every heavy core function. -/
theorem zero_mode {K : Submodule ℂ (G).physicalSpace} (h : FCP.ChargeClosure.DiscretePart A₀ H₀ (heavyCore o i a b a' b') K) (u : (H₀).domain) (hu : H₀ u = 0) : (u : (G).physicalSpace) ∈ Kᗮ := h.zero_mode u hu

#print axioms zero_mode
#print axioms heavy_setting
#print axioms main_theorem
end
end FCP.DiscretePart
