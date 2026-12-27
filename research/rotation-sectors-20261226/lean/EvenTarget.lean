import EvenReference
import OddTarget

/-! LOCAL CANDIDATE, not qualified. Target E of `PROOF_OBLIGATION_EVEN`: `RotationSector.V (wave m)` contains every gauge-invariant `L²` state that satisfies the highest-weight equations of `(2m,0,0,0)` weakly. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace FCP.EvenTarget
noncomputable section
open MeasureTheory OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.WeightRestriction FCP.SliceTypeBound FCP.OddLevel FCP.Rotated FCP.PartialWaves FCP.RotationSector FCP.OddTarget FCP.TypeStates FCP.FiniteCore FCP.HeavySplit
open FCP.BFSSP3AuxHardyG18HBD33

local notation "M" => FCP.BFSSSU2GaugeG1A.pairedAlgebraData
local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData
local notation "P₀" => FCP.BFSSSU2GaugeG4J.pairedGaugeData.physicalSpace
attribute [local irreducible] FCP.CoreRotation.rotation

/-- **E5.** A gauge-invariant core function with the highest-weight equations of `(2m,0,0,0)`, in a finite-dimensional stable space, satisfies every relation. -/
theorem core_relations (m : ℕ) {v : SmoothCore 2} (hv : HW (rot M) (2 * m : ℂ) v) {F : Submodule ℂ (SmoothCore 2)} (hf : FiniteDimensional ℂ F) (hs : Stable (rot M) (fun _ => True) F) (h : v ∈ F) (r : FullRelation (wave m)) :
    ∑ j, r.c j • act (r.g j) (coreToL2 v) = 0 := by
  obtain ⟨p, F₁, h1, h2, h3, -, h5, h6, h7, -⟩ := FCP.EvenReference.exists_reference m
  exact FCP.PairAction.relation h5 hv h6 h1 hf h2 hs h3 h r.g r.c (h7 r)

theorem core_mem (m : ℕ) {v : P₀} {f : SmoothCore 2} (e : (v : FullL2 2) = coreToL2 f) (hv : HW (rot M) (2 * m : ℂ) f) {F : Submodule ℂ (SmoothCore 2)} (hf : FiniteDimensional ℂ F) (hs : Stable (rot M) (fun _ => True) F) (h : f ∈ F) : v ∈ V (wave m) := by
  rw [mem_V, e]; exact core_relations m hv hf hs h

theorem V_closed (m : ℕ) : IsClosed ((V (wave m) : Submodule ℂ P₀) : Set P₀) := by
  have h : ((V (wave m) : Submodule ℂ P₀) : Set P₀) = {v | proj m v = v} := Set.ext fun v => (proj_iff m v).symm
  rw [h]; exact isClosed_eq (proj m).continuous continuous_id

/-- **Target E.** Every gauge-invariant `L²` state that satisfies the highest-weight equations of `(2m,0,0,0)` weakly is in `V (wave m)`. -/
theorem weak_mem (m : ℕ) (u : P₀) (hu : WeakHW (rot M) (coreToL2 (N := 2)) (2 * m : ℂ) (u : FullL2 2)) : u ∈ V (wave m) := by
  rw [← SetLike.mem_coe, ← (V_closed m).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨φ, ⟨W, h1, h2, h3⟩, h4, h5⟩ := dense_fin u hε
  have hf : FiniteDimensional ℂ (W ⊓ (G).invariantCore : Submodule ℂ (SmoothCore 2)) := Submodule.finiteDimensional_of_le inf_le_left
  have hs : Stable (rot M) (fun _ => True) (W ⊓ (G).invariantCore) := fun c d _ _ w hw => ⟨h2 c d trivial trivial w hw.1, rot_invariant c d trivial trivial w hw.2⟩
  obtain ⟨g, hg, h6, h7⟩ := exists_best (e := coreToL2 (N := 2)) (W := W ⊓ (G).invariantCore) (u : FullL2 2)
  refine ⟨⟨coreToL2 g, hg.2⟩, core_mem m rfl (hw_of_weak coreToL2_injective rot_symmetric hs hu hg h6) hf hs hg, ?_⟩
  rw [dist_eq_norm]
  exact (h7 φ ⟨h3, h4⟩).trans_lt h5

#print axioms core_relations
#print axioms weak_mem
end
end FCP.EvenTarget
