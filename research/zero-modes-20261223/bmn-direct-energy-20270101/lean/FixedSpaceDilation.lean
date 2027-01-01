import ScaledSourceEnergy

/-! An exact kernel-intersection interface matching GaugeData.physicalSpace.
The family need not be a group representation for this theorem. -/
set_option autoImplicit false
set_option warningAsError true
namespace FCP.BMNDilation
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData MeasureTheory
variable {N : ℕ} {G : Type*}

def isometryFixedSpace (T : G → Boson N ≃ₗᵢ[ℝ] Boson N)
    (A : G → Fermion N ≃ₗᵢ[ℂ] Fermion N) : Submodule ℂ (FullL2 N) :=
  ⨅ g : G, LinearMap.ker
    (Lp.compMeasurePreservingₗ ℂ (T g) (T g).measurePreserving -
      ContinuousLinearMap.compLpₗ 2 (volume : Measure (Boson N))
        (A g).toContinuousLinearEquiv.toContinuousLinearMap)

theorem dilation_fixedSpace_iff
    (T : G → Boson N ≃ₗᵢ[ℝ] Boson N) (A : G → Fermion N ≃ₗᵢ[ℂ] Fermion N)
    (s : ℝ) (hs : 0 < s) (f : SmoothCore N) :
    coreToL2 (dilate s hs f) ∈ isometryFixedSpace T A ↔
      coreToL2 f ∈ isometryFixedSpace T A := by
  simp only [isometryFixedSpace, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, sub_eq_zero]
  exact forall_congr' fun g => dilate_L2_equivariant_iff s hs f (T g) (A g)

theorem dilation_fixedCore_iff
    (T : G → Boson N ≃ₗᵢ[ℝ] Boson N) (A : G → Fermion N ≃ₗᵢ[ℂ] Fermion N)
    (s : ℝ) (hs : 0 < s) (f : SmoothCore N) :
    dilate s hs f ∈ (isometryFixedSpace T A).comap coreToL2 ↔
      f ∈ (isometryFixedSpace T A).comap coreToL2 :=
  dilation_fixedSpace_iff T A s hs f

end
end FCP.BMNDilation
#print axioms FCP.BMNDilation.dilation_fixedSpace_iff
#print axioms FCP.BMNDilation.dilation_fixedCore_iff
