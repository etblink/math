import PhysicalLift
namespace OAI

/-! Orthonormal color coordinates and the literal matrix potential. -/

namespace BFSSQuantum
noncomputable section
open Matrix Finset
open scoped ComplexConjugate
namespace AlgebraData
variable {N : ℕ} (M : AlgebraData N)

def colorCombination (a : ColorIndex N → ℝ) : ColorMatrix N :=
  ∑ A, (a A : ℂ) • M.color A

def matrixCoordinate (x : Boson N) (i : SpaceIndex) : ColorMatrix N :=
  ∑ A : ColorIndex N, (x (i, A) : ℂ) • M.color A

lemma colorCombination_coeff (a : ColorIndex N → ℝ) (A : ColorIndex N) :
    (Matrix.trace (M.color A * M.colorCombination a)).re = a A := by
  simp only [colorCombination, Matrix.mul_sum, mul_smul_comm, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, M.color_orthonormal, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Complex.ofReal_re]

end AlgebraData
end
end BFSSQuantum
end OAI
namespace OAI

/-! Gauge actions on the physical Hilbert space and invariant smooth core. -/

namespace BFSSQuantum.AlgebraData
noncomputable section
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {N : ℕ} (M : AlgebraData N)

def adjointCoefficient (g : GaugeGroup N) (A B : ColorIndex N) : ℝ :=
  (Matrix.trace (M.color B * ((g : ColorMatrix N) * M.color A *
    (g : ColorMatrix N).conjTranspose))).re

structure GaugeData where
  boson : GaugeGroup N →* (Boson N ≃ₗᵢ[ℝ] Boson N)
  fermion : GaugeGroup N →* (Fermion N ≃ₗᵢ[ℂ] Fermion N)
  boson_adjoint : ∀ g x i, M.matrixCoordinate (boson g x) i =
    (g : ColorMatrix N) * M.matrixCoordinate x i * (g : ColorMatrix N).conjTranspose
  fermion_adjoint : ∀ g α A f, fermion g (M.theta α A f) =
    ∑ B : ColorIndex N, (M.adjointCoefficient g A B : ℂ) •
      M.theta α B (fermion g f)
  boson_continuous : Continuous (fun z : GaugeGroup N × Boson N => boson z.1 z.2)
  fermion_continuous : Continuous (fun z : GaugeGroup N × Fermion N => fermion z.1 z.2)

namespace GaugeData
variable {M} (G : M.GaugeData)

def bosonPullback (g : GaugeGroup N) : FullL2 N →ₗ[ℂ] FullL2 N :=
  Lp.compMeasurePreservingₗ ℂ (G.boson g) (G.boson g).measurePreserving

def fiberAction (g : GaugeGroup N) : FullL2 N →ₗ[ℂ] FullL2 N :=
  ContinuousLinearMap.compLpₗ 2 (volume : Measure (Boson N))
    (G.fermion g).toContinuousLinearEquiv.toContinuousLinearMap

def physicalSpace : Submodule ℂ (FullL2 N) :=
  ⨅ g : GaugeGroup N, LinearMap.ker (G.bosonPullback g - G.fiberAction g)

lemma physicalSpace_closed : IsClosed (G.physicalSpace : Set (FullL2 N)) := by
  have hb (g : GaugeGroup N) : Continuous (G.bosonPullback g) :=
    (Lp.compMeasurePreservingₗᵢ ℂ (G.boson g) (G.boson g).measurePreserving).continuous
  have hf (g : GaugeGroup N) : Continuous (G.fiberAction g) :=
    ((G.fermion g).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume).continuous
  rw [physicalSpace, Submodule.coe_iInf]
  change IsClosed (⋂ g : GaugeGroup N,
    {x : FullL2 N | (G.bosonPullback g - G.fiberAction g) x = 0})
  exact isClosed_iInter fun g => isClosed_eq ((hb g).sub (hf g)) continuous_const

def invariantCore : Submodule ℂ (SmoothCore N) :=
  G.physicalSpace.comap coreToL2

end GaugeData
end
end BFSSQuantum.AlgebraData
end OAI
