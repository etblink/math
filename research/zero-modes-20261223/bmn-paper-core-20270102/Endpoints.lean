import Core
import Compare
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

namespace FCP.BFSSGamma9
private def perm : Fin 9 → Fin 16 → Fin 16
  | 0 => ![
    9, 8, 11, 10, 13, 12, 15, 
    14, 1, 0, 3, 2, 5, 4, 
    7, 6
  ]
  | 1 => ![
    11, 10, 9, 8, 15, 14, 13, 
    12, 3, 2, 1, 0, 7, 6, 
    5, 4
  ]
  | 2 => ![
    14, 15, 12, 13, 10, 11, 8, 
    9, 6, 7, 4, 5, 2, 3, 
    0, 1
  ]
  | 3 => ![
    10, 11, 8, 9, 14, 15, 12, 
    13, 2, 3, 0, 1, 6, 7, 
    4, 5
  ]
  | 4 => ![
    12, 13, 14, 15, 8, 9, 10, 
    11, 4, 5, 6, 7, 0, 1, 
    2, 3
  ]
  | 5 => ![
    15, 14, 13, 12, 11, 10, 9, 
    8, 7, 6, 5, 4, 3, 2, 
    1, 0
  ]
  | 6 => ![
    13, 12, 15, 14, 9, 8, 11, 
    10, 5, 4, 7, 6, 1, 0, 
    3, 2
  ]
  | 7 => ![
    8, 9, 10, 11, 12, 13, 14, 
    15, 0, 1, 2, 3, 4, 5, 
    6, 7
  ]
  | 8 => ![
    0, 1, 2, 3, 4, 5, 6, 
    7, 8, 9, 10, 11, 12, 13, 
    14, 15
  ]

/-- The exact ±1 coefficient in that entry. -/
private def sign : Fin 9 → Fin 16 → ℤ
  | 0 => ![
    1, -1, 1, -1, 1, -1, 1, 
    -1, -1, 1, -1, 1, -1, 1, 
    -1, 1
  ]
  | 1 => ![
    1, 1, -1, -1, 1, 1, -1, 
    -1, -1, -1, 1, 1, -1, -1, 
    1, 1
  ]
  | 2 => ![
    1, -1, -1, 1, 1, -1, -1, 
    1, -1, 1, 1, -1, -1, 1, 
    1, -1
  ]
  | 3 => ![
    1, -1, -1, 1, -1, 1, 1, 
    -1, -1, 1, 1, -1, 1, -1, 
    -1, 1
  ]
  | 4 => ![
    1, -1, 1, -1, -1, 1, -1, 
    1, -1, 1, -1, 1, 1, -1, 
    1, -1
  ]
  | 5 => ![
    1, 1, 1, 1, -1, -1, -1, 
    -1, -1, -1, -1, -1, 1, 1, 
    1, 1
  ]
  | 6 => ![
    1, 1, -1, -1, -1, -1, 1, 
    1, -1, -1, 1, 1, 1, 1, 
    -1, -1
  ]
  | 7 => ![
    1, 1, 1, 1, 1, 1, 1, 
    1, 1, 1, 1, 1, 1, 1, 
    1, 1
  ]
  | 8 => ![
    1, 1, 1, 1, 1, 1, 1, 
    1, -1, -1, -1, -1, -1, -1, 
    -1, -1
  ]

/-- The nine integer signed-permutation gamma matrices. -/
private def gammaInt (a : Fin 9) : Matrix (Fin 16) (Fin 16) ℤ :=
  fun i j => if perm a i = j then sign a i else 0


def gamma (a : OAI.BFSSQuantum.SpaceIndex) : OAI.BFSSQuantum.GammaMatrix :=
  (gammaInt a).map (Int.castRingHom ℝ)


end FCP.BFSSGamma9
namespace FCP.BFSSSU2PhysicalDomainL6G3
open OAI.BFSSQuantum
abbrev SourceEnd (N : ℕ) := Module.End ℂ (SmoothCore N)
end FCP.BFSSSU2PhysicalDomainL6G3
namespace FCP.BFSSSU2PhysicalDomainL6G4A
noncomputable section
open OAI.BFSSQuantum
open OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2PhysicalDomainL6G3

abbrev BosonLabel (N : ℕ) := SpaceIndex × ColorIndex N

def sourceD {N : ℕ} (u : BosonLabel N) : SourceEnd N :=
  coordinateDerivative u.1 u.2

def sourceP {N : ℕ} (u : BosonLabel N) : SourceEnd N :=
  position u.1 u.2


end
end FCP.BFSSSU2PhysicalDomainL6G4A
namespace FCP.RotationAlgebra
noncomputable section
open FCP.BMNFinite
variable {A C : Type*} [Ring A] [Algebra ℂ A] [Fintype C]
variable (G : Space → Mat) (f : C → C → C → ℝ) (x p : Space → C → A) (t : Spin → C → A)

/-- `x_i · p_j - x_j · p_i - (i/4) t γ^iγ^j t`. -/
def J (i j : Space) : A :=
  ∑ a, (x i a * p j a - x j a * p i a) -
    (Complex.I / 4) • ∑ β, ∑ β', ∑ a, (((G i * G j) β β' : ℝ) : ℂ) • (t β a * t β' a)


end
end FCP.RotationAlgebra
namespace FCP.CoreRotation
noncomputable section
open OAI.BFSSQuantum FCP.RotationAlgebra FCP.BFSSSU2PhysicalDomainL6G3 FCP.BFSSSU2PhysicalDomainL6G4A
variable {N : ℕ}

def momentum (k : SpaceIndex) (a : ColorIndex N) : SourceEnd N := (-Complex.I) • sourceD (k, a)
def coord (k : SpaceIndex) (a : ColorIndex N) : SourceEnd N := sourceP (k, a)
def majorana (M : AlgebraData N) (β : SpinIndex) (a : ColorIndex N) : SourceEnd N := M.fermionAction β a


def rotation (M : AlgebraData N) (i j : SpaceIndex) : SourceEnd N := J M.gamma coord momentum (majorana M) i j
end
end FCP.CoreRotation
namespace FCP.BMNMassCore
open OAI.BFSSQuantum FCP.BFSSSU2PhysicalDomainL6G3
noncomputable section
variable {N : ℕ}
local notation "Axis" => SpaceIndex
def paperJ (M : AlgebraData N) (i j : Axis) : SourceEnd N := -CoreRotation.rotation M i j
end
end FCP.BMNMassCore
namespace FCP.BMNFinite
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
abbrev Index := Fin 3 × Fin 16
abbrev Pair := Index × Index × Bool

def colorPairs (i j : Fin 9) (c : Fin 3) : List Pair :=
  (pairList i j).map fun p => ((c,p.1),(c,p.2.1),p.2.2)
def allPairs (i j : Fin 9) : List Pair :=
  colorPairs i j 0 ++ colorPairs i j 1 ++ colorPairs i j 2


def signed {A : Type*} [Ring A] (b : Bool) (a : A) : A := if b then -a else a
def normal {A ι : Type*} [Ring A] [Algebra ℝ A] (theta : ι → A) (i : ι) : A := Real.sqrt 2 • theta i
section
variable {A : Type*} [Ring A] [Algebra ℝ A]
def bivector (d : Index → A) (p : Pair) : A :=
  signed p.2.2 (d p.1 * d p.2.1)

def spinFactors (d : Index → A) (i j : Fin 9) : List A :=
  (allPairs i j).map (bivector d)


end
theorem gamma_row (i : Fin 9) (p q : Fin 16) :
    FCP.BFSSGamma9.gamma i p q =
      if rowPerm i p = q then (rowSign i p : ℝ) else 0 := by
  change ((if rowPerm i p = q then rowSign i p else 0 : ℤ) : ℝ) = _
  split <;> simp_all

theorem gamma_plane (i j : Fin 9) (p q : Fin 16) :
    (FCP.BFSSGamma9.gamma i * FCP.BFSSGamma9.gamma j) p q =
      if partner i j p = q then (coeff i j p : ℝ) else 0 := by
  classical
  rw [Matrix.mul_apply]
  simp only [gamma_row]
  rw [Finset.sum_eq_single (rowPerm i p)]
  · simp [partner, coeff, rowPerm, rowSign]
    split <;> simp_all
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

abbrev Op := Fermion 2 →L[ℂ] Fermion 2
def theta (M : AlgebraData 2) (p : Index) : Op := M.theta p.2 p.1

theorem theta_car (M : AlgebraData 2) (p q : Index) :
    theta M p * theta M q + theta M q * theta M p = if p = q then 1 else 0 := by
  have h := M.theta_CAR p.2 q.2 p.1 q.1
  change theta M p * theta M q + theta M q * theta M p = _ at h
  by_cases hpq : p = q
  · subst q
    simpa using h
  · have hne : ¬(p.2 = q.2 ∧ p.1 = q.1) := by
      rintro ⟨h₂,h₁⟩
      exact hpq (Prod.ext h₁ h₂)
    simpa [hne,hpq] using h

def sourceMajorana (M : AlgebraData 2) : Index → Op := normal (theta M)


variable (i j : SpaceIndex)
def coreRate (M : AlgebraData 2) : Module.End ℂ (SmoothCore 2) :=
  (TestFunction.postcompCLM ((1/4:ℝ) • (spinFactors (sourceMajorana M) i j).sum : Op)).toLinearMap +
  ∑ c : ColorIndex 2, ((position i c).comp (coordinateDerivative j c) -
    (position j c).comp (coordinateDerivative i c))


end
end FCP.BMNFinite
