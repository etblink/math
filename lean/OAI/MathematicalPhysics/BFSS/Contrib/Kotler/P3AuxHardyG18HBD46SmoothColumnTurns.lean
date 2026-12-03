import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD34FixedSecondChargeSpinColumn
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD44SpinFiniteTurns
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD45OrbitalFiniteTurns
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Smooth representatives of Hilbert-space intertwiners satisfy the literal signed-turn equations. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD46
noncomputable section
open MeasureTheory OAI.BFSSQuantum
open OAI.BFSSQuantum.AlgebraData (coreToL2 coreToL2_ae)
open FCP.BFSSSU2GaugeG1A
open FCP.BFSSP3AuxHardyG18B FCP.BFSSP3AuxHardyG18C FCP.BFSSP3AuxHardyG18E
open FCP.BFSSP3AuxHardyG18F FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18HBD7
open FCP.BFSSP3AuxHardyG18HBD8 FCP.BFSSP3AuxHardyG18HBD11 FCP.BFSSP3AuxHardyG18HBD20
open FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32
open FCP.BFSSP3AuxHardyG18HBD33 FCP.BFSSP3AuxHardyG18HBD34
open FCP.BFSSP3AuxHardyG18HBD44 FCP.BFSSP3AuxHardyG18HBD45
open scoped BigOperators

attribute [local instance] pairedRotationAmbient_topologicalGroup

/-- Smooth columns whose L² images intertwine the paired compact rotations. -/
def PairedSmoothColumnIntertwines (η : SpinIndex → SmoothCore 2) : Prop :=
  ∀ (g : PairedRotationGroup) (a : SpinIndex),
    pairedRotationAction g (coreToL2 (η a)) =
      ∑ b : SpinIndex, (↑(pairedRotationSpinMatrix (g : RotationAmbient) b a) : ℂ) •
        coreToL2 (η b)

private theorem smoothCore_eq_of_coreToL2_eq {f g : SmoothCore 2}
    (h : coreToL2 f = coreToL2 g) : f = g := by
  have hf := coreToL2_ae f
  rw [h] at hf
  have hfg : (f : Boson 2 → Fermion 2) =ᵐ[volume] (g : Boson 2 → Fermion 2) :=
    hf.symm.trans (coreToL2_ae g)
  have hpoint : (f : Boson 2 → Fermion 2) = (g : Boson 2 → Fermion 2) :=
    (Continuous.ae_eq_iff_eq (volume : Measure (Boson 2)) f.continuous g.continuous).mp hfg
  exact DFunLike.coe_injective hpoint

#check smoothCore_eq_of_coreToL2_eq

private theorem pairedPlaneColumn_pointwise (η : SpinIndex → SmoothCore 2)
    (hc : PairedSmoothColumnIntertwines η) (i : RotationIndex) (t : ℝ)
    (a : SpinIndex) (X : Boson 2) :
    planeFiber pairedAlgebraData i.val t (η a (orbitalPlaneIsometry i.val t X)) =
      momentColumn (fun b Y => η b Y)
        (fun b => (↑(realSpinPlaneRotation pairedAlgebraData i.val t b a) : ℂ)) X := by
  have hg : pairedRotationGenerator (i, t) ∈ pairedCompactRotationGroup :=
    (Subgroup.le_topologicalClosure (Subgroup.closure (Set.range pairedRotationGenerator)))
      (Subgroup.subset_closure (Set.mem_range_self (i, t)))
  let g : PairedRotationGroup := ⟨pairedRotationGenerator (i, t), hg⟩
  let c : SpinIndex → ℂ := fun b => ↑(realSpinPlaneRotation pairedAlgebraData i.val t b a)
  let m : SmoothCore 2 := ∑ b : SpinIndex, c b • η b
  have hL2 := hc g a
  change pairedRotationL2 (pairedRotationGenerator (i, t)) (coreToL2 (η a)) =
    ∑ b : SpinIndex, c b • coreToL2 (η b) at hL2
  rw [pairedRotationL2_generator, pairedPlaneL2Action_core] at hL2
  have hmL2 : coreToL2 m = ∑ b : SpinIndex, c b • coreToL2 (η b) := by
    change coreToL2 (∑ b : SpinIndex, c b • η b) = _
    simp only [map_sum, map_smul]
  have hcore : pairedPlaneCoreAction i.val t (η a) = m :=
    smoothCore_eq_of_coreToL2_eq (hL2.trans hmL2.symm)
  let ev : SmoothCore 2 →ₗ[ℂ] Fermion 2 :=
    { toFun := fun f => f X
      map_add' := fun f h => rfl
      map_smul' := fun s f => rfl }
  calc
    _ = pairedPlaneCoreAction i.val t (η a) X :=
      (pairedPlaneCoreAction_apply i.val t (η a) X).symm
    _ = ev m := congrArg (fun f : SmoothCore 2 => f X) hcore
    _ = _ := by
      change ev (∑ b : SpinIndex, c b • η b) = ∑ b : SpinIndex, c b • η b X
      exact map_sum ev (fun b : SpinIndex => c b • η b) Finset.univ

#check pairedPlaneColumn_pointwise

theorem pairedSmoothColumn_half_turn (η : SpinIndex → SmoothCore 2)
    (hc : PairedSmoothColumnIntertwines η) (i : SpaceIndex) (hi : i ≠ 8)
    (a : SpinIndex) (X : Boson 2) :
    halfFiber pairedAlgebraData i (η a (halfSpatial i X)) =
      momentColumn (fun b Y => η b Y) (fun b => halfSpin pairedAlgebraData i b a) X := by
  have hspin (b : SpinIndex) :
      (↑(realSpinPlaneRotation pairedAlgebraData i Real.pi b a) : ℂ) =
        halfSpin pairedAlgebraData i b a :=
    congrArg (fun A : Matrix SpinIndex SpinIndex ℂ => A b a)
      (realSpinPlaneRotation_pi_map pairedAlgebraData i hi)
  calc
    halfFiber pairedAlgebraData i (η a (halfSpatial i X)) =
        planeFiber pairedAlgebraData i Real.pi (η a (orbitalPlaneIsometry i Real.pi X)) :=
      congrArg (fun Y : Boson 2 => planeFiber pairedAlgebraData i Real.pi (η a Y))
        (orbitalPlaneIsometry_pi i X).symm
    _ = momentColumn (fun b Y => η b Y)
        (fun b => (↑(realSpinPlaneRotation pairedAlgebraData i Real.pi b a) : ℂ)) X :=
      pairedPlaneColumn_pointwise η hc ⟨i, hi⟩ Real.pi a X
    _ = _ := congrArg (fun v : SpinIndex → ℂ => momentColumn (fun b Y => η b Y) v X)
      (funext hspin)

#print axioms pairedSmoothColumn_half_turn

theorem pairedSmoothColumn_quarter_turn (η : SpinIndex → SmoothCore 2)
    (hc : PairedSmoothColumnIntertwines η) (i : SpaceIndex) (hi : i ≠ 8)
    (a : SpinIndex) (X : Boson 2) :
    quarterFiber pairedAlgebraData i (η a (quarterSpatial i X)) =
      momentColumn (fun b Y => η b Y) (fun b => quarterSpin pairedAlgebraData i b a) X := by
  have hspin (b : SpinIndex) :
      (↑(realSpinPlaneRotation pairedAlgebraData i (Real.pi / 2) b a) : ℂ) =
        quarterSpin pairedAlgebraData i b a :=
    congrArg (fun A : Matrix SpinIndex SpinIndex ℂ => A b a)
      (FCP.BFSSP3AuxHardyG18HBD44.realSpinPlaneRotation_pi_div_two_map pairedAlgebraData i hi)
  calc
    quarterFiber pairedAlgebraData i (η a (quarterSpatial i X)) =
        planeFiber pairedAlgebraData i (Real.pi / 2) (η a (orbitalPlaneIsometry i (Real.pi / 2) X)) :=
      congrArg (fun Y : Boson 2 => planeFiber pairedAlgebraData i (Real.pi / 2) (η a Y))
        (orbitalPlaneIsometry_pi_div_two i X).symm
    _ = momentColumn (fun b Y => η b Y)
        (fun b => (↑(realSpinPlaneRotation pairedAlgebraData i (Real.pi / 2) b a) : ℂ)) X :=
      pairedPlaneColumn_pointwise η hc ⟨i, hi⟩ (Real.pi / 2) a X
    _ = _ := congrArg (fun v : SpinIndex → ℂ => momentColumn (fun b Y => η b Y) v X)
      (funext hspin)

#print axioms pairedSmoothColumn_quarter_turn
end
end FCP.BFSSP3AuxHardyG18HBD46
