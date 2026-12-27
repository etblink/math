import ZeroModeInvariance

/-! SUPPLEMENT to ODS1, answer to an outside reading. Not part of the gate, not qualified.

The rotation generators on core functions are the derivatives of the rotations of states, tested against any state. With compactness of the rotation group and strong continuity (`P3AuxHardyG18HBD31`, `HBD32`) this is what Peter–Weyl needs to connect T2 and T3 of `OddStatements`. -/
set_option autoImplicit false
set_option maxRecDepth 4096
namespace FCP.TurnDerivative
noncomputable section
open MeasureTheory Filter Topology OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J FCP.BFSSBIL0COriginalFockQuadraticGaugeInvariant
open FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8 FCP.BFSSP3AuxHardyG18HBD11
open FCP.BFSSP3AuxHardyG18HBD20 FCP.BFSSP3AuxHardyG18HBD24 FCP.BFSSP3AuxHardyG18HBD30 FCP.BFSSP3AuxHardyG18HBD31
open FCP.BFSSP3AuxHardyG18HBD32 FCP.BFSSP3AuxHardyG18HBD33 FCP.BFSSP3AuxHardyG18HBD63 FCP.BFSSP3AuxHardyG18HBD64
open FCP.BFSSP3AuxHardyG18HBD66B FCP.BFSSP3AuxHardyG18HBD67B
open FCP.BFSSSU2PhysicalDomainL6H5E8AU FCP.BFSSSU2PhysicalDomainL6H5E8AY FCP.BFSSSU2PhysicalDomainL6H5E8BE
open scoped Matrix.Norms.Operator
open FCP.ZeroModeInvariance FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32

theorem plane_deriv (i : SpaceIndex) (hi : i ≠ 8) (ψ : FullL2 2) (φ : SmoothCore 2) (t : ℝ) :
    HasDerivAt (fun s => inner ℂ (coreToL2 (pairedPlaneCoreAction i s φ)) ψ) (-Complex.I * inner ℂ (coreToL2 (FCP.CoreRotation.rotation pairedAlgebraData i 8 (pairedPlaneCoreAction i t φ))) ψ) t := by
  obtain ⟨R, -, hR⟩ := FCP.WeakRotation.core_bounded_support (gen i φ)
  obtain ⟨C, hC⟩ := (gen i φ).hasCompactSupport.exists_bound_of_continuous (gen i φ).continuous
  have e : ∀ s x, gen i (pairedPlaneCoreAction i s φ) x = planeFiber pairedAlgebraData i s (gen i φ (orbitalPlaneIsometry i s x)) := fun s x => by
    rw [gen_action i hi, pairedPlaneCoreAction_apply]
  have h := FCP.PairingDerivative.pairing_hasDerivAt (fun s => pairedPlaneCoreAction i s φ) (fun s => gen i (pairedPlaneCoreAction i s φ)) ψ C R (fun s x => action_deriv i hi φ x s)
    (fun s x => by rw [e, LinearIsometryEquiv.norm_map]; exact hC _)
    (fun s x hx => by
      rw [← LinearIsometryEquiv.norm_map (orbitalPlaneIsometry i s) x]
      refine hR _ fun h0 => hx ?_
      rw [e, h0, map_zero]) t
  have h1 : inner ℂ (coreToL2 (gen i (pairedPlaneCoreAction i t φ))) ψ = -Complex.I * inner ℂ (coreToL2 (FCP.CoreRotation.rotation pairedAlgebraData i 8 (pairedPlaneCoreAction i t φ))) ψ := by
    change inner ℂ (coreToL2 (Complex.I • FCP.CoreRotation.rotation pairedAlgebraData i 8 (pairedPlaneCoreAction i t φ))) ψ = _
    rw [map_smul, inner_smul_left, Complex.conj_I]
  rw [← h1]; exact h

theorem turn_core (i : RotationIndex) (t : ℝ) (φ : SmoothCore 2) : pairedRotationL2 (pairedRotationGenerator (i, t)) (coreToL2 φ) = coreToL2 (pairedPlaneCoreAction i.val t φ) :=
  (pairedRotationL2_generator i t _).trans (pairedPlaneL2Action_core i.val t φ)

/-- **The link.** `d/dt ⟨U(t) φ, ψ⟩ = -i ⟨J_{i8} φ, ψ⟩` at `t = 0`, along the one-parameter subgroups that generate the rotation group, for every core function `φ` and every state `ψ`. -/
theorem generator (i : RotationIndex) (φ : SmoothCore 2) (ψ : FullL2 2) :
    HasDerivAt (fun t : ℝ => (inner ℂ (pairedRotationL2 (pairedRotationGenerator (i, t)) (coreToL2 φ)) ψ : ℂ)) (-Complex.I * inner ℂ (coreToL2 (FCP.CoreRotation.rotation pairedAlgebraData i.val 8 φ)) ψ) 0 := by
  have h := plane_deriv i.val i.property ψ φ 0
  rw [show pairedPlaneCoreAction i.val 0 φ = φ from DFunLike.ext _ _ fun x => action_zero i.val φ x] at h
  simp only [turn_core]
  exact h

#print axioms generator
end
end FCP.TurnDerivative
