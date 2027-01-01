import DirectOdd
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSCSQG0LiteralPhysicalSquare

/-! Draft for a separate-module replay on the paired model. -/
set_option autoImplicit false
namespace FCP.BMNDilation
open FCP.BMNMassCore
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BMNR1
open FCP.BFSSSU2GaugeG1A FCP.BFSSSU2GaugeG4J FCP.BFSSSU2Full

theorem paired_gamma_binding (i : SpaceIndex) : pairedAlgebraData.gamma i = G i :=
  (pairedAlgebraData_gamma i).trans (concreteAlgebraData_gamma i)

noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
set_option maxHeartbeats 600000 in
theorem paired_named_excess (h m : ℝ) (hh : 0 < h) (j : V →ₗ[ℂ] SmoothCore 2)
    (R : ℤ → V →ₗ[ℂ] V)
    (idem : ∀ i g, R i (R i g) = R i g)
    (disj : ∀ i l, i ≠ l → ∀ g, R i (R l g) = 0)
    (symm : ∀ i g z, (inner ℂ (image pairedAlgebraData h m j 0 (R i g)) (image pairedAlgebraData h m j 0 z)).re =
      (inner ℂ (image pairedAlgebraData h m j 0 g) (image pairedAlgebraData h m j 0 (R i z))).re)
    (f : V) (hin : HasSum (fun i => coreToL2 (j (R i f))) (coreToL2 (j f)))
    (ho : ∀ i l, i ≠ l → (inner ℂ (coreToL2 (j (R i f))) (coreToL2 (j (R l f)))).re = 0)
    (hf : ∀ n, j (R n f) ∈ pairedGaugeData.invariantCore)
    (h01 : ∀ n, paperJ pairedAlgebraData 0 1 (j (R n f)) = paperJ pairedAlgebraData 7 8 (j (R n f)))
    (h34 : ∀ n, paperJ pairedAlgebraData 3 4 (j (R n f)) = paperJ pairedAlgebraData 7 8 (j (R n f)))
    (h56 : ∀ n, paperJ pairedAlgebraData 5 6 (j (R n f)) = paperJ pairedAlgebraData 7 8 (j (R n f)))
    (hw : ∀ n, paperJ pairedAlgebraData 7 8 (j (R n f)) = (BMNOdd.weight n : ℂ) • j (R n f)) :
    HasSum (fun n => 4*m*(|BMNOdd.weight n| - 1/2)*‖coreToL2 (j (R n f))‖^2 +
        (if 0 ≤ BMNOdd.weight n then ‖image pairedAlgebraData h m j 1 (R n f)‖^2
        else ‖image pairedAlgebraData h m j 2 (R n f)‖^2))
      (‖image pairedAlgebraData h m j 0 f‖^2 - 2*m*‖coreToL2 (j f)‖^2) := by
  exact named_excess pairedAlgebraData paired_gamma_binding h m hh j
    (fun g => pairedGaugeData.boson g) (fun g => pairedGaugeData.fermion g)
    (fun w z hz g hg x => FCP.BFSSCSQG0Literal.physicalSquareDifference w z hz ⟨g,hg⟩ x)
    R idem disj symm f hin ho hf h01 h34 h56 hw
#print axioms paired_named_excess
end
end FCP.BMNDilation
