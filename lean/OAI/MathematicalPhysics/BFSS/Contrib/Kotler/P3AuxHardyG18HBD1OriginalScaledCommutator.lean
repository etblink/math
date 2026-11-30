import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HAGenericExponential
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3M4W0C2B0NOriginalSource48RealComplexCoefficientAdapter

/-! Transport and scale the original Majorana commutator column. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSP3AuxHardyG18HBD1
noncomputable section
open OAI.BFSSQuantum
open FCP.BFSSS1V0 FCP.BFSSP3AuxHardyG18G
open FCP.BFSSSource48NormalizedFockGamma
open FCP.BFSSP3M4W0C2B0NOriginalSource48RealComplexCoefficientAdapter
open scoped BigOperators

set_option maxRecDepth 4096 in
set_option diagnostics true in
/-- Use the qualified column conversion and scaling on native abstract operands. -/
theorem native_scale_real_column (K : Op) (g : Source48Label → Op)
    (C : Matrix Source48Label Source48Label ℝ) (z : ℂ) (q : Source48Label)
    (h : K * g q - g q * K = ∑ p : Source48Label, C p q • g p) :
    (z • K) * g q - g q * (z • K) =
      ∑ p : Source48Label, (z • C.map Complex.ofReal) p q • g p := by
  have hComplex : K * g q - g q * K =
      ∑ p : Source48Label, (originalSource48_complexify C) p q • g p :=
    h.trans (originalSource48Fock_real_column_to_complex C g q)
  change (z • K) * g q - g q * (z • K) =
    ∑ p : Source48Label, (z * (originalSource48_complexify C) p q) • g p
  exact FCP.BFSSP3AuxHardyG18HA.scale_commutator_op
    (H := Fermion 2) (ι := Source48Label) K g
    (fun p => (originalSource48_complexify C) p q) z q hComplex

def planeCoefficients (M : AlgebraData 2) (i : SpaceIndex) (t : ℝ) :
    Matrix Source48Label Source48Label ℂ :=
  (t : ℂ) • (planeMatrix M i).map Complex.ofReal

attribute [local irreducible] sourceNormalizedGamma planeK

set_option maxRecDepth 4096 in
set_option diagnostics true in
/-- Specialize to the exact original plane generator and Majorana family. -/
theorem scaled_plane_commutator (M : AlgebraData 2) (i : SpaceIndex)
    (t : ℝ) (q : Source48Label) :
    ((t : ℂ) • planeK M i) * sourceNormalizedGamma q -
      sourceNormalizedGamma q * ((t : ℂ) • planeK M i) =
      ∑ p : Source48Label, planeCoefficients M i t p q • sourceNormalizedGamma p :=
  native_scale_real_column (planeK M i) sourceNormalizedGamma (planeMatrix M i)
    (t : ℂ) q (planeK_commutator M i q)

#print axioms native_scale_real_column
#print axioms scaled_plane_commutator
end
end FCP.BFSSP3AuxHardyG18HBD1
