import NativeBracket
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52SparsePlane
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSMSYPackedColor

/-! LOCAL CANDIDATE (not staged, not qualified). From Lean's generators to packed-coordinate equations.

For `v : Fermion 2` annihilated by the eight original star-plane generators `planeK pairedAlgebraData i`
(`i ≠ 8`) and by the colour generators `c = 1, 2`, the packed coordinates `x = packedCarrier.symm v`
satisfy:
* `packedBivectorAction (planeMatrix i) x = 0` for each star plane;
* `packedBivectorAction (planeMatrix i * planeMatrix j - planeMatrix j * planeMatrix i) x = 0`, by the
  bracket lemma of `NativeBracket` (no physical Lie-group claim);
* `packedColorPlane 0 2 x = 0` and `packedColorPlane 0 1 x = 0`, by the qualified transport lemmas
  `packed_plane02_generator` and `packed_plane01_generator`.
Colour 0 is not needed: elimination without its equations still reaches one root (measured 2026-12-22). -/
set_option autoImplicit false

namespace FCP.NativePackedEquations
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSFixed52 FCP.BFSSMSYPackedCarrier
open FCP.BFSSP3AuxHardyG18G FCP.BFSSP3M4LB1SOriginalSource48SkewMatrixFockBivector
open FCP.BFSSMSYPackedColor FCP.BFSSSU2PhysicalDomainL6G6K FCP.NativeBracket

/-- Skewness of the star-plane matrices (re-proved; the library lemma is private). -/
theorem planeMatrix_skew' (i : SpaceIndex) (p q : Source48Label) :
    planeMatrix pairedAlgebraData i p q = -(planeMatrix pairedAlgebraData i q p) := by
  let a := pairedLabelEquiv.symm p
  let b := pairedLabelEquiv.symm q
  change (if a.2 = b.2 then pairedAlgebraData.sourceSpinPlaneGenerator i 8 a.1 b.1 else 0) =
    -(if b.2 = a.2 then pairedAlgebraData.sourceSpinPlaneGenerator i 8 b.1 a.1 else 0)
  by_cases h : a.2 = b.2
  · have hs : pairedAlgebraData.sourceSpinPlaneGenerator i 8 a.1 b.1 =
        -(pairedAlgebraData.sourceSpinPlaneGenerator i 8 b.1 a.1) :=
      congrArg (fun T : GammaMatrix => T b.1 a.1)
        (pairedAlgebraData.sourceSpinPlaneGenerator_skew i 8)
    simpa only [ite_eq_left h, ite_eq_left h.symm] using hs
  · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), neg_zero]

theorem packed_of_K (A : Matrix Source48Label Source48Label ℝ) (v : Fermion 2)
    (h : originalSource48BivectorK A v = 0) : packedBivectorAction A (packedCarrier.symm v) = 0 := by
  apply packedCarrier.injective
  rw [packedBivector_intertwine, LinearIsometryEquiv.apply_symm_apply, h, map_zero]

theorem star_packed (i : SpaceIndex) (v : Fermion 2) (h : planeK pairedAlgebraData i v = 0) :
    packedBivectorAction (planeMatrix pairedAlgebraData i) (packedCarrier.symm v) = 0 :=
  packed_of_K _ v h

theorem comm_packed (i j : SpaceIndex) (v : Fermion 2) (hi : planeK pairedAlgebraData i v = 0)
    (hj : planeK pairedAlgebraData j v = 0) :
    packedBivectorAction (planeMatrix pairedAlgebraData i * planeMatrix pairedAlgebraData j -
      planeMatrix pairedAlgebraData j * planeMatrix pairedAlgebraData i) (packedCarrier.symm v) = 0 :=
  packed_of_K _ v (bivectorK_bracket_annihilates _ _ (planeMatrix_skew' i) v hi hj)

private theorem scaled_zero (k : ℂ) (hk : k ≠ 0) (y : PackedCoordinates)
    (h : k • packedCarrier y = 0) : y = 0 := by
  have h2 : packedCarrier y = 0 := (smul_eq_zero.mp h).resolve_left hk
  exact packedCarrier.injective (by rw [h2, map_zero])

private theorem sqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
  have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  exact_mod_cast this.ne'

theorem colour1_packed (v : Fermion 2)
    (h : sourceFiberFermionColorGenerator pairedAlgebraData (1 : Fin 3) v = 0) :
    packedColorPlane (0 : Fin 3) (2 : Fin 3) (packedCarrier.symm v) = 0 := by
  have e := packed_plane02_generator (packedCarrier.symm v)
  rw [LinearIsometryEquiv.apply_symm_apply, h] at e
  refine scaled_zero _ ?_ _ e.symm
  exact div_ne_zero (neg_ne_zero.mpr sqrt2_ne) two_ne_zero

theorem colour2_packed (v : Fermion 2)
    (h : sourceFiberFermionColorGenerator pairedAlgebraData (2 : Fin 3) v = 0) :
    packedColorPlane (0 : Fin 3) (1 : Fin 3) (packedCarrier.symm v) = 0 := by
  have e := packed_plane01_generator (packedCarrier.symm v)
  rw [LinearIsometryEquiv.apply_symm_apply, h] at e
  exact scaled_zero _ (div_ne_zero sqrt2_ne two_ne_zero) _ e.symm

#print axioms planeMatrix_skew'
#print axioms star_packed
#print axioms comm_packed
#print axioms colour1_packed
#print axioms colour2_packed

end FCP.NativePackedEquations
