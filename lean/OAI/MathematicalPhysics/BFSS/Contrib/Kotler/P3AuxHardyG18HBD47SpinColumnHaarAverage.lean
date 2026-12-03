import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD34FixedSecondChargeSpinColumn

/-! Haar averaging of the original paired spinor columns in full L². -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSP3AuxHardyG18HBD47
noncomputable section
open MeasureTheory OAI.BFSSQuantum
open FCP.BFSSP3AuxHardyG18HBD31 FCP.BFSSP3AuxHardyG18HBD32
open FCP.BFSSP3AuxHardyG18HBD33 FCP.BFSSP3AuxHardyG18HBD34
open scoped BigOperators Matrix.Norms.L2Operator

attribute [local instance] pairedRotationAmbient_topologicalGroup pairedCompactRotationGroup_compact

private def spinMatrix (g : PairedRotationGroup) : Matrix SpinIndex SpinIndex ℝ :=
  pairedRotationSpinMatrix (g : RotationAmbient)

private theorem spinMatrix_mul (g h : PairedRotationGroup) :
    spinMatrix (g * h) = spinMatrix g * spinMatrix h :=
  rfl

private theorem spinMatrix_one : spinMatrix 1 = 1 :=
  rfl

private def spinMix (s : Matrix SpinIndex SpinIndex ℝ) (y : SpinIndex → FullL2 2)
    (a : SpinIndex) : FullL2 2 :=
  ∑ b : SpinIndex, (↑(s b a) : ℂ) • y b

private theorem spinMix_one (y : SpinIndex → FullL2 2) (a : SpinIndex) :
    spinMix 1 y a = y a := by
  calc
    _ = (↑((1 : Matrix SpinIndex SpinIndex ℝ) a a) : ℂ) • y a := by
      unfold spinMix
      apply Finset.sum_eq_single a
      · intro b _ hba
        rw [Matrix.one_apply_ne hba, Complex.ofReal_zero, zero_smul]
      · simp
    _ = _ := by simp

private theorem spinMix_mul (s t : Matrix SpinIndex SpinIndex ℝ)
    (y : SpinIndex → FullL2 2) (a : SpinIndex) :
    spinMix (s * t) y a = spinMix t (spinMix s y) a := by
  symm
  calc
    spinMix t (spinMix s y) a = ∑ b : SpinIndex, ∑ c : SpinIndex,
        ((↑(t b a) : ℂ) * (↑(s c b) : ℂ)) • y c := by
      simp only [spinMix, Finset.smul_sum, smul_smul]
    _ = ∑ c : SpinIndex, ∑ b : SpinIndex,
        ((↑(t b a) : ℂ) * (↑(s c b) : ℂ)) • y c := Finset.sum_comm
    _ = spinMix (s * t) y a := by
      simp only [spinMix, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul,
        Finset.sum_smul, mul_comm]

private theorem map_spinMix (U : FullL2 2 →L[ℂ] FullL2 2)
    (s : Matrix SpinIndex SpinIndex ℝ) (y : SpinIndex → FullL2 2) (a : SpinIndex) :
    U (spinMix s y a) = spinMix s (fun b => U (y b)) a := by
  simp only [spinMix, map_sum, map_smul]

private def pairedSpinColumnOrbit (y : SpinIndex → FullL2 2)
    (g : PairedRotationGroup) (a : SpinIndex) : FullL2 2 :=
  spinMix (spinMatrix g⁻¹) (fun b => pairedRotationAction g (y b)) a

private theorem pairedSpinColumnOrbit_continuous (y : SpinIndex → FullL2 2) (a : SpinIndex) :
    Continuous (fun g : PairedRotationGroup => pairedSpinColumnOrbit y g a) := by
  have hs : Continuous pairedRotationSpinMatrix :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hspin : Continuous spinMatrix := hs.comp continuous_subtype_val
  unfold pairedSpinColumnOrbit spinMix
  refine continuous_finsetSum Finset.univ fun b _ => ?_
  have hentry : Continuous (fun g : PairedRotationGroup => spinMatrix g⁻¹ b a) :=
    (continuous_apply a).comp ((continuous_apply b).comp (hspin.comp continuous_inv))
  have hvector : Continuous (fun g : PairedRotationGroup => pairedRotationAction g (y b)) :=
    (pairedRotationL2_strongContinuous (y b)).comp continuous_subtype_val
  exact (Complex.continuous_ofReal.comp hentry).smul hvector

private theorem pairedSpinColumnOrbit_integrable (y : SpinIndex → FullL2 2) (a : SpinIndex) :
    Integrable (fun g => pairedSpinColumnOrbit y g a) pairedRotationHaar :=
  (pairedSpinColumnOrbit_continuous y a).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem pairedSpinColumnOrbit_translate (y : SpinIndex → FullL2 2)
    (h g : PairedRotationGroup) (a : SpinIndex) :
    pairedRotationAction h (pairedSpinColumnOrbit y g a) =
      spinMix (spinMatrix h) (pairedSpinColumnOrbit y (h * g)) a := by
  have hmul (b : SpinIndex) :
      pairedRotationAction h (pairedRotationAction g (y b)) =
        pairedRotationAction (h * g) (y b) :=
    (pairedRotationL2_mul (h : RotationAmbient) (g : RotationAmbient) (y b)).symm
  have hcoeff : spinMatrix ((h * g)⁻¹) * spinMatrix h = spinMatrix g⁻¹ := by
    rw [← spinMatrix_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  calc
    _ = spinMix (spinMatrix g⁻¹) (fun b => pairedRotationAction h (pairedRotationAction g (y b))) a :=
      map_spinMix (pairedRotationAction h) (spinMatrix g⁻¹) (fun b => pairedRotationAction g (y b)) a
    _ = spinMix (spinMatrix g⁻¹) (fun b => pairedRotationAction (h * g) (y b)) a :=
      congrArg (fun v : SpinIndex → FullL2 2 => spinMix (spinMatrix g⁻¹) v a) (funext hmul)
    _ = spinMix (spinMatrix ((h * g)⁻¹) * spinMatrix h)
        (fun b => pairedRotationAction (h * g) (y b)) a :=
      congrArg (fun s => spinMix s (fun b => pairedRotationAction (h * g) (y b)) a) hcoeff.symm
    _ = _ := spinMix_mul (spinMatrix ((h * g)⁻¹)) (spinMatrix h)
      (fun b => pairedRotationAction (h * g) (y b)) a

#check pairedSpinColumnOrbit_translate

/-- Average the output rotation against the inverse rotation on the spinor labels. -/
def pairedSpinColumnAverage (y : SpinIndex → FullL2 2) (a : SpinIndex) : FullL2 2 :=
  ∫ g, pairedSpinColumnOrbit y g a ∂pairedRotationHaar

theorem pairedSpinColumnAverage_intertwines (y : SpinIndex → FullL2 2)
    (h : PairedRotationGroup) (a : SpinIndex) :
    pairedRotationAction h (pairedSpinColumnAverage y a) =
      ∑ b : SpinIndex, (↑(pairedRotationSpinMatrix (h : RotationAmbient) b a) : ℂ) •
        pairedSpinColumnAverage y b := by
  have hterm (b : SpinIndex) :
      Integrable (fun g => (↑(spinMatrix h b a) : ℂ) • pairedSpinColumnOrbit y g b)
        pairedRotationHaar :=
    (continuous_const.smul (pairedSpinColumnOrbit_continuous y b)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ g, pairedRotationAction h (pairedSpinColumnOrbit y g a) ∂pairedRotationHaar :=
      ((pairedRotationAction h).integral_comp_comm (pairedSpinColumnOrbit_integrable y a)).symm
    _ = ∫ g, spinMix (spinMatrix h) (pairedSpinColumnOrbit y (h * g)) a ∂pairedRotationHaar := by
      apply integral_congr_ae
      filter_upwards with g
      exact pairedSpinColumnOrbit_translate y h g a
    _ = ∫ g, spinMix (spinMatrix h) (pairedSpinColumnOrbit y g) a ∂pairedRotationHaar :=
      integral_mul_left_eq_self (fun g => spinMix (spinMatrix h) (pairedSpinColumnOrbit y g) a) h
    _ = _ := by
      change (∫ g, ∑ b : SpinIndex, (↑(spinMatrix h b a) : ℂ) •
        pairedSpinColumnOrbit y g b ∂pairedRotationHaar) =
          ∑ b : SpinIndex, (↑(spinMatrix h b a) : ℂ) •
            ∫ g, pairedSpinColumnOrbit y g b ∂pairedRotationHaar
      rw [integral_finsetSum Finset.univ (fun b _ => hterm b)]
      simp only [integral_smul]

#print axioms pairedSpinColumnAverage_intertwines

theorem pairedSpinColumnAverage_eq_self (y : SpinIndex → FullL2 2)
    (hy : ∀ (g : PairedRotationGroup) (a : SpinIndex),
        pairedRotationAction g (y a) =
          ∑ b : SpinIndex, (↑(pairedRotationSpinMatrix (g : RotationAmbient) b a) : ℂ) • y b)
    (a : SpinIndex) :
    pairedSpinColumnAverage y a = y a := by
  have horbit (g : PairedRotationGroup) : pairedSpinColumnOrbit y g a = y a := by
    have hfun : (fun b => pairedRotationAction g (y b)) = spinMix (spinMatrix g) y :=
      funext (hy g)
    calc
      _ = spinMix (spinMatrix g⁻¹) (spinMix (spinMatrix g) y) a :=
        congrArg (fun v : SpinIndex → FullL2 2 => spinMix (spinMatrix g⁻¹) v a) hfun
      _ = spinMix (spinMatrix g * spinMatrix g⁻¹) y a :=
        (spinMix_mul (spinMatrix g) (spinMatrix g⁻¹) y a).symm
      _ = _ := by
        rw [← spinMatrix_mul, mul_inv_cancel, spinMatrix_one, spinMix_one]
  simp [pairedSpinColumnAverage, horbit]

#print axioms pairedSpinColumnAverage_eq_self
end
end FCP.BFSSP3AuxHardyG18HBD47
