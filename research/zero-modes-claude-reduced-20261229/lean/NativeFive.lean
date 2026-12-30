import FiveFamily
import BFSSFixed52NativeAOps

/-! The five-family identity for the literal native charge, any `AlgebraData N`.

`FiveFamily.five_family` with the native operators `Tn`, `potentialOperator`, `un`, `Zn`
(`BFSSFixed52NativeClifford`). The parity hypotheses hold because the potential operator is
quadratic in the bosonic coordinates. The left side is the literal charge expression of
`native_charge_ibp_s`. `N` stays symbolic, so the fermion dimension is never unfolded. -/

set_option linter.unusedSectionVars false

namespace FCP.ReducedTrial

open MeasureTheory SchwartzMap OAI.BFSSQuantum
open FCP.BFSSFixed52ChargeIBP FCP.BFSSFixed52ChargeIBPWeighted FCP.BFSSFixed52NativeClifford
open scoped InnerProductSpace LineDeriv

noncomputable section

variable {N : ℕ} (M : AlgebraData N)

theorem cI_even (a : SpinIndex) (p : Idx N) (x : Boson N) : cI M a p (-x) = cI M a p x := by
  have hc (i : SpaceIndex) (B : ColorIndex N) :
      OAI.BFSSQuantum.AlgebraData.coordinate i B (-x) =
        -OAI.BFSSQuantum.AlgebraData.coordinate i B x := rfl
  simp only [cI, pc, hc]
  ring

theorem potential_even (a : SpinIndex) (x : Boson N) :
    FCP.BFSSMOLL2G0.potentialOperator M a (-x) = FCP.BFSSMOLL2G0.potentialOperator M a x :=
  ContinuousLinearMap.ext fun w => by simp only [B_idx, cI_even]

theorem un_even (x : Boson N) : un M (-x) = un M x := by
  simp only [un, cI_even]

theorem Zn_odd (x : Boson N) : Zn M (-x) = -Zn M x := by
  have h (a : SpinIndex) (d : SpaceIndex × ColorIndex N) :
      fderiv ℝ (FCP.BFSSMOLL2G0.potentialOperator M a) (-x) (ed d) =
        -fderiv ℝ (FCP.BFSSMOLL2G0.potentialOperator M a) x (ed d) := by
    have h1 : (fun y => FCP.BFSSMOLL2G0.potentialOperator M a (-y)) =
        FCP.BFSSMOLL2G0.potentialOperator M a := funext (potential_even M a)
    have hd (y : Boson N) := ((B_growth M a).1.differentiable (by simp)).differentiableAt (x := y)
    have h2 : HasFDerivAt (fun y => FCP.BFSSMOLL2G0.potentialOperator M a (-y)) _ x :=
      (hd (-x)).hasFDerivAt.comp x ((hasFDerivAt_id x).neg)
    rw [h1] at h2
    have h3 := congrArg (fun L : Boson N →L[ℝ] (Fermion N →L[ℂ] Fermion N) => L (ed d)) h2.fderiv
    exact neg_eq_iff_eq_neg.mp
      ((map_neg (fderiv ℝ (FCP.BFSSMOLL2G0.potentialOperator M a) (-x)) (ed d)).symm.trans h3.symm)
  simp only [Zn, h, ContinuousLinearMap.comp_neg, Finset.sum_neg_distrib, smul_neg]

/-- The weighted energy `(1/16) Σ_α ∫ ‖x‖² ‖Q_α ψ‖²` of the literal native charge. -/
def chargeEnergy (psi : 𝓢(Boson N, Fermion N)) : ℝ :=
  (1 / 16 : ℝ) * ∑ α : SpinIndex, ∫ x : Boson N, ‖x‖ ^ 2 *
    ‖(∑ i : SpaceIndex, ∑ A : ColorIndex N, ∑ b : SpinIndex,
      (-Complex.I * (M.gamma i α b : ℂ)) • M.theta b A (dpart (i, A) psi x)) +
      FCP.BFSSMOLL2G0.potentialOperator M α x (psi x)‖ ^ 2

/-- Two-sided Yukawa contraction. -/
def yG (p q : Boson N → Fermion N) (x : Boson N) : ℝ :=
  (1 / Real.sqrt 2) * (rp (p x) (Zn M x (q x)) + rp (q x) (Zn M x (p x)))

/-- Two-sided contraction with the zeroth-order weight correction. -/
def vG (p q : Boson N → Fermion N) (x : Boson N) : ℝ :=
  (1 / Real.sqrt 2) *
    (rp (p x) (Cw (Tn M) (FCP.BFSSMOLL2G0.potentialOperator M) x (q x)) +
      rp (q x) (Cw (Tn M) (FCP.BFSSMOLL2G0.potentialOperator M) x (p x)))

/-- Contraction with the first-order weight correction. -/
def bG (p q : Boson N → Fermion N) (x : Boson N) : ℝ := gB (Tn M) p q x

variable {J J' : Type*} [Fintype J] [Fintype J']

private theorem native_raw (F G : 𝓢(Boson N, ℝ)) (hF : ∀ x, F (-x) = F x) (hG : ∀ x, G (-x) = G x)
    (c : J → ℝ) (k n : J → ℕ) {p : J → Boson N → Fermion N} (hp : ∀ j, (p j).HasTemperateGrowth)
    (hph : ∀ j, Hom (n j) (p j)) (hn : ∀ j, (-1 : ℝ) ^ n j = 1)
    (c' : J' → ℝ) (k' n' : J' → ℕ) {q : J' → Boson N → Fermion N}
    (hq : ∀ j, (q j).HasTemperateGrowth) (hqh : ∀ j, Hom (n' j) (q j))
    (hn' : ∀ j, (-1 : ℝ) ^ n' j = -1) :
    (1 / 16 : ℝ) * ∑ α : SpinIndex, ∫ x : Boson N, ‖x‖ ^ 2 *
        ‖(∑ i : SpaceIndex, ∑ A : ColorIndex N, ∑ b : SpinIndex,
          (-Complex.I * (M.gamma i α b : ℂ)) •
            M.theta b A (dpart (i, A) (trial2 F G c k hp c' k' hq) x)) +
          FCP.BFSSMOLL2G0.potentialOperator M α x (trial2 F G c k hp c' k' hq x)‖ ^ 2 =
      (∫ x, blockD (un M) F c k n (fun i j => gM (p i) (p j)) (fun i j => gT (p i) (p j))
          (fun i j => gB (Tn M) (p i) (p j)) x) +
        (∫ x, blockD (un M) G c' k' n' (fun i j => gM (q i) (q j)) (fun i j => gT (q i) (q j))
          (fun i j => gB (Tn M) (q i) (q j)) x) +
        ∫ x, crossD F G c k c' k'
          (fun i j x => (1 / Real.sqrt 2) * (rp (p i x) (Zn M x (q j x)) + rp (q j x) (Zn M x (p i x))))
          (fun i j x => (1 / Real.sqrt 2) *
            (rp (p i x) (Cw (Tn M) (FCP.BFSSMOLL2G0.potentialOperator M) x (q j x)) +
              rp (q j x) (Cw (Tn M) (FCP.BFSSMOLL2G0.potentialOperator M) x (p i x)))) x := by
  rw [← five_family (Tn M) (FCP.BFSSMOLL2G0.potentialOperator M) (B_growth M) (potential_even M)
    (un M) (un_even M) (Zn M) (Zn_odd M) (hT_native M) (hBB_native M) (hskew_native M)
    (hdiv_native M) F G hF hG c k n hp hph hn c' k' n' hq hqh hn']
  refine congrArg _ (Finset.sum_congr rfl fun α _ => integral_congr_ae
    (Filter.Eventually.of_forall fun x => ?_))
  exact congrArg (fun K => ‖x‖ ^ 2 *
      ‖K + FCP.BFSSMOLL2G0.potentialOperator M α x (trial2 F G c k hp c' k' hq x)‖ ^ 2)
    (kinetic_eq M α (fun d => dpart d (trial2 F G c k hp c' k' hq) x))

/-- **Five-family identity for the literal native charge.** -/
theorem native_five_family (F G : 𝓢(Boson N, ℝ)) (hF : ∀ x, F (-x) = F x) (hG : ∀ x, G (-x) = G x)
    (c : J → ℝ) (k n : J → ℕ) {p : J → Boson N → Fermion N} (hp : ∀ j, (p j).HasTemperateGrowth)
    (hph : ∀ j, Hom (n j) (p j)) (hn : ∀ j, (-1 : ℝ) ^ n j = 1)
    (c' : J' → ℝ) (k' n' : J' → ℕ) {q : J' → Boson N → Fermion N}
    (hq : ∀ j, (q j).HasTemperateGrowth) (hqh : ∀ j, Hom (n' j) (q j))
    (hn' : ∀ j, (-1 : ℝ) ^ n' j = -1) :
    chargeEnergy M (trial2 F G c k hp c' k' hq) =
      (∫ x, blockD (un M) F c k n (fun i j => gM (p i) (p j)) (fun i j => gT (p i) (p j))
          (fun i j => bG M (p i) (p j)) x) +
        (∫ x, blockD (un M) G c' k' n' (fun i j => gM (q i) (q j)) (fun i j => gT (q i) (q j))
          (fun i j => bG M (q i) (q j)) x) +
        ∫ x, crossD F G c k c' k' (fun i j => yG M (p i) (q j)) (fun i j => vG M (p i) (q j)) x := by
  have h := native_raw M F G hF hG c k n hp hph hn c' k' n' hq hqh hn'
  have h1 : chargeEnergy M (trial2 F G c k hp c' k' hq) = _ := h
  refine h1.trans (congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_)
  · rfl
  · rfl
  · rfl

end

#print axioms native_five_family

end FCP.ReducedTrial
