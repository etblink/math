import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Exact replay arithmetic and algebraic Gaussian ingredients for FIXED52. -/

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52ScalarMargin

def replayMass : ℚ := 353361761469770952048034955101861314317019894832640890777443109532699057703298080440320000 / 62444510348188809411668892530031145348540041

def replayOrdinaryEnergy : ℚ := 111888798692581447430837482921142946048880751023348079243123030531258191100509218171099545600 / 472642498825441098436921847559805739143099570329

def replayRadialEnergy : ℚ := 29046496703058388802687014931973216494564308185604774048223881148342358847302002661165472153600 / 13706632465937791854670733579234366435149887539541

def replayRatio : ℚ := 43584846184683878237240624233734291917499757627896357241052451195091403005527966647 / 115578264004552653052651465952118725111931836509197217474191695430184864796596217088

def replayKernelFloor : ℚ := 2142791987446727109734241562750810207218651548128476490888434479764836925009938083 / 481576100018969387719381108133828021299715985454988406142465397625770269985817571200

theorem replay_mass_pos : 0 < replayMass := by
  norm_num [replayMass]

theorem replay_ratio_nonneg : 0 ≤ replayRatio := by
  norm_num [replayRatio]

theorem replay_ratio_eq :
    (replayRadialEnergy + replayOrdinaryEnergy / 16) / replayMass = replayRatio := by
  norm_num [replayRadialEnergy, replayOrdinaryEnergy, replayMass, replayRatio]

theorem replay_quarter_margin_eq :
    25 * replayMass - 66 * (replayRadialEnergy + replayOrdinaryEnergy / 16) =
      58694014720755966062150323746037382892264614288466687083358852520591507421498013657333760000 / 93242397727467971800481180811118139014625085303 := by
  norm_num [replayRadialEnergy, replayOrdinaryEnergy, replayMass]

theorem replay_quarter_margin_pos :
    0 < 25 * replayMass - 66 * (replayRadialEnergy + replayOrdinaryEnergy / 16) := by
  rw [replay_quarter_margin_eq]
  norm_num

theorem replay_floor_eq : 1 - (66 / 25 : ℚ) * replayRatio = replayKernelFloor := by
  norm_num [replayRatio, replayKernelFloor]

theorem replay_floor_gt_one_div_225 : (1 / 225 : ℚ) < replayKernelFloor := by
  norm_num [replayKernelFloor]

/-- Transfer one-sided source bounds that use the same positive scale. -/
theorem source_ratio_le {M E c : ℝ} (hc : 0 < c)
    (hM : c * (replayMass : ℝ) ≤ M)
    (hE : E ≤ c * ((replayRadialEnergy + replayOrdinaryEnergy / 16 : ℚ) : ℝ)) :
    E / M ≤ (replayRatio : ℝ) := by
  have hm : 0 < (replayMass : ℝ) := by exact_mod_cast replay_mass_pos
  have hq : 0 ≤ (replayRatio : ℝ) := by exact_mod_cast replay_ratio_nonneg
  have hId : ((replayRadialEnergy + replayOrdinaryEnergy / 16 : ℚ) : ℝ) =
      (replayRatio : ℝ) * (replayMass : ℝ) := by
    have hr := (div_eq_iff (ne_of_gt replay_mass_pos)).mp replay_ratio_eq
    exact_mod_cast hr
  apply (div_le_iff₀ ((mul_pos hc hm).trans_le hM)).mpr
  calc
    E ≤ c * ((replayRadialEnergy + replayOrdinaryEnergy / 16 : ℚ) : ℝ) := hE
    _ = (replayRatio : ℝ) * (c * (replayMass : ℝ)) := by rw [hId]; ring
    _ ≤ (replayRatio : ℝ) * M := mul_le_mul_of_nonneg_left hM hq

theorem kernel_floor_le {κ q : ℝ} (hκ : κ ≤ 66 / 25) (hq₀ : 0 ≤ q)
    (hq : q ≤ (replayRatio : ℝ)) :
    (replayKernelFloor : ℝ) ≤ 1 - κ * q := by
  have hfloor : 1 - (66 / 25 : ℝ) * (replayRatio : ℝ) = (replayKernelFloor : ℝ) := by
    have hc := congrArg (fun r : ℚ => (r : ℝ)) replay_floor_eq
    push_cast at hc
    exact hc
  rw [← hfloor]
  have hmul : κ * q ≤ (66 / 25 : ℝ) * (replayRatio : ℝ) :=
    (mul_le_mul_of_nonneg_right hκ hq₀).trans (mul_le_mul_of_nonneg_left hq (by norm_num))
  linarith

theorem aligned_determinant_factor (a b c : ℝ) :
    let γ := (a + c) / 2
    let h := (a - b) / 2
    let k := (c - b) / 2
    (γ - h) * (γ - k) - h * k = γ * b := by
  dsimp
  ring

theorem orientation_factor_pos {a b c t : ℝ} (hb : 0 < b) (hba : b ≤ a) (hbc : b ≤ c)
    (ht : t ^ 2 ≤ 1) :
    let γ := (a + c) / 2
    let h := (a - b) / 2
    let k := (c - b) / 2
    0 < (γ - h) * (γ - k) - h * k * t ^ 2 := by
  dsimp
  have hγ : 0 < (a + c) / 2 := by linarith
  have hh : 0 ≤ (a - b) / 2 := div_nonneg (sub_nonneg.mpr hba) (by norm_num)
  have hk : 0 ≤ (c - b) / 2 := div_nonneg (sub_nonneg.mpr hbc) (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left ht (mul_nonneg hh hk)
  have halign := aligned_determinant_factor a b c
  dsimp at halign
  exact (mul_pos hγ hb).trans_le (by linarith)

/-- Sylvester reduction applies to coincident axes as well as independent axes. -/
theorem paired_gaussian_determinant (γ h k : ℝ) (hγ : γ ≠ 0)
    (n m : Fin 3 → ℝ) (hn : (∑ i, n i * n i) = 1) (hm : (∑ i, m i * m i) = 1) :
    Matrix.det (γ • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
        (h • Matrix.vecMulVec n n + k • Matrix.vecMulVec m m)) =
      γ * ((γ - h) * (γ - k) - h * k * (∑ i, n i * m i) ^ 2) := by
  let U : Matrix (Fin 3) (Fin 2) ℝ := fun i j => ![h * n i, k * m i] j
  let V : Matrix (Fin 2) (Fin 3) ℝ := fun i j => ![n j, m j] i
  let t : ℝ := ∑ i, n i * m i
  have huv : U * V = h • Matrix.vecMulVec n n + k • Matrix.vecMulVec m m := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [U, V, Matrix.vecMulVec_apply, mul_assoc]
  have hs (x y : Fin 3 → ℝ) (z : ℝ) :
      (∑ i, x i * (z * y i)) = z * ∑ i, x i * y i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => mul_left_comm (x i) z (y i))
  have hswap : (∑ i, m i * n i) = t :=
    Finset.sum_congr rfl (fun i _ => mul_comm (m i) (n i))
  have hvu : V * U = !![h, k * t; h * t, k] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rw [Matrix.mul_apply]
    · change (∑ i, n i * (h * n i)) = h
      rw [hs, hn, mul_one]
    · change (∑ i, n i * (k * m i)) = k * t
      exact hs n m k
    · change (∑ i, m i * (h * n i)) = h * t
      rw [hs, hswap]
    · change (∑ i, m i * (k * m i)) = k
      rw [hs, hm, mul_one]
  have hfactor : γ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - U * V =
      γ • (1 - (γ⁻¹ • U) * V) := by
    rw [smul_sub, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hγ, one_smul]
  rw [← huv, hfactor, Matrix.det_smul, Matrix.det_one_sub_mul_comm, Matrix.mul_smul, hvu,
    Matrix.det_fin_two]
  change γ ^ 3 * ((1 - γ⁻¹ * h) * (1 - γ⁻¹ * k) -
    (0 - γ⁻¹ * (k * t)) * (0 - γ⁻¹ * (h * t))) =
      γ * ((γ - h) * (γ - k) - h * k * t ^ 2)
  field_simp [hγ]
  ring

noncomputable def gaussianCommonScale (b : ℝ) : ℝ :=
  Real.pi ^ 13 * Real.sqrt Real.pi / Real.sqrt b

theorem gaussian_common_scale_pos {b : ℝ} (hb : 0 < b) : 0 < gaussianCommonScale b := by
  unfold gaussianCommonScale
  exact div_pos (mul_pos (pow_pos Real.pi_pos _) (Real.sqrt_pos.2 Real.pi_pos)) (Real.sqrt_pos.2 hb)

theorem gaussian_endpoint_scale {γ b : ℝ} (hγ : 0 < γ) (hb : 0 < b) :
    (Real.pi ^ 13 * Real.sqrt Real.pi) /
        (γ ^ 4 * Real.sqrt γ * Real.sqrt (γ * b)) = gaussianCommonScale b / γ ^ 5 := by
  have hden : γ ^ 4 * Real.sqrt γ * Real.sqrt (γ * b) = Real.sqrt b * γ ^ 5 := by
    rw [Real.sqrt_mul hγ.le]
    calc
      _ = γ ^ 4 * (Real.sqrt γ ^ 2) * Real.sqrt b := by ring
      _ = _ := by rw [Real.sq_sqrt hγ.le]; ring
  rw [hden, gaussianCommonScale]
  have hs : Real.sqrt b ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hb)
  field_simp [hs, ne_of_gt hγ]

theorem orientation_substitution_hasDerivAt {d p t : ℝ} (hd : 0 < d - p * t ^ 2) :
    HasDerivAt (fun x : ℝ => x / Real.sqrt (d - p * x ^ 2))
      (d / Real.sqrt (d - p * t ^ 2) ^ 3) t := by
  have hi : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    have hdbl : HasDerivAt (fun x : ℝ => x * x) (1 * t + t * 1) t := hi.mul hi
    simpa only [pow_two, one_mul, mul_one, ← two_mul] using hdbl
  have hpoly : HasDerivAt (fun x : ℝ => d - p * x ^ 2) (-(2 * p * t)) t := by
    have hsub : HasDerivAt (fun x : ℝ => d - p * x ^ 2) (-(p * (2 * t))) t :=
      HasDerivAt.const_sub d (HasDerivAt.const_mul p hpow)
    have he : -(p * (2 * t)) = -(2 * p * t) := by ring
    exact he ▸ hsub
  let s := Real.sqrt (d - p * t ^ 2)
  have hs : s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hd)
  have hsq : s ^ 2 = d - p * t ^ 2 := Real.sq_sqrt hd.le
  have hj := hi.div (hpoly.sqrt (ne_of_gt hd)) hs
  have hvalue : (1 * s - t * (-(2 * p * t) / (2 * s))) / s ^ 2 = d / s ^ 3 := by
    have hnum : 1 * s - t * (-(2 * p * t) / (2 * s)) = d / s := by
      field_simp [hs]
      nlinarith only [hsq]
    rw [hnum]
    field_simp [hs]
  change HasDerivAt (fun x : ℝ => x / Real.sqrt (d - p * x ^ 2))
    ((1 * s - t * (-(2 * p * t) / (2 * s))) / s ^ 2) t at hj
  rw [hvalue] at hj
  exact hj

#print axioms replay_mass_pos
#print axioms replay_ratio_nonneg
#print axioms replay_ratio_eq
#print axioms replay_quarter_margin_eq
#print axioms replay_quarter_margin_pos
#print axioms replay_floor_eq
#print axioms replay_floor_gt_one_div_225
#print axioms source_ratio_le
#print axioms kernel_floor_le
#print axioms aligned_determinant_factor
#print axioms orientation_factor_pos
#print axioms paired_gaussian_determinant
#print axioms gaussian_common_scale_pos
#print axioms gaussian_endpoint_scale
#print axioms orientation_substitution_hasDerivAt

end FCP.BFSSFixed52ScalarMargin
