import SecAgreeN
import SecAgreeT
import SecAgreeV
import CoreNu
import CoreT
import CoreV
/-! LOCAL CANDIDATE, not qualified. The `ν`, `t` and `v` premises of the O5 consumer for all sixteen sections, `N = 1`.

`O5_nu_of`, `O5_t_of`, `O5_v_of`: from the core tables. **`O5_nu_all`**, **`O5_t_all`**, **`O5_v_all`**: with the proved tables, no hypothesis left. -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace FCP.DirTables
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ReducedTrial FCP.FieldPackage FCP.LiteralGenerators FCP.MatField FCP.LineRule FCP.WardDiag FCP.PairCov
open FCP.PureRecords FCP.MixedRecords FCP.HigherMoments FCP.InvariantPowers FCP.SeedMoments FCP.PotOp FCP.CoreShape FCP.QuarticForm FCP.DiagonalForm FCP.SectionParity FCP.BetaParity FCP.ConsumerBridge
open FCP.BFSSFixed52NativePotentialBridge FCP.BFSSFixed52MassBridge FCP.BFSSFixed52KineticExpand FCP.BFSSFixed52KineticBridge
open FCP.BFSSFixed52PotentialBridge FCP.BFSSFixed52CorrExpand FCP.BFSSFixed52ACorr FCP.BFSSFixed52NativeAOps
open FCP.TriangleGauge (sp)
local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
local notation "MP" => pairedAlgebraData
local notation "Tnn" => FCP.BFSSFixed52NativeClifford.Tn MP

/-- **O5 `ν` premises**, all 256 ordered pairs, `N = 1`, from the core table. -/
theorem O5_nu_of (h : ∀ p ∈ prs, Nv p.1 p.2 (nuT p.1 p.2)) {l r : ℕ × ℕ} (hl : l ∈ secs) (hr : r ∈ secs) (x : Boson 2) (j k : Fin 3) :
    (nuMat Sn Un (originalTrialCore MP s₀) l r x j k + nuMat Sn Un (originalTrialCore MP s₀) l r x k j) / 2 = 1 * rowsMat (nuRows l r) x j k := by
  have a : agN1 l r = true := List.all_eq_true.mp (agN_all hl) r hr
  unfold agN1 at a; rw [Bool.and_eq_true] at a
  rw [one_mul]; exact FCP.ConsumerNT.nu_field l r _ (fun σ => by rw [val_mat, ← val_eqR (of_decide_eq_true a.1) (eqF_eqR a.2), ← nu_sec h hl hr]; rfl) x j k
/-- **O5 `t` premises**, all 256 ordered pairs, `N = 1`, from the core table. -/
theorem O5_t_of (h : ∀ p ∈ prs, Tv p.1 p.2 (tT p.1 p.2)) {l r : ℕ × ℕ} (hl : l ∈ secs) (hr : r ∈ secs) (x : Boson 2) (j k : Fin 3) :
    (FCP.BFSSFixed52GradientKernels.nuOf x (fun i j => tR Sn Un (originalTrialCore MP s₀) Btn l r x (i, j)) j k +
      FCP.BFSSFixed52GradientKernels.nuOf x (fun i j => tR Sn Un (originalTrialCore MP s₀) Btn l r x (i, j)) k j) / 2 = 2 * 1 * rowsMat (tRows l r) x j k := by
  have a : agT1 l r = true := List.all_eq_true.mp (agT_all hl) r hr
  unfold agT1 at a; rw [Bool.and_eq_true] at a
  rw [mul_one]; exact FCP.ConsumerNT.t_field l r _ (fun σ => by
    have s := val_scale 2 (tRows l r) σ
    rw [val_mat, ← show ((2 : ℚ) : ℝ) = 2 by norm_num, ← s]
    exact ((t_sec h hl hr σ).trans (val_eqR (of_decide_eq_true a.1) (eqF_eqR a.2) σ))) x j k
/-- **O5 `v` premises**, all 256 ordered pairs, `N = 1`, from the core table. -/
theorem O5_v_of (h : ∀ a ∈ even5, ∀ b ∈ odd7, ∀ x, vf a b x = Real.sqrt 2 * evp (vT a b) x) {l r : ℕ × ℕ} (hl : l ∈ secs) (hr : r ∈ secs) (x : Boson 2) :
    rowPairY Sn Un (originalTrialCore MP s₀) CVn l r x = Real.sqrt 2 * 1 * rowsScal (vRows l r) x := by
  have a := List.all_eq_true.mp (agV_all hl) r hr
  rw [v_sec h hl hr, ev_eqS a, mul_one]; congr 1
  unfold ev frzL rowsScal; rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun row _ => by rw [ePoly_eq]; rfl)

/-- **O5 `ν` premises**, all 256 ordered pairs, `N = 1`. -/
theorem O5_nu_all {l r : ℕ × ℕ} (hl : l ∈ secs) (hr : r ∈ secs) (x : Boson 2) (j k : Fin 3) :
    (nuMat Sn Un (originalTrialCore MP s₀) l r x j k + nuMat Sn Un (originalTrialCore MP s₀) l r x k j) / 2 = 1 * rowsMat (nuRows l r) x j k := O5_nu_of N_prs hl hr x j k
/-- **O5 `t` premises**, all 256 ordered pairs, `N = 1`. -/
theorem O5_t_all {l r : ℕ × ℕ} (hl : l ∈ secs) (hr : r ∈ secs) (x : Boson 2) (j k : Fin 3) :
    (FCP.BFSSFixed52GradientKernels.nuOf x (fun i j => tR Sn Un (originalTrialCore MP s₀) Btn l r x (i, j)) j k +
      FCP.BFSSFixed52GradientKernels.nuOf x (fun i j => tR Sn Un (originalTrialCore MP s₀) Btn l r x (i, j)) k j) / 2 = 2 * 1 * rowsMat (tRows l r) x j k := O5_t_of T_prs hl hr x j k
/-- **O5 `v` premises**, all 256 ordered pairs, `N = 1`. -/
theorem O5_v_all {l r : ℕ × ℕ} (hl : l ∈ secs) (hr : r ∈ secs) (x : Boson 2) :
    rowPairY Sn Un (originalTrialCore MP s₀) CVn l r x = Real.sqrt 2 * 1 * rowsScal (vRows l r) x := O5_v_of V_all hl hr x

#print axioms O5_nu_all
#print axioms O5_t_all
#print axioms O5_v_all
end
end FCP.DirTables
