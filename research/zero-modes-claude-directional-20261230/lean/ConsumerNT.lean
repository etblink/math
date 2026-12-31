import PairCov
import ConsumerBridge

/-! LOCAL CANDIDATE, not qualified. The `ν` and `t` premises of the O5 consumer as matrix fields.

`nu_prem`: `(nuMat j k + nuMat k j)/2 = cof (gn P_l P_r)`; `t_prem`: the same for `tR … Btn` and `gt`; `rows_mat`: `rowsMat` is `mat`.
`sec_GC`, `sec_Cov`: the literal sections are covariant. So each premise is an identity between two fields of `MatField` (`nu_field`,
`t_field`), and one entry at diagonal points decides it. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 4096

namespace FCP.ConsumerNT
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ReducedTrial FCP.LowRecords FCP.LiteralGenerators FCP.FieldPackage
open FCP.BFSSFixed52NativePotentialBridge FCP.BFSSFixed52MassBridge FCP.BFSSFixed52KineticExpand FCP.BFSSFixed52KineticBridge
open FCP.BFSSFixed52PotentialBridge FCP.BFSSFixed52CorrExpand FCP.BFSSFixed52ACorr FCP.BFSSFixed52NativeAOps
open FCP.ConsumerBridge FCP.MatField FCP.PairCov FCP.SectionParity FCP.DiagonalForm FCP.QuarticForm FCP.InvariantPowers FCP.SeedMoments
open MvPolynomial

local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
local notation "MP" => pairedAlgebraData
local notation "GD" => FCP.BFSSSU2GaugeG4J.pairedGaugeData
local notation "Tnn" => FCP.BFSSFixed52NativeClifford.Tn MP

/-! ### The left sides -/
theorem nuA_eq (v : Fermion 2) (l r : ℕ × ℕ) (x : Boson 2) (e : SpaceIndex × ColorIndex 2) :
    nuA Sn Un (originalTrialCore MP v) l r x e = rp (sec MP v l x) (dP (sec MP v r) e x) := by
  unfold nuA; rw [sec_rowV, dP_rowD, rp_list, rowsAt_eq]
  exact double_congr _ _ fun i j => by rw [inner_rp, V_row, dV_row]; rfl
/-- `tR` in general form. -/
theorem tB_list {N : ℕ} (A : AlgebraData N) {I : Type*} {p w : Fermion N} {x : Boson N} {L R : List I} {a b : I → ℝ} {f g : I → Fermion N}
    (hp : p = lsum L a f) (hw : w = lsum R b g) (e : SpaceIndex × ColorIndex N) :
    tB (FCP.BFSSFixed52NativeClifford.Tn A) p w x e = (L.map fun i => (R.map fun j => a i * b j * rp (f i) (BtG A x e (g j))).sum).sum := by
  unfold tB; simp only [BtG_rp]; rw [hp, hw, clm_list, rp_list]
theorem tR_eq (v : Fermion 2) (l r : ℕ × ℕ) (x : Boson 2) (e : SpaceIndex × ColorIndex 2) :
    tR Sn Un (originalTrialCore MP v) Btn l r x e = tB Tnn (sec MP v l x) (sec MP v r x) x e := by
  refine Eq.trans ?_ (tB_list MP (sec_rowV v l x) (sec_rowV v r x) e).symm
  unfold tR; rw [rowsAt_eq]
  exact double_congr _ _ fun i j => by rw [inner_rp, V_row, V_row, co, co]

theorem nu_prem (l r : ℕ × ℕ) (x : Boson 2) (j k : Fin 3) :
    (nuMat Sn Un (originalTrialCore MP s₀) l r x j k + nuMat Sn Un (originalTrialCore MP s₀) l r x k j) / 2 = cof (gn (sec MP s₀ l) (sec MP s₀ r)) x.ofLp j k := by
  unfold nuMat cof gn; simp only [nuA_eq]
theorem t_prem (l r : ℕ × ℕ) (x : Boson 2) (j k : Fin 3) :
    (FCP.BFSSFixed52GradientKernels.nuOf x (fun i j => tR Sn Un (originalTrialCore MP s₀) Btn l r x (i, j)) j k +
      FCP.BFSSFixed52GradientKernels.nuOf x (fun i j => tR Sn Un (originalTrialCore MP s₀) Btn l r x (i, j)) k j) / 2 = cof (gt (sec MP s₀ l) (sec MP s₀ r)) x.ofLp j k := by
  unfold FCP.BFSSFixed52GradientKernels.nuOf cof; simp only [tR_eq, gt_at]

/-! ### The right sides -/
theorem gm_eval (x : Boson 2) (p : ℕ) (j k : Fin 3) : eval x.ofLp ((FCP.BFSSFixed52HaffIdentity.Gm ^ p) j k) = (gr x.ofLp ^ p) j k := by
  have h : (eval x.ofLp).mapMatrix (FCP.BFSSFixed52HaffIdentity.Gm ^ p) = gr x.ofLp ^ p := by
    rw [map_pow]; congr 1; ext a b
    simp [RingHom.mapMatrix_apply, FCP.BFSSFixed52HaffIdentity.Gm, FCP.BFSSFixed52GramRecursion.gram, gr, dot, cl]
  exact congrFun (congrFun h j) k
theorem sm_eq (e : ℕ × ℕ × ℕ) (x : Boson 2) : sm e x.ofLp = emon e x := by
  unfold sm emon; rw [det_vv, FCP.SeedMoments.ss_norm]; rfl
theorem rows_mat (R : List FCP.BFSSFixed52TrialRows.Row) (x : Boson 2) (j k : Fin 3) : rowsMat R x j k = mat R x.ofLp j k := by
  unfold rowsMat mat; refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  rw [ePoly_eq, gm_eval, sm_eq]; rfl

/-! ### Covariance of the sections -/
theorem sec_Cov (l : ℕ × ℕ) : Cov (sec MP s₀ l) := secE_zero l ▸ secE_cov 0 l
theorem core_GC (f : Family) (p : ℕ) : GC (originalTrialCore MP s₀ f p) := fun u x => (FCP.BFSSFixed52ActualCoreBinding.originalSeedCore_actualGauge_forward u f p x).symm
theorem sec_GC (l : ℕ × ℕ) : GC (sec MP s₀ l) := fun u x => by
  have r (ρ : BFSSFixed52.Row) : rowP MP s₀ ρ ((GD).boson u x) = (GD).fermion u (rowP MP s₀ ρ x) := by
    obtain ⟨h1, h2⟩ := FCP.BFSSFixed52ActualCoreBinding.actualColor_scalar_invariants u x
    have k := core_GC ρ.family ρ.power u x
    unfold rowP rowPolynomial; dsimp only [Function.comp_apply]
    rw [h1, h2, k, ← Complex.coe_smul, ← Complex.coe_smul, map_smul]
  have s : ∀ L : List BFSSFixed52.Row, (L.map fun ρ => (ρ.coefficient : ℝ) • rowP MP s₀ ρ ((GD).boson u x)).sum = (GD).fermion u (L.map fun ρ => (ρ.coefficient : ℝ) • rowP MP s₀ ρ x).sum := by
    intro L
    induction L with
    | nil => exact (map_zero _).symm
    | cons ρ L ih => rw [List.map_cons, List.sum_cons, ih, r, List.map_cons, List.sum_cons, map_add, ← Complex.coe_smul, ← Complex.coe_smul, map_smul]
  exact s _
theorem sec_cont (l : ℕ × ℕ) : Continuous (sec MP s₀ l) := (sec_growth MP s₀ l).1.continuous

/-- **Reduction of a `ν` premise** to one entry at diagonal points. -/
theorem nu_field (l r : ℕ × ℕ) (R : List FCP.BFSSFixed52TrialRows.Row) (h : ∀ σ : Fin 3 → ℝ, σ 0 * gn (sec MP s₀ l) (sec MP s₀ r) (lit σ) (8, 0) = mat R (lit σ) 0 0) (x : Boson 2) (j k : Fin 3) :
    (nuMat Sn Un (originalTrialCore MP s₀) l r x j k + nuMat Sn Un (originalTrialCore MP s₀) l r x k j) / 2 = rowsMat R x j k := by
  rw [nu_prem, rows_mat]
  exact cof_eq (gn_Co (sec_cont l) (sec_growth MP s₀ r) (sec_Cov l) (sec_Cov r) (sec_GC l) (sec_GC r)) R h _ _ _
/-- **Reduction of a `t` premise** to one entry at diagonal points. -/
theorem t_field (l r : ℕ × ℕ) (R : List FCP.BFSSFixed52TrialRows.Row) (h : ∀ σ : Fin 3 → ℝ, σ 0 * gt (sec MP s₀ l) (sec MP s₀ r) (lit σ) (8, 0) = 2 * mat R (lit σ) 0 0) (x : Boson 2) (j k : Fin 3) :
    (FCP.BFSSFixed52GradientKernels.nuOf x (fun i j => tR Sn Un (originalTrialCore MP s₀) Btn l r x (i, j)) j k +
      FCP.BFSSFixed52GradientKernels.nuOf x (fun i j => tR Sn Un (originalTrialCore MP s₀) Btn l r x (i, j)) k j) / 2 = 2 * rowsMat R x j k := by
  have d (y : Pt) (j k : Fin 3) : mat (R.map fun r => (r.1, r.2.1, 2 * r.2.2)) y j k = 2 * mat R y j k := by
    unfold mat; rw [List.map_map, ← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun r _ => by dsimp only [Function.comp_apply]; push_cast; ring)
  rw [t_prem, rows_mat, ← d]
  exact cof_eq (gt_Co (sec_cont l) (sec_cont r) (sec_Cov l) (sec_Cov r) (sec_GC l) (sec_GC r)) _ (fun σ => (h σ).trans (d _ _ _).symm) _ _ _

#print axioms nu_field
#print axioms t_field
end
end FCP.ConsumerNT
