import PotDiag
import DirArrays

/-! LOCAL CANDIDATE, not qualified. The potential correction on the literal cores.

`pot_eq`: the literal potential operator is `Bs`. `cv_form`: the literal form of `CVn` is `pf`. **`vf_inv`**, `vf_cont`, `vf_mon`: the scalar
`Re⟪a, CVn(x) b⟫` of two cores is invariant, continuous, homogeneous. `occ`: `X(Γ ⊗ 1)` is `24 - 8k` on the array of block occupation `k`.
**`v_num`**: the value at an integer point as an integer sum. -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace FCP.PotOp
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ReducedTrial FCP.FieldPackage FCP.LiteralGenerators FCP.CasimirAlgebra FCP.ColourSpin FCP.CarBilinear
open FCP.DiagonalForm FCP.QuarticForm FCP.InvariantPowers FCP.SeedMoments FCP.SectionParity FCP.CoreShape FCP.MatField FCP.PairCov FCP.LineRule FCP.WardDiag FCP.BetaParity
open FCP.BFSSFixed52NativeAOps
open FCP.TriangleGauge (sp)
open scoped InnerProductSpace

local notation "MP" => pairedAlgebraData
local notation "Tnn" => FCP.BFSSFixed52NativeClifford.Tn MP

section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
/-- Collecting the sixfold sum of the potential operator. -/
theorem six {c : Fin 9 → Fin 9 → Fin 3 → Fin 3 → Fin 3 → Fin 16 → ℝ} (θ : Fin 16 → Fin 3 → V →L[ℂ] V) (M : Fin 3 → Fin 16 → ℝ) (h : ∀ A b, ∑ B, ∑ C, ∑ i, ∑ j, c i j A B C b = M A b) (w : V) :
    ∑ i, ∑ j, ∑ A, ∑ B, ∑ C, ∑ b, ((c i j A B C b : ℝ) : ℂ) • θ b A w = ∑ A, ∑ b, M A b • θ b A w := by
  have e : ∑ A, ∑ b, M A b • θ b A w = ∑ A, ∑ b, ∑ B, ∑ C, ∑ i, ∑ j, ((c i j A B C b : ℝ) : ℂ) • θ b A w := by
    refine sum_congr rfl fun A _ => sum_congr rfl fun b _ => ?_
    rw [← h, sum_smul]; refine sum_congr rfl fun B _ => ?_
    rw [sum_smul]; refine sum_congr rfl fun C _ => ?_
    rw [sum_smul]; refine sum_congr rfl fun i _ => ?_
    rw [sum_smul]; exact sum_congr rfl fun j _ => (Complex.coe_smul _ _).symm
  rw [e]
  calc _ = ∑ i, ∑ A, ∑ j, ∑ B, ∑ C, ∑ b, ((c i j A B C b : ℝ) : ℂ) • θ b A w := sum_congr rfl fun i _ => sum_comm
    _ = ∑ A, ∑ i, ∑ j, ∑ B, ∑ C, ∑ b, ((c i j A B C b : ℝ) : ℂ) • θ b A w := sum_comm
    _ = _ := sum_congr rfl fun A _ => ?_
  calc _ = ∑ i, ∑ j, ∑ B, ∑ b, ∑ C, ((c i j A B C b : ℝ) : ℂ) • θ b A w := sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun B _ => sum_comm
    _ = ∑ i, ∑ j, ∑ b, ∑ B, ∑ C, ((c i j A B C b : ℝ) : ℂ) • θ b A w := sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_comm
    _ = ∑ i, ∑ b, ∑ j, ∑ B, ∑ C, ((c i j A B C b : ℝ) : ℂ) • θ b A w := sum_congr rfl fun i _ => sum_comm
    _ = ∑ b, ∑ i, ∑ j, ∑ B, ∑ C, ((c i j A B C b : ℝ) : ℂ) • θ b A w := sum_comm
    _ = _ := sum_congr rfl fun b _ => ?_
  calc _ = ∑ i, ∑ B, ∑ j, ∑ C, ((c i j A B C b : ℝ) : ℂ) • θ b A w := sum_congr rfl fun i _ => sum_comm
    _ = ∑ B, ∑ i, ∑ j, ∑ C, ((c i j A B C b : ℝ) : ℂ) • θ b A w := sum_comm
    _ = _ := sum_congr rfl fun B _ => ?_
  calc _ = ∑ i, ∑ C, ∑ j, ((c i j A B C b : ℝ) : ℂ) • θ b A w := sum_congr rfl fun i _ => sum_comm
    _ = _ := sum_comm

theorem pc_sum {γ : Fin 9 → Gm} (x : EuclideanSpace ℝ (Fin 9 × Fin 3)) (s b : Fin 16) (A : Fin 3) :
    ∑ B, ∑ C, ∑ i, ∑ j, (1 / 2 : ℝ) * (Real.sqrt 2 * eps A B C) * ((1 / 2 : ℝ) • (γ i * γ j - γ j * γ i)) s b * x (i, B) * x (j, C) = Mb γ x A s b := by
  have g (B C : Fin 3) : (Gam γ x B * Gam γ x C) s b = ∑ i, ∑ j, x (i, B) * x (j, C) * (γ i * γ j) s b := by
    unfold Gam; rw [sum_mul, Matrix.sum_apply]; refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, Matrix.sum_apply]; refine sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply, smul_eq_mul]
  have g' (B C : Fin 3) : (Gam γ x C * Gam γ x B) s b = ∑ i, ∑ j, x (i, B) * x (j, C) * (γ j * γ i) s b := by
    rw [g, sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have l (B C : Fin 3) : ∑ i, ∑ j, (1 / 2 : ℝ) * (Real.sqrt 2 * eps A B C) * ((1 / 2 : ℝ) • (γ i * γ j - γ j * γ i)) s b * x (i, B) * x (j, C) =
      Real.sqrt 2 / 4 * eps A B C * ((Gam γ x B * Gam γ x C) s b - (Gam γ x C * Gam γ x B) s b) := by
    rw [g, g', ← sum_sub_distrib, mul_sum]; refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib, mul_sum]; refine sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  simp only [l]
  have m : Mb γ x A s b = ∑ B, ∑ C, Real.sqrt 2 / 2 * eps A B C * (Gam γ x B * Gam γ x C) s b := by
    unfold Mb; rw [Matrix.sum_apply]; refine sum_congr rfl fun B _ => ?_
    rw [Matrix.sum_apply]; exact sum_congr rfl fun C _ => by rw [Matrix.smul_apply, smul_eq_mul]
  have k : ∀ A B C : Fin 3, eps A C B = -eps A B C := by decide
  have n : ∑ B, ∑ C, Real.sqrt 2 / 4 * eps A B C * (Gam γ x C * Gam γ x B) s b = -∑ B, ∑ C, Real.sqrt 2 / 4 * eps A B C * (Gam γ x B * Gam γ x C) s b := by
    rw [sum_comm, ← sum_neg_distrib]; refine sum_congr rfl fun B _ => ?_
    rw [← sum_neg_distrib]; exact sum_congr rfl fun C _ => by rw [k A B C]; push_cast; ring
  rw [m]; simp only [mul_sub, sum_sub_distrib]
  rw [n, sub_neg_eq_add, ← sum_add_distrib]; refine sum_congr rfl fun B _ => ?_
  rw [← sum_add_distrib]; exact sum_congr rfl fun C _ => by ring

/-- `Re⟪p, i Σ x_d G_d w⟫` with self-adjoint `T`. -/
theorem pf_CVg {T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V} (ha : ∀ s d, ContinuousLinearMap.adjoint (T s d) = T s d) (γ : Fin 9 → Gm) (θ : Fin 16 → Fin 3 → V →L[ℂ] V) (x : EuclideanSpace ℝ (Fin 9 × Fin 3)) (p w : V) :
    pf T γ θ x p w = rp p (CVg T γ θ x w) := by
  have sa (s d) (a b : V) : rp a (T s d b) = rp (T s d a) b := by
    unfold rp; conv_lhs => rw [← ha s d]
    rw [ContinuousLinearMap.adjoint_inner_right]
  unfold CVg pf; rw [smul_sum, rp_sum_r]; refine sum_congr rfl fun s _ => ?_
  unfold Ty; rw [smul_sum, rp_sum_r, rp_sum_l]; refine sum_congr rfl fun d _ => ?_
  rw [smul_comm, rp_smul_right, rp_smul_left, ← map_smul, sa]
theorem CVg_eq {T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V} {B : Fin 16 → V → V} {γ : Fin 9 → Gm} {θ : Fin 16 → Fin 3 → V →L[ℂ] V} (x : EuclideanSpace ℝ (Fin 9 × Fin 3)) (w : V) (hB : ∀ s, B s w = Bs γ θ x s w) (p : V) :
    ∑ d, x d * (Complex.I * ⟪p, ∑ s, T s d (B s w)⟫_ℂ).re = rp p (CVg T γ θ x w) := by
  unfold CVg Ty; rw [sum_comm, smul_sum, rp_sum_r]; refine sum_congr rfl fun d _ => ?_
  rw [← smul_sum, smul_comm, rp_smul_right]; unfold rp; rw [inner_smul_right]
  simp only [hB]; rfl
end Generic

/-! ### The literal operator -/
theorem pot_eq (s : Fin 16) (x : Boson 2) (w : Fermion 2) : FCP.BFSSMOLL2G0.potentialOperator MP s x w = Bs (MP).gamma (MP).theta x s w := by
  refine (FCP.BFSSFixed52NativeClifford.B_apply MP s x w).trans ?_
  refine six (c := fun i j A B C b => FCP.BFSSFixed52NativeClifford.pc MP s i j A B C b x) (MP).theta (fun A b => Mb (MP).gamma x A s b) (fun A b => ?_) w
  rw [← pc_sum]
  refine sum_congr rfl fun B _ => sum_congr rfl fun C _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold FCP.BFSSFixed52NativeClifford.pc FCP.BFSSFixed52NativeClifford.g2
  rw [FCP.FrozenSource.paired_structureConstant, eps_literal]; rfl
theorem cv_form (x : Boson 2) (p w : Fermion 2) : inner ℝ p (CVn x w) = pf Tnn (MP).gamma (MP).theta x p w := by
  rw [pf_CVg (FCP.BFSSFixed52NativeClifford.Tn_adjoint MP), ← CVg_eq x w (fun s => pot_eq s x w) p]
  refine (inner_CVn x p w).trans (sum_congr rfl fun d _ => ?_)
  rw [Gop_apply]
  simp only [FCP.BFSSFixed52NativeClifford.Tn_adjoint]; rfl

#print axioms pot_eq
#print axioms cv_form
end
end FCP.PotOp
