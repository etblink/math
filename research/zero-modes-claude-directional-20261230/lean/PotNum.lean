import Occ
import DirEval

/-! LOCAL CANDIDATE, not qualified. The scalar `Re⟪a, CVn(x) b⟫` of two cores.

`vf_inv`, `vf_cont`, `vf_mon`: invariance under rows and colours, continuity, homogeneity. **`v_num`**: its value at an integer point as an integer
sum. **`v_reduce`**: an invariant polynomial that agrees at the points of a table is the scalar everywhere. -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace FCP.PotOp
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ReducedTrial FCP.FieldPackage FCP.LiteralGenerators FCP.CasimirAlgebra FCP.ColourSpin
open FCP.DiagonalForm FCP.QuarticForm FCP.InvariantPowers FCP.SeedMoments FCP.SectionParity FCP.CoreShape FCP.MatField FCP.PairCov FCP.LineRule FCP.WardDiag FCP.BetaParity
open FCP.HigherMoments FCP.PureRecords
open FCP.BlockArrays (bs exV DD nn av av_smul av_int av_neg av_add av_congr rN cN ca cr_av rX kL kj_av KK_arr KK_KC rp_av bs_orth rN_sq tD va opT opT_eq)
open FCP.TriangleGauge (sp)
open scoped InnerProductSpace
open FCP.BFSSP3AuxHardyG18HBD3 FCP.BFSSP3AuxHardyG18HBD6 FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8 FCP.BFSSP3AuxHardyG18HBD11

local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
local notation "MP" => pairedAlgebraData
local notation "GD" => FCP.BFSSSU2GaugeG4J.pairedGaugeData
local notation "Tnn" => FCP.BFSSFixed52NativeClifford.Tn MP

/-! ### Continuity, homogeneity in general -/
section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
theorem Mb_cont (γ : Fin 9 → Gm) (A : Fin 3) (s b : Fin 16) : Continuous fun x : EuclideanSpace ℝ (Fin 9 × Fin 3) => Mb γ x A s b := by
  simp only [← pc_sum]
  have c (e : Fin 9 × Fin 3) : Continuous fun x : EuclideanSpace ℝ (Fin 9 × Fin 3) => x e := (EuclideanSpace.proj (𝕜 := ℝ) e).continuous
  exact continuous_finsetSum _ fun B _ => continuous_finsetSum _ fun C _ => continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (continuous_const.mul (c (i, B))).mul (c (j, C))
theorem pf_cont (T : Fin 16 → (Fin 9 × Fin 3) → V →L[ℂ] V) (γ : Fin 9 → Gm) (θ : Fin 16 → Fin 3 → V →L[ℂ] V) {P Q : EuclideanSpace ℝ (Fin 9 × Fin 3) → V} (hP : Continuous P) (hQ : Continuous Q) :
    Continuous fun x => pf T γ θ x (P x) (Q x) := by
  have c (e : Fin 9 × Fin 3) : Continuous fun x : EuclideanSpace ℝ (Fin 9 × Fin 3) => x e := (EuclideanSpace.proj (𝕜 := ℝ) e).continuous
  unfold pf; refine continuous_finsetSum _ fun s _ => cont_rp ?_ ?_
  · exact continuous_finsetSum _ fun d _ => (c d).smul ((T s d).continuous.comp hP)
  · unfold Bs Ls
    exact Continuous.const_smul (continuous_finsetSum _ fun A _ => continuous_finsetSum _ fun b _ => (Mb_cont γ A s b).smul ((θ b A).continuous.comp hQ)) Complex.I
/-- The operator at a diagonal point. -/
def Cd (Th : Idx → V →L[ℂ] V) (σ : Fin 3 → ℝ) (w : V) : V := (2 * (σ 0 * σ 1 * σ 2)) • (Complex.I • Dv Th G3 w) - ∑ j, (σ j * (σ 0 ^ 2 + σ 1 ^ 2 + σ 2 ^ 2 - σ j ^ 2)) • KC Th (sp j, j) w
def XG (Th : Idx → V →L[ℂ] V) : V →L[ℂ] V := Complex.I • ∑ x, ∑ y, G3 x y • (Th x ∘L Th y)
theorem XG_apply (Th : Idx → V →L[ℂ] V) (w : V) : Complex.I • Dv Th G3 w = XG Th w := by
  unfold XG Dv; simp only [_root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply]
theorem sc_mon {n : ℕ} (a : Fin 3) {f : (Fin 3 → ℝ) → V} (hf : f ∈ VMon V n) : (fun σ => σ a • f σ) ∈ VMon V (n + 1) := vmon_step (ContinuousLinearMap.id ℂ V) a hf
theorem Cd_mon (Th : Idx → V →L[ℂ] V) {n : ℕ} {f : (Fin 3 → ℝ) → V} (hf : f ∈ VMon V n) : (fun σ => Cd Th σ (f σ)) ∈ VMon V (n + 3) := by
  have a : (fun σ => (2 : ℝ) • σ 0 • σ 1 • σ 2 • XG Th (f σ)) ∈ VMon V (n + 3) := (VMon V (n + 3)).smul_mem _ (sc_mon 0 (sc_mon 1 (sc_mon 2 (clm_mon (XG Th) hf))))
  have b (j d : Fin 3) : (fun σ => σ j • σ d • σ d • KC Th (sp j, j) (f σ)) ∈ VMon V (n + 3) := sc_mon j (sc_mon d (sc_mon d (clm_mon _ hf)))
  have c (j : Fin 3) : (fun σ => σ j • σ 0 • σ 0 • KC Th (sp j, j) (f σ)) + (fun σ => σ j • σ 1 • σ 1 • KC Th (sp j, j) (f σ)) + (fun σ => σ j • σ 2 • σ 2 • KC Th (sp j, j) (f σ)) -
      (fun σ => σ j • σ j • σ j • KC Th (sp j, j) (f σ)) ∈ VMon V (n + 3) := (VMon V (n + 3)).sub_mem ((VMon V (n + 3)).add_mem ((VMon V (n + 3)).add_mem (b j 0) (b j 1)) (b j 2)) (b j j)
  have e := (VMon V (n + 3)).sub_mem a ((VMon V (n + 3)).sum_mem fun j (_ : j ∈ univ) => c j)
  refine (congrArg (· ∈ VMon V (n + 3)) (funext fun σ => ?_)).mp e
  unfold Cd; simp only [XG_apply, Pi.sub_apply, Pi.add_apply, Finset.sum_apply]
  refine congrArg₂ _ ?_ (sum_congr rfl fun j _ => ?_)
  · simp only [smul_smul]; congr 1; ring
  · simp only [smul_smul]; rw [← add_smul, ← add_smul, ← sub_smul]; congr 1; ring
theorem XG_gen {Th : Idx → V →L[ℂ] V} {B : ℕ → ℕ → V} (hB : ∀ k < 7, ∀ j < DD (nn k), Complex.I • Dv Th G3 (B k j) = ((24 - 8 * (k : ℤ) : ℤ) : ℂ) • B k j) (r c : ℝ) (v : ℕ → ℕ → ℤ) :
    XG Th (av B r c v) = av B r c fun k j => (24 - 8 * (k : ℤ)) * v k j := by
  unfold av; rw [clm_real]; congr 1
  unfold exV; rw [map_sum]; refine sum_congr rfl fun k hk => ?_
  have hk := mem_range.mp hk
  rw [map_smul]; congr 1
  unfold FCP.DigitArrays.ex; rw [map_sum]; refine sum_congr rfl fun j hj => ?_
  rw [map_smul, ← XG_apply, hB k hk j (mem_range.mp hj), smul_smul]; congr 1; push_cast; ring
/-- The operator on arrays. -/
theorem Cd_gen {Th : Idx → V →L[ℂ] V} {B : ℕ → ℕ → V} {K : Fin 3 → Fin 3 → V →L[ℂ] V} (h : FCP.BlockArrays.Arr K B) (hK : ∀ a y, K a y = KC Th (sp y, a))
    (hB : ∀ k < 7, ∀ j < DD (nn k), Complex.I • Dv Th G3 (B k j) = ((24 - 8 * (k : ℤ) : ℤ) : ℂ) • B k j) (r c : ℝ) (v : ℕ → ℕ → ℤ) (σ : Fin 3 → ℝ) {o m : ℤ} {l : Fin 3 → ℤ}
    (ho : σ 0 * σ 1 * σ 2 = (m : ℝ) * o) (hl : ∀ j, σ j * (σ 0 ^ 2 + σ 1 ^ 2 + σ 2 ^ 2 - σ j ^ 2) = (m : ℝ) * l j) :
    Cd Th σ (av B r c v) = av B r (2 * c * m) fun k i => o * (24 - 8 * (k : ℤ)) * v k i - opT [(l 0, 0, 0), (l 1, 1, 1), (l 2, 2, 2)] k (v k) i := by
  unfold Cd; rw [ho, XG_apply, XG_gen hB]
  simp only [hl, kj_av h hK, av_smul]
  have t (j : Fin 3) : av B r ((m : ℝ) * (l j : ℝ) * (2 * c)) (fun k => opT (kL j) k (v k)) = av B r (2 * c * m) fun k i => l j * opT (kL j) k (v k) i := by
    rw [← av_int]; congr 1; ring
  have t' : av B r (2 * ((m : ℝ) * (o : ℝ)) * c) (fun k j => (24 - 8 * (k : ℤ)) * v k j) = av B r (2 * c * m) fun k i => o * ((24 - 8 * (k : ℤ)) * v k i) := by
    rw [← av_int]; congr 1; ring
  simp only [t, t']
  rw [Fin.sum_univ_three, av_add, av_add, sub_eq_add_neg, ← neg_one_smul ℝ (av B r (2 * c * m) _), av_smul, neg_one_mul, av_neg, av_add]
  refine av_congr _ _ fun k hk => funext fun i => ?_
  have e : opT [(l 0, 0, 0), (l 1, 1, 1), (l 2, 2, 2)] k (v k) i = l 0 * opT (kL 0) k (v k) i + l 1 * opT (kL 1) k (v k) i + l 2 * opT (kL 2) k (v k) i := by
    unfold kL; simp only [opT_eq hk, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  rw [e]; ring
end Generic

/-! ### The literal scalar -/
def vf (a b : Co2) (x : Pt) : ℝ := pf Tnn (MP).gamma (MP).theta (WithLp.toLp 2 x) (crC a (WithLp.toLp 2 x)) (crC b (WithLp.toLp 2 x))
theorem vf_form (a b : Co2) (x : Boson 2) : rp (crC a x) (FCP.BFSSFixed52NativeAOps.CVn x (crC b x)) = vf a b x.ofLp := by
  rw [← FCP.ConsumerBridge.inner_rp, cv_form]; rfl
theorem vf_cont (a b : Co2) : Continuous (vf a b) := (pf_cont Tnn (MP).gamma (MP).theta (cr_cont a) (cr_cont b)).comp lp_cont
theorem vf_row (a b : Co2) : RowInv (vf a b) := all_planes fun i hi t x => by
  unfold vf; rw [row_iso i hi]
  exact pf_row (T := Tnn) (γ := (MP).gamma) (θ := (MP).theta) Tn_real (Up_inner i (-t)) (realSpinPlaneRotation_orthogonal MP i (-t)).2 (theta_cov i (-t)) (gamma_cov i hi (-t)) (R := orbitalPlaneIsometry i (-t)) (orbitalPlaneIsometry_apply i (-t))
    (core_cov a.1 a.2 i hi (-t) _) (core_cov b.1 b.2 i hi (-t) _) (WithLp.toLp 2 x)
theorem vf_half (a b : Co2) {m : Fin 3 → ℝ} (h : ∑ b, m b ^ 2 = 1) (x : Pt) : vf a b (FCP.CoreShape.ht m x) = vf a b x := by
  have e (y : Pt) : (WithLp.toLp 2 (FCP.CoreShape.ht m y) : Boson 2) = (GD).boson (hg m h) (WithLp.toLp 2 y) := (boson_half h (WithLp.toLp 2 y)).symm
  unfold vf
  refine pf_col (U := Uh m h) (Uh_inner m h) h (Uh_theta m h) (fun s y w => ?_) ?_ ?_ (WithLp.toLp 2 x)
  · have := Uh_charge m h s y w; rwa [boson_half] at this
  · rw [e]; exact Uh_field (FCP.ConsumerNT.core_GC a.1 a.2) m h _
  · rw [e]; exact Uh_field (FCP.ConsumerNT.core_GC b.1 b.2) m h _
theorem vf_inv (a b : Co2) : Inv (vf a b) := ⟨fun i j h t y => vf_row a b i j h t y, fun _ _ h t y => by rw [col_turn h, vf_half a b (tv_unit h _), vf_half a b (tv_unit h _)]⟩

theorem gam_int (i : Fin 9) (a b : Fin 16) : (MP).gamma i a b = (FCP.ChargeProjectors.e1 i a b : ℝ) := FCP.ChargeProjectors.γ_entry i a b
theorem vf_diag (a b : Co2) (σ : Fin 3 → ℝ) : vf a b (lit σ) = rp (crC a (Lp σ)) (Cd th σ (crC b (Lp σ))) := by
  have h := cv_diag maj₀ (T := Tnn) gam_int Tn_real σ (crC b (Lp σ))
  exact (pf_CVg (FCP.BFSSFixed52NativeClifford.Tn_adjoint MP) (MP).gamma (MP).theta (Lp σ) (crC a (Lp σ)) (crC b (Lp σ))).trans (congrArg (rp (crC a (Lp σ))) h)
theorem vf_mon (a b : Co2) {n : ℕ} (hd : dgr a + dgr b + 3 = 2 * n) : (fun σ => vf a b (dg σ)) ∈ Mon (2 * n) := by
  have e : (fun σ => vf a b (dg σ)) = fun σ => rp (crC a (Lp σ)) (Cd th σ (crC b (Lp σ))) := funext fun σ => by rw [dg_lit (vf_row a b), vf_diag]
  rw [e, ← hd, Nat.add_assoc]; exact rp_mon (cr_mon a) (Cd_mon th (cr_mon b))

/-! ### Values -/
/-- **`v` at an integer point.** -/
theorem v_num (a b : Co2) (X : Fin 3 → ℤ) {o m : ℤ} {l : Fin 3 → ℤ} (ho : X 0 * X 1 * X 2 = m * o) (hl : ∀ j, X j * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - X j ^ 2) = m * l j) :
    vf a b (lit (rX X)) = 2 * (cN a * cN b) * m * (tD (ca a X) (va o [(l 0, 0, 0), (l 1, 1, 1), (l 2, 2, 2)] b X) : ℤ) / 8072064 := by
  have ho' : rX X 0 * rX X 1 * rX X 2 = (m : ℝ) * o := by unfold rX; exact_mod_cast ho
  have hl' (j) : rX X j * (rX X 0 ^ 2 + rX X 1 ^ 2 + rX X 2 ^ 2 - rX X j ^ 2) = (m : ℝ) * l j := by unfold rX; exact_mod_cast hl j
  have c := Cd_gen KK_arr KK_KC (fun k hk j hj => occ_bs hk hj) rN (cN b) (ca b X) (rX X) ho' hl'
  rw [vf_diag, cr_av, cr_av]
  refine (congrArg (rp (av bs rN (cN a) (ca a X))) c).trans ?_
  refine (rp_av bs_orth rN (cN a) (2 * cN b * m) (ca a X) (va o [(l 0, 0, 0), (l 1, 1, 1), (l 2, 2, 2)] b X)).trans ?_
  rw [rN_sq]; ring

theorem sm_inv (e : Ix) : Inv (sm e) := ⟨fun i j h t x => by unfold sm; rw [ss_inv.row i j h, uu_inv.row i j h, vv_inv.row i j h], fun b c h t x => by unfold sm; rw [ss_inv.col b c h, uu_inv.col b c h, vv_inv.col b c h]⟩
theorem sm_cont (e : Ix) : Continuous (sm e) := ((ss_cont'.pow e.1).mul (uu_cont.pow e.2.1)).mul (vv_cont.pow e.2.2)
/-- A list as a function on points. -/
def evp (L : Poly) (x : Pt) : ℝ := (L.map fun r => (r.2 : ℝ) * sm r.1 x).sum
theorem evp_eq (L : Poly) (x : Boson 2) : ev L x = evp L x.ofLp := by
  unfold ev evp; exact congrArg List.sum (List.map_congr_left fun r _ => by rw [← FCP.ConsumerNT.sm_eq])
theorem evp_inv : ∀ L : Poly, Inv (evp L)
  | [] => ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  | r :: L => by
    have e : evp (r :: L) = fun x => (r.2 : ℝ) * sm r.1 x + evp L x := funext fun x => by unfold evp; rw [List.map_cons, List.sum_cons]
    rw [e]; exact ⟨fun i j h t x => by rw [(sm_inv r.1).row i j h, (evp_inv L).row i j h], fun i j h t x => by rw [(sm_inv r.1).col i j h, (evp_inv L).col i j h]⟩
theorem evp_cont : ∀ L : Poly, Continuous (evp L)
  | [] => continuous_const
  | r :: L => by
    have e : evp (r :: L) = fun x => (r.2 : ℝ) * sm r.1 x + evp L x := funext fun x => by unfold evp; rw [List.map_cons, List.sum_cons]
    rw [e]; exact (continuous_const.mul (sm_cont r.1)).add (evp_cont L)
def okL (n : ℕ) (L : Poly) : Bool := L.all fun r => decide (r.1.1 + 2 * r.1.2.1 + 3 * r.1.2.2 = n)
theorem evp_mon {n : ℕ} : ∀ {L : Poly}, okL n L = true → (fun σ => evp L (lit σ)) ∈ Mon (2 * n)
  | [], _ => (Mon (2 * n)).zero_mem
  | r :: L, h => by
    have h' : (decide _ && okL n L) = true := h
    rw [Bool.and_eq_true] at h'
    have w := of_decide_eq_true h'.1
    have m := sm_mon r.1
    rw [show 2 * r.1.1 + 4 * r.1.2.1 + 6 * r.1.2.2 = 2 * n by omega] at m
    exact (Mon (2 * n)).add_mem ((Mon (2 * n)).smul_mem (r.2 : ℝ) (mon_iff m)) (evp_mon h'.2)

/-- **`v` of two cores.** -/
theorem v_reduce {a b : Co2} {n : ℕ} {L : Poly} (hd : dgr a + dgr b + 3 = 2 * n) (r : ℝ) (hL : okL n L = true)
    {Z : List P3} {W : List (List ℚ)} (k : tabS n Z W = true) (hz : ∀ X ∈ Z, vf a b (lit (rv X)) = r * evp L (lit (rv X))) (x : Pt) : vf a b x = r * evp L x := by
  have i : Inv fun x => vf a b x - r * evp L x := ⟨fun i j h t x => by rw [(vf_inv a b).row i j h, (evp_inv L).row i j h], fun i j h t x => by rw [(vf_inv a b).col i j h, (evp_inv L).col i j h]⟩
  refine sub_eq_zero.mp (scal_uniq i ((vf_cont a b).sub (continuous_const.mul (evp_cont L))) ?_ k (fun X hX => by rw [hz X hX, sub_self]) x)
  have e : (fun σ => evp L (dg σ)) = fun σ => evp L (lit σ) := funext fun σ => dg_lit (f := evp L) (fun i j h t y => (evp_inv L).row i j h t y) σ
  refine (Mon (2 * n)).sub_mem (vf_mon a b hd) ((Mon (2 * n)).smul_mem r ?_)
  rw [e]; exact evp_mon hL

#print axioms v_reduce
#print axioms vf_inv
#print axioms vf_mon
#print axioms v_num
end
end FCP.PotOp
