import SectionParity
import SeedMoments
import Transport
import CorePoly
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52HilbertMass

/-! LOCAL CANDIDATE, not qualified. The shape of the inner products of the literal cores, all three families.

`cform f p g q x = Re ⟪core f p x, core g q x⟫` for the literal cores on the literal seed.
* rows: the donor covariance of `SectionParity`; columns: the donor gauge covariance, a rotation of two colours being a
  product of two half turns (`col_inv`);
* `core_mon`: on diagonal points a core is a homogeneous polynomial of degree `deg f + p`;
* **`cform_even`**: for total degree `2 n` it is a combination of the monomials `s^a u^b v^c`, `a + 2 b + 3 c = n`;
* `cform_shift`: only `p + q` matters. -/

set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace FCP.CoreShape
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ReducedTrial FCP.FieldPackage FCP.LiteralGenerators FCP.ColourSpin
open FCP.DiagonalForm FCP.QuarticForm FCP.InvariantPowers FCP.SeedMoments FCP.SectionParity FCP.BFSSFixed52ActualCoreBinding
open FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8
open scoped InnerProductSpace

local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
local notation "MP" => pairedAlgebraData
local notation "GD" => FCP.BFSSSU2GaugeG4J.pairedGaugeData

def cform (f : Family) (p : ℕ) (g : Family) (q : ℕ) (x : Boson 2) : ℝ := rp (originalTrialCore MP s₀ f p x) (originalTrialCore MP s₀ g q x)

/-! ### Rows and columns -/
theorem row_inv (f : Family) (p : ℕ) (g : Family) (q : ℕ) : RowInv fun y => cform f p g q (WithLp.toLp 2 y) :=
  all_planes fun i hi t y => by
    have a := plane_row i hi (-t) (WithLp.toLp 2 y)
    rw [neg_neg] at a
    have : WithLp.toLp 2 (rowRot i 8 t y) = orbitalPlaneIsometry i (-t) (WithLp.toLp 2 y) := by rw [← a]; rfl
    change cform f p g q (WithLp.toLp 2 (rowRot i 8 t y)) = _
    rw [this]
    have m := mass_inv (P := originalTrialCore MP s₀ f p) (Q := originalTrialCore MP s₀ g q) (core_cov f p) (core_cov g q) i hi (-t) (WithLp.toLp 2 y)
    unfold gM at m; unfold cform; exact m

theorem iso_rp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (U : V ≃ₗᵢ[ℂ] V) {a b a' b' : V} (ha : U a = a') (hb : U b = b') : rp a' b' = rp a b := by
  subst ha hb; unfold rp; rw [LinearIsometryEquiv.inner_map_map]
theorem gauge_inv (f : Family) (p : ℕ) (g : Family) (q : ℕ) (u : GaugeGroup 2) (x : Boson 2) : cform f p g q ((GD).boson u x) = cform f p g q x := by
  unfold cform
  exact iso_rp ((GD).fermion u) (originalSeedCore_actualGauge_forward u f p x) (originalSeedCore_actualGauge_forward u g q x)

/-- The half turn about the colour axis `m`. -/
def ht (m : Fin 3 → ℝ) (y : Pt) : Pt := fun p => 2 * (∑ b, m b * y (p.1, b)) * m p.2 - y p
theorem half_boson {m : Fin 3 → ℝ} (h : ∑ b, m b ^ 2 = 1) (x : Boson 2) : ((GD).boson ⟨FCP.Transport.half m, FCP.Transport.half_mem h⟩ x).ofLp = ht m x.ofLp := by
  funext ⟨i, a⟩
  have c := actualColor_coordinates ⟨FCP.Transport.half m, FCP.Transport.half_mem h⟩ x i a
  change trialCoordinates ((GD).boson ⟨FCP.Transport.half m, FCP.Transport.half_mem h⟩ x) i a = _
  rw [c]
  simp only [FCP.Transport.half_adjoint h]
  unfold ht trialCoordinates
  have r : ∑ b, (2 * m a * m b - if a = b then 1 else 0) * x (i, b) = 2 * (∑ b, m b * x (i, b)) * m a - x (i, a) := by
    simp only [sub_mul, ite_mul, one_mul, zero_mul]
    rw [sum_sub_distrib, sum_ite_eq, ite_eq_left (mem_univ a), mul_sum, sum_mul]
    congr 1; exact sum_congr rfl fun b _ => by ring
  exact r

/-- A rotation of two colours is a product of two half turns. -/
def tv (b c : Fin 3) (φ : ℝ) (d : Fin 3) : ℝ := if d = b then Real.cos φ else if d = c then Real.sin φ else 0
theorem tv_unit {b c : Fin 3} (h : b ≠ c) (φ : ℝ) : ∑ d, tv b c φ d ^ 2 = 1 := by
  have t := Real.sin_sq_add_cos_sq φ
  rw [Fin.sum_univ_three]; unfold tv
  fin_cases b <;> fin_cases c <;> first | exact absurd rfl h | simp
theorem col_turn {b c : Fin 3} (h : b ≠ c) (t : ℝ) (y : Pt) : colRot b c t y = ht (tv b c (-(t / 2))) (ht (tv b c 0) y) := by
  have e1 : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by rw [← Real.cos_two_mul]; ring_nf
  have e2 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by rw [← Real.sin_two_mul]; ring_nf
  have e3 := Real.sin_sq_add_cos_sq (t / 2)
  funext ⟨i, a⟩
  unfold colRot ht tv
  simp only [Fin.sum_univ_three, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero, e1, e2]
  generalize Real.cos (t / 2) = C at *
  generalize Real.sin (t / 2) = S at *
  have e4 : S ^ 2 = 1 - C ^ 2 := by linarith
  fin_cases b <;> fin_cases c <;> first | exact absurd rfl h | (fin_cases a <;> simp <;> ring_nf <;> simp only [e4] <;> ring)

theorem col_inv (f : Family) (p : ℕ) (g : Family) (q : ℕ) {b c : Fin 3} (h : b ≠ c) (t : ℝ) (y : Pt) : cform f p g q (WithLp.toLp 2 (colRot b c t y)) = cform f p g q (WithLp.toLp 2 y) := by
  have s (φ : ℝ) (y : Pt) : cform f p g q (WithLp.toLp 2 (ht (tv b c φ) y)) = cform f p g q (WithLp.toLp 2 y) := by
    have k := half_boson (tv_unit h φ) (WithLp.toLp 2 y)
    have k' : (GD).boson ⟨FCP.Transport.half (tv b c φ), FCP.Transport.half_mem (tv_unit h φ)⟩ (WithLp.toLp 2 y) = WithLp.toLp 2 (ht (tv b c φ) y) := congrArg (WithLp.toLp 2) k
    rw [← k', gauge_inv]
  rw [col_turn h, s, s]
theorem inv (f : Family) (p : ℕ) (g : Family) (q : ℕ) : Inv fun y => cform f p g q (WithLp.toLp 2 y) :=
  ⟨fun i j h t y => row_inv f p g q i j h t y, fun _ _ h t y => col_inv f p g q h t y⟩
theorem cont_rp {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [TopologicalSpace X] {F G : X → V} (hF : Continuous F) (hG : Continuous G) : Continuous fun x => rp (F x) (G x) :=
  Complex.continuous_re.comp (hF.inner hG)
open private originalTrialCore_continuous from OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52HilbertMass in
theorem cont (f : Family) (p : ℕ) (g : Family) (q : ℕ) : Continuous fun y : Pt => cform f p g q (WithLp.toLp 2 y) := by
  have c (f : Family) (p : ℕ) : Continuous (originalTrialCore MP s₀ f p) := originalTrialCore_continuous MP s₀ f p
  have l : Continuous fun y : Pt => (WithLp.toLp 2 y : Boson 2) := PiLp.continuous_toLp 2 _
  exact cont_rp ((c f p).comp l) ((c g q).comp l)

theorem yv_sym_gen {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {T : Idx → V →L[ℂ] V} (hT : Maj T) (x : EuclideanSpace ℝ (Fin 9 × Fin 3)) (a b : V) : rp (yv T x a) b = rp a (yv T x b) := by
  rw [yv_Fd, yv_Fd, rp_smul_left, rp_smul_right, Fd_sym hT]
theorem rp_comm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (a b : V) : rp a b = rp b a := by unfold rp; exact inner_re_symm _ _

theorem diag_mon (f : Family) (p : ℕ) (g : Family) (q : ℕ) : (fun σ => cform f p g q (WithLp.toLp 2 (dg σ))) ∈ Mon ((p + f.degree) + (q + g.degree)) := by
  have m := gen_mon (fun a i => (originalTrialK MP a i).restrictScalars ℝ) f p g q s₀
  unfold cform originalTrialCore trialCoordinates; exact m
/-- **Shape of the inner products of the cores.** -/
theorem cform_even (f : Family) (p : ℕ) (g : Family) (q : ℕ) {n : ℕ} (h : (p + f.degree) + (q + g.degree) = 2 * n) : ∃ c : ℕ × ℕ × ℕ → ℝ, ∀ x, cform f p g q x = ∑ t ∈ idx n, c t * emon t x := by
  have m := diag_mon f p g q
  rw [h] at m
  obtain ⟨c, hc⟩ := form_even (inv f p g q) (cont f p g q) (q := n) m
  refine ⟨c, fun x => (hc x.ofLp).trans (sum_congr rfl fun t _ => ?_)⟩
  unfold emon; rw [det_vv, ← FCP.SeedMoments.ss_norm]; rfl
theorem cform_odd (f : Family) (p : ℕ) (g : Family) (q : ℕ) (h : ¬ Even ((p + f.degree) + (q + g.degree))) (x : Boson 2) : cform f p g q x = 0 :=
  form_odd (inv f p g q) (cont f p g q) h (diag_mon f p g q) x.ofLp

/-- The field moves from one side to the other. -/
theorem cform_shift (f : Family) (p : ℕ) (g : Family) (q : ℕ) (x : Boson 2) : cform f (p + 1) g q x = cform f p g (q + 1) x := by
  have a := yv_sym_gen maj₀ x (originalTrialCore MP s₀ f p x) (originalTrialCore MP s₀ g q x)
  rw [yv_fam, yv_fam] at a; exact a
theorem cform_comm (f : Family) (p : ℕ) (g : Family) (q : ℕ) (x : Boson 2) : cform f p g q x = cform g q f p x := rp_comm _ _
theorem cform_sum (f g : Family) (x : Boson 2) : ∀ p q, cform f p g q x = cform f (p + q) g 0 x
  | p, 0 => rfl
  | p, q + 1 => by rw [← cform_shift, cform_sum f g x (p + 1) q]; congr 1; omega

#print axioms cform_even
#print axioms cform_sum
end
end FCP.CoreShape
