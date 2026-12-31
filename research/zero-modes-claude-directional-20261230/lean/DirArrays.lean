import WardDiag

/-! LOCAL CANDIDATE, not qualified. Derivative and commutator arrays of the cores at integer diagonal points.

`dz f X j p`: array of `∂_(j,j)` of the core `f, p` (families `S, H₃`), by `dz (p+1) = K_j c_p + Z dz_p`; the start for `H₃` is the explicit derivative
`dtz` of the six integer coefficients. `wz`: array of `¼ [Z, K_j]` on a core. **`nu_num`**, **`t_num`**: the pairings as integer sums.
`phi_shift`: the pair `Φ_4, Φ_2` needs no derivative of `Φ`. -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace FCP.BlockArrays
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ReducedTrial FCP.FieldPackage FCP.LiteralGenerators FCP.DigitArrays
open FCP.WardDiag FCP.LineRule FCP.InvariantPowers FCP.ColourSpin
open FCP.TriangleGauge (sp)
open FCP.SeedMoments (pt lit)

/-- Total integer pairing. -/
def tD (u v : ℕ → ℕ → ℤ) : ℤ := ∑ k ∈ range 7, dsum k (u k) (v k)
/-- The point as a real vector. -/
def rX (X : Fin 3 → ℤ) : Fin 3 → ℝ := fun a => (X a : ℝ)
/-- `K_j` on arrays. -/
def kL (j : Fin 3) : List (ℤ × Fin 3 × Fin 3) := [(1, j, j)]

section Gen
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {T : Idx → V →L[ℂ] V} {K : Fin 3 → Fin 3 → V →L[ℂ] V} {B : ℕ → ℕ → V}
def av (B : ℕ → ℕ → V) (r c : ℝ) (v : ℕ → ℕ → ℤ) : V := r • exV B (fun _ => (c : ℂ)) v
theorem av_add (r c : ℝ) (v w : ℕ → ℕ → ℤ) : av B r c v + av B r c w = av B r c fun k j => v k j + w k j := by unfold av; rw [← smul_add, exV_add]
theorem av_smul (r c t : ℝ) (v : ℕ → ℕ → ℤ) : t • av B r c v = av B r (t * c) v := by
  unfold av; rw [smul_comm, ← Complex.coe_smul t, exV_scale]; congr 2; funext _; push_cast; ring
theorem av_neg (r c : ℝ) (v : ℕ → ℕ → ℤ) : av B r (-c) v = av B r c fun k j => -v k j := by
  unfold av; have := exV_int B (fun _ => (c : ℂ)) (fun _ => -1) v
  rw [show (fun _ : ℕ => ((-c : ℝ) : ℂ)) = fun _ => (c : ℂ) * ((-1 : ℤ) : ℂ) by funext _; push_cast; ring, this]
  congr 2; funext k j; ring
theorem av_int (r c : ℝ) (m : ℤ) (v : ℕ → ℕ → ℤ) : av B r (c * m) v = av B r c fun k j => m * v k j := by
  unfold av; have := exV_int B (fun _ => (c : ℂ)) (fun _ => m) v
  rw [← this]; congr 2; funext _; push_cast; ring
theorem av_zero (r c : ℝ) : av B r c (fun _ _ => 0) = 0 := by unfold av; rw [exV_nil, smul_zero]
theorem av_congr (r c : ℝ) {v w : ℕ → ℕ → ℤ} (h : ∀ k < 7, v k = w k) : av B r c v = av B r c w := by unfold av; rw [exV_congr B (fun _ _ => rfl) h]
theorem av_diff (r c : ℝ) {a b e d : ℕ → ℕ → ℤ} (h : ∀ k i, a k i - b k i - 2 * e k i = 2 * d k i) : (1 / 2 : ℝ) • (av B r c a - av B r c b - (2 : ℝ) • av B r c e) = av B r c d := by
  have z : (2 : ℝ) • av B r c e = av B r c fun k i => 2 * e k i := by
    rw [av_smul, mul_comm, show (c * 2 : ℝ) = c * ((2 : ℤ) : ℝ) by push_cast; ring, av_int]
  rw [z, sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ (av B r c b), ← neg_one_smul ℝ (av B r c fun k i => 2 * e k i), av_smul, av_smul, neg_one_mul, av_neg, av_neg, av_add, av_add]
  have w : (av B r c fun k i => a k i + -b k i + -(2 * e k i)) = av B r (c * (2 : ℤ)) d := by
    rw [av_int]; exact av_congr _ _ fun k _ => funext fun i => by rw [← h]; ring
  rw [w, av_smul]; congr 1; push_cast; ring

variable (h : Arr K B) (hK : ∀ a y, K a y = KC T (sp y, a))
include h hK
theorem kj_av (j : Fin 3) (r c : ℝ) (v : ℕ → ℕ → ℤ) : KC T (sp j, j) (av B r c v) = av B r (2 * c) fun k => opT (kL j) k (v k) := by
  have l := list_act h (fun _ => false) (fun _ => (c : ℂ)) v (kL j) (by
    intro e he k hk; unfold kL at he; rw [List.mem_singleton] at he; subst he; exact un_diag j k hk)
  have e (w : V) : lcK K (kL j) w = KC T (sp j, j) w := by
    unfold lcK kL; rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hK]; simp
  rw [e] at l
  unfold av; rw [KC_real, l]
  congr 2; funext _; unfold uc; simp
theorem z_av (X : Fin 3 → ℤ) (r c : ℝ) (v : ℕ → ℕ → ℤ) : Zf T (rX X) (av B r c v) = av B r (2 * c) fun k => opT (zL X) k (v k) := by
  have l := z_act h X (fun _ => (c : ℂ)) v
  have e (w : V) : Zf T (rX X) w = lcK K (zL X) w := by
    unfold Zf lcK zL rX; rw [Fin.sum_univ_three]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hK, add_assoc]
  rw [e]
  have s : lcK K (zL X) (av B r c v) = r • lcK K (zL X) (exV B (fun _ => (c : ℂ)) v) := by
    unfold av; rw [← e, ← e]; unfold Zf; rw [smul_sum]; exact sum_congr rfl fun d _ => by rw [KC_real, smul_comm]
  rw [s, l]; unfold av; congr 2; funext _; push_cast; ring
theorem yv_av (X : Fin 3 → ℤ) (r c : ℝ) (v : ℕ → ℕ → ℤ) : yv T (Lp (rX X)) (av B r c v) = av B r (Real.sqrt 2 * c) fun k => opT (zL X) k (v k) := by
  have e : yv T (Lp (rX X)) (av B r c v) = (1 / Real.sqrt 2) • Zf T (rX X) (av B r c v) := congrArg _ (sum_lit (rX X) fun p => KC T p (av B r c v))
  rw [e, z_av h hK, av_smul]
  congr 1
  have : Real.sqrt 2 ≠ 0 := by positivity
  have s : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp; rw [pow_two, s]
/-- One step of the derivative arrays. -/
theorem d_step (X : Fin 3 → ℤ) (j : Fin 3) (r c : ℝ) {P : EuclideanSpace ℝ (Fin 9 × Fin 3) → V} (hP : P.HasTemperateGrowth) {v w : ℕ → ℕ → ℤ} (h1 : P (Lp (rX X)) = av B r c v) (h2 : dP P (sp j, j) (Lp (rX X)) = av B r c w) :
    dP (fun y => yv T y (P y)) (sp j, j) (Lp (rX X)) = av B r (Real.sqrt 2 * c) fun k i => opT (kL j) k (v k) i + opT (zL X) k (w k) i := by
  rw [dP_step T hP, h1, h2, kj_av h hK, yv_av h hK, av_smul]
  rw [← av_add]; congr 2
  have : Real.sqrt 2 ≠ 0 := by positivity
  have s : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp; rw [pow_two, s]
/-- The commutator array. -/
theorem w_av (X : Fin 3 → ℤ) (j : Fin 3) (r c : ℝ) (v : ℕ → ℕ → ℤ) : Wf T (rX X) j (av B r c v) = av B r (4 * c) fun k i => opT (zL X) k (opT (kL j) k (v k)) i - opT (kL j) k (opT (zL X) k (v k)) i := by
  unfold Wf; rw [kj_av h hK, z_av h hK, z_av h hK, kj_av h hK, sub_eq_add_neg, show 2 * (2 * c) = 4 * c by ring]
  rw [← neg_one_smul ℝ (av B r (4 * c) _), av_smul, neg_one_mul, av_neg, av_add]; rfl
omit h hK
theorem rp_av (hB : ∀ k < 7, ∀ k' < 7, ∀ i < DD (nn k), ∀ j < DD (nn k'), inner ℂ (B k i) (B k' j) = if k = k' ∧ i = j then (1 : ℂ) else 0) (r a b : ℝ) (v w : ℕ → ℕ → ℤ) :
    rp (av B r a v) (av B r b w) = r ^ 2 * (a * b) * (tD v w : ℤ) := rp_exV hB r a b v w
end Gen

/-! ### The literal cores -/
local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
local notation "MP" => pairedAlgebraData
theorem KK_KC (a y : Fin 3) : KK a y = KC th (sp y, a) := lit_KC (sp y) a
def rN : ℝ := 1 / Real.sqrt 8072064
def cN (a : Co2) : ℝ := Real.sqrt 2 ^ a.2 * κF a.1
def ca (a : Co2) (X : Fin 3 → ℤ) (k : ℕ) : ℕ → ℤ := zp X a.2 k (cA a.1 X k)
theorem cr_av (a : Co2) (X : Fin 3 → ℤ) : crC a (Lp (rX X)) = av bs rN (cN a) (ca a X) := by
  obtain ⟨f, p⟩ := a
  have h := core_point X f p
  have e : crC (f, p) (Lp (rX X)) = originalTrialCore pairedAlgebraData s₀ f p (pt X) := by rw [show Lp (rX X) = pt X from rfl]; unfold crC; with_reducible rfl
  refine (e.trans h).trans ?_
  unfold av
  rw [show ca (f, p) X = fun k => zp X p k (cA f X k) from rfl, show cN (f, p) = Real.sqrt 2 ^ p * κF f from rfl, show rN = 1 / Real.sqrt 8072064 from rfl]

/-- Derivatives of the six coefficients of `H₃`. -/
def dtz (X : Fin 3 → ℤ) (j d c : Fin 3) : ℤ := if d = c then 0 else
  (if j = c then 10 * X d ^ 2 - 2 * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) - 12 * X c ^ 2 else 0) + X c * ((if j = d then 20 * X d else 0) - 4 * X j)
def dhV (X : Fin 3 → ℤ) (j : Fin 3) (k i : ℕ) : ℤ :=
  dtz X j 1 0 * uV 0 1 k i + dtz X j 2 0 * uV 0 2 k i + dtz X j 0 1 * uV 1 0 k i + dtz X j 2 1 * uV 1 2 k i + dtz X j 0 2 * uV 2 0 k i + dtz X j 1 2 * uV 2 1 k i
def dA (f : Family) (X : Fin 3 → ℤ) (j : Fin 3) : ℕ → ℕ → ℤ := match f with | .H3 => dhV X j | _ => fun _ _ => 0
/-- The derivative arrays. -/
def dz (f : Family) (X : Fin 3 → ℤ) (j : Fin 3) : ℕ → ℕ → ℕ → ℤ
  | 0 => dA f X j
  | p + 1 => fun k i => opT (kL j) k (ca (f, p) X k) i + opT (zL X) k (dz f X j p k) i
def wz (a : Co2) (X : Fin 3 → ℤ) (j : Fin 3) (k i : ℕ) : ℤ := opT (zL X) k (opT (kL j) k (ca a X k)) i - opT (kL j) k (ca (a.1, a.2 + 1) X k) i

theorem cr_succ (f : Family) (p : ℕ) : crC (f, p + 1) = fun y => yv th y (crC (f, p) y) := funext fun x => (FCP.SectionParity.yv_fam f p x).symm
def uX (X : Fin 3 → ℤ) (j : Fin 3) (z : ℤ) : Fin 3 → ℤ := Function.update X j z
theorem upd_rX (X : Fin 3 → ℤ) (j : Fin 3) (z : ℤ) : Function.update (rX X) j (z : ℝ) = rX (uX X j z) := by
  funext a; unfold rX uX; by_cases h : a = j
  · subst h; simp
  · simp [h]
theorem e1_rX (j : Fin 3) : e1 j = rX fun a => if a = j then 1 else 0 := by funext a; unfold e1 rX; by_cases h : a = j <;> simp [h]
theorem tz_diff (X : Fin 3 → ℤ) : ∀ j d c : Fin 3, tz (uX X j (X j + 1)) d c - tz (uX X j (X j + -1)) d c - 2 * tz (fun a => if a = j then 1 else 0) d c = 2 * dtz X j d c := by
  intro j d c; fin_cases j <;> fin_cases d <;> fin_cases c <;> simp [tz, dtz, uX, Function.update] <;> ring
theorem h3_diff (X : Fin 3 → ℤ) (j : Fin 3) (k i : ℕ) : h3V (uX X j (X j + 1)) k i - h3V (uX X j (X j + -1)) k i - 2 * h3V (fun a => if a = j then 1 else 0) k i = 2 * dhV X j k i := by
  have t := tz_diff X j
  unfold h3V dhV
  linear_combination uV 0 1 k i * t 1 0 + uV 0 2 k i * t 2 0 + uV 1 0 k i * t 0 1 + uV 1 2 k i * t 2 1 + uV 2 0 k i * t 0 2 + uV 2 1 k i * t 1 2

theorem h3_base (X : Fin 3 → ℤ) (j : Fin 3) : dP (crC (.H3, 0)) (sp j, j) (Lp (rX X)) = av bs rN (cN (.H3, 0)) (dhV X j) := by
  have c := cubic (f := fun σ => crC (.H3, 0) (Lp σ)) (cr_mon (.H3, 0)) (rX X) j
  have l := line (cr_growth (.H3, 0)) (rX X) j
  rw [l.unique c]
  have e (z : ℤ) (s : ℝ) (hs : rX X j + s = z) : crC (.H3, 0) (Lp (Function.update (rX X) j (rX X j + s))) = av bs rN (cN (.H3, 0)) (h3V (uX X j z)) := by
    rw [hs, upd_rX, cr_av]; rfl
  rw [e (X j + 1) 1 (by unfold rX; push_cast; ring), e (X j + -1) (-1) (by unfold rX; push_cast; ring), e1_rX, cr_av]
  exact av_diff rN (cN (.H3, 0)) (h3_diff X j)

theorem cN_succ (f : Family) (p : ℕ) : cN (f, p + 1) = Real.sqrt 2 * cN (f, p) := by unfold cN; rw [pow_succ']; ring
theorem ca_succ (f : Family) (p : ℕ) (X : Fin 3 → ℤ) (k : ℕ) : ca (f, p + 1) X k = opT (zL X) k (ca (f, p) X k) := by unfold ca zp; rw [Function.iterate_succ_apply']
/-- **Derivatives of the cores.** -/
theorem cr_dz {f : Family} (hf : f ≠ .Phi) (X : Fin 3 → ℤ) (j : Fin 3) : ∀ p, dP (crC (f, p)) (sp j, j) (Lp (rX X)) = av bs rN (cN (f, p)) (dz f X j p)
  | 0 => by
    cases f with
    | S =>
      have e : crC (.S, 0) = fun _ => s₀ := funext fun x => by unfold crC originalTrialCore; rw [fam_S, pow_zero, one_mul]; rfl
      rw [e]; unfold dP; rw [fderiv_fun_const]
      exact (av_zero rN (cN (.S, 0))).symm
    | Phi => exact absurd rfl hf
    | H3 => exact h3_base X j
  | p + 1 => by
    rw [cr_succ, cN_succ]
    exact d_step KK_arr KK_KC X j rN (cN (f, p)) (cr_growth (f, p)) (cr_av (f, p) X) (cr_dz hf X j p)

theorem rN_sq : rN ^ 2 = 1 / 8072064 := by unfold rN; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
/-- **`ν` at an integer point.** -/
theorem nu_num {a b : Co2} (hb : b.1 ≠ .Phi) (X : Fin 3 → ℤ) (j : Fin 3) :
    rp (crC a (Lp (rX X))) (dP (crC b) (sp j, j) (Lp (rX X))) = cN a * cN b * (tD (ca a X) (dz b.1 X j b.2) : ℤ) / 8072064 := by
  obtain ⟨f, p⟩ := b
  rw [cr_av, cr_dz hb X j p, rp_av bs_orth, rN_sq]; ring
/-- **`t` at an integer point.** -/
theorem t_num (a b : Co2) (X : Fin 3 → ℤ) (j : Fin 3) :
    (-1 / 2) * rp (crC a (Lp (rX X))) (Wf th (rX X) j (crC b (Lp (rX X)))) = -2 * (cN a * cN b) * (tD (ca a X) (wz b X j) : ℤ) / 8072064 := by
  have e : (av bs rN (4 * cN b) fun k i => opT (zL X) k (opT (kL j) k (ca b X k)) i - opT (kL j) k (opT (zL X) k (ca b X k)) i) = av bs rN (4 * cN b) (wz b X j) :=
    av_congr _ _ fun k _ => by unfold wz; rw [ca_succ]
  rw [cr_av, cr_av, w_av KK_arr KK_KC, e, rp_av bs_orth, rN_sq]; ring

/-! ### Same family: no derivative of the source -/
theorem fam_shift (f : Family) (p q : ℕ) (e : Fin 9 × Fin 3) (x : Boson 2) :
    rp (crC (f, p + 1) x) (dP (crC (f, q)) e x) = rp (crC (f, p) x) (dP (crC (f, q + 1)) e x) - (1 / Real.sqrt 2) * rp (crC (f, p) x) (KC th e (crC (f, q) x)) := by
  rw [cr_succ f p, cr_succ f q, FCP.CoreShape.yv_sym_gen maj₀, dP_step th (cr_growth (f, q)), rp_add_right, rp_smul_right]; ring
theorem k_num (a b : Co2) (X : Fin 3 → ℤ) (j : Fin 3) :
    rp (crC a (Lp (rX X))) (KC th (sp j, j) (crC b (Lp (rX X)))) = 2 * (cN a * cN b) * (tD (ca a X) (fun k => opT (kL j) k (ca b X k)) : ℤ) / 8072064 := by
  rw [cr_av, cr_av, kj_av KK_arr KK_KC, rp_av bs_orth, rN_sq]; ring

#print axioms nu_num
#print axioms t_num
#print axioms fam_shift
#print axioms k_num
end
end FCP.BlockArrays
