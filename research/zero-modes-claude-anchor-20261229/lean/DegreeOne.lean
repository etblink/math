import AnchorMoment
import FieldBound
import LiteralSections
import ReducedSource

/-! The first global source identities of the literal trial: the degree-one sections.

`field_gram`: `Re⟪Y(x)s, Y(y)s⟫ = (80/3) Σ_p x_p y_p` for all configurations `x, y`. The proof uses the
finite value at one anchor ray and covariance:
* rotations and one gauge transformation carry every unit rank-one point to the anchor ray
  (`Transport.same_anchor`), so all coordinate directions have the same norm, and two colours in the
  same spatial row are orthogonal;
* a half turn in a plane `(k, 8)` changes the sign of exactly one of two different spatial rows, so
  different rows are orthogonal.

Consequence (`mass_identity`, `tau_identity`): for the sections `(0,1)` and `(1,1)`, the native mass and
`τ` Gram functions equal the frozen polynomials of `BFSSFixed52TrialRows` at every configuration, with
constant `N = 1`. These are three mass and three `τ` records (four ordered pairs each). -/

set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

namespace FCP.DegreeOne
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ReducedTrial FCP.FrameField FCP.Transport
open FCP.BFSSP3AuxHardyG18HBD8
open scoped BigOperators

local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed

/-! ### Linear algebra, for any target -/
section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem norm_add_rp (a b : V) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * rp a b + ‖b‖ ^ 2 := by
  rw [← rp_self, rp_add_left, rp_add_right, rp_add_right, rp_self, rp_self, rp_comm b a]; ring

theorem rp_zero_of_flip {a b : V} (h : ‖a + b‖ = ‖a - b‖) : rp a b = 0 := by
  have h1 := norm_add_rp a b
  have h2 := norm_add_rp a (-b)
  rw [← sub_eq_add_neg, ← h, norm_neg, ← neg_one_smul ℝ b, rp_smul_right] at h2
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem gram_of_orthogonal {A : ι → V} {C : ℝ} (h : ∀ p q, rp (A p) (A q) = if p = q then C else 0)
    (x y : ι → ℝ) : rp (∑ p, x p • A p) (∑ p, y p • A p) = C * ∑ p, x p * y p := by
  simp only [rp_sum_left, rp_sum_right, rp_smul_left, rp_smul_right, h, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem dP_linear {A : ι → V} {P : EuclideanSpace ℝ ι → V} (h : ∀ x, P x = ∑ p, x p • A p) (e : ι)
    (x : EuclideanSpace ℝ ι) : dP P e x = A e := by
  let L : EuclideanSpace ℝ ι →L[ℝ] V := ∑ p, (EuclideanSpace.proj p : EuclideanSpace ℝ ι →L[ℝ] ℝ).smulRight (A p)
  have hL : P = L := funext fun y => by rw [h]; simp [L]
  rw [dP, hL, L.fderiv, ← hL, h]
  simp only [FCP.BFSSFixed52ChargeIBP.ed, PiLp.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
end Generic

/-! ### The field on the literal vector -/

/-- `Y(e_p) s`. -/
def B (p : SpaceIndex × ColorIndex 2) : Fermion 2 :=
  FieldBound.along₁ (fun a i => originalTrialK pairedAlgebraData a i) p s₀

theorem field_lin (x : Boson 2) : FieldPowers.Y x s₀ = ∑ p, x p • B p := by
  rw [FieldBound.package.1 x, _root_.sum_apply]; rfl

theorem field_row (n : Fin 9 → ℝ) (q : Fin 3 → ℝ) :
    FieldPowers.Y (valley 1 n q) s₀ = ∑ p : SpaceIndex × ColorIndex 2, (n p.1 * q p.2) • B p := by
  rw [field_lin]
  exact Finset.sum_congr rfl fun p _ => congrArg (· • B p) (by
    change 1 * n p.1 * q p.2 = n p.1 * q p.2; rw [one_mul])

theorem same_norm {x y : Boson 2} (h : Same x y) : ‖FieldPowers.Y x s₀‖ = ‖FieldPowers.Y y s₀‖ := by
  have := h Polynomial.X
  unfold FieldPowers.Z at this
  rwa [Polynomial.aeval_X, Polynomial.aeval_X] at this

/-- `Y(e_i ⊗ q) s`. -/
def R (i : Fin 9) (q : Fin 3 → ℝ) : Fermion 2 := ∑ a : Fin 3, q a • B (i, a)

theorem field_axis (i : Fin 9) (q : Fin 3 → ℝ) : FieldPowers.Y (valley 1 (axis i) q) s₀ = R i q := by
  rw [field_row, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun a _ => congrArg (· • B (i, a)) (by
      change (if i = i then (1 : ℝ) else 0) * q a = q a; rw [ite_eq_left rfl, one_mul])
  · intro j _ hj
    refine Finset.sum_eq_zero fun a _ => ?_
    change ((if j = i then (1 : ℝ) else 0) * q a) • B (j, a) = 0
    rw [ite_eq_right hj, zero_mul, zero_smul]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- Every unit colour direction in every spatial row has the anchor value. -/
theorem row_norm (i : Fin 9) (q : Fin 3 → ℝ) (hq : ∑ b, q b ^ 2 = 1) : ‖R i q‖ ^ 2 = 80 / 3 := by
  have hn : ∑ k, axis i k ^ 2 = 1 := by
    unfold axis
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [ite_eq_right hj]; norm_num)
      (fun h => absurd (Finset.mem_univ i) h), ite_eq_left rfl, one_pow]
  rw [← field_axis, same_norm (same_anchor (axis i) q hn hq)]
  exact AnchorMoment.anchor_Y

/-- A half turn in the plane `(k, 8)` changes the sign of the rows `k` and `8` only. -/
theorem half_turn (k : Fin 9) (hk : k ≠ 8) (i : Fin 9) (q : Fin 3 → ℝ) :
    orbitalPlaneIsometry k Real.pi (valley 1 (axis i) q) =
      (if i = k ∨ i = 8 then (-1 : ℝ) else 1) • valley 1 (axis i) q := by
  rw [plane_valley k hk]
  ext ⟨l, a⟩
  change 1 * (if l = k then Real.cos Real.pi * axis i k - Real.sin Real.pi * axis i 8
      else if l = 8 then Real.cos Real.pi * axis i 8 + Real.sin Real.pi * axis i k else axis i l) * q a =
    (if i = k ∨ i = 8 then (-1 : ℝ) else 1) * (1 * axis i l * q a)
  rw [Real.cos_pi, Real.sin_pi]
  unfold axis
  by_cases h1 : l = k
  · subst h1
    by_cases h2 : l = i
    · subst h2; simp
    · simp [h2]
  · by_cases h3 : l = 8
    · subst h3
      by_cases h2 : (8 : Fin 9) = i
      · subst h2; simp [h1]
      · simp [h1, h2]
    · by_cases h2 : l = i
      · subst h2; simp [h1, h3]
      · simp [h1, h2, h3]

theorem separates : ∀ i j : Fin 9, i ≠ j → ∃ k : Fin 9, k ≠ 8 ∧
    (((i = k ∨ i = 8) ∧ ¬(j = k ∨ j = 8)) ∨ (¬(i = k ∨ i = 8) ∧ (j = k ∨ j = 8))) := by decide

theorem field_add (x y : Boson 2) :
    FieldPowers.Y (x + y) s₀ = FieldPowers.Y x s₀ + FieldPowers.Y y s₀ := by
  rw [field_lin, field_lin, field_lin, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => add_smul (x p) (y p) (B p)

theorem field_smul (t : ℝ) (x : Boson 2) : FieldPowers.Y (t • x) s₀ = t • FieldPowers.Y x s₀ := by
  rw [field_lin, field_lin, Finset.smul_sum]
  exact Finset.sum_congr rfl fun p _ => mul_smul t (x p) (B p)

/-- Different spatial rows are orthogonal. -/
theorem row_orthogonal {i j : Fin 9} (h : i ≠ j) (q q' : Fin 3 → ℝ) : rp (R i q) (R j q') = 0 := by
  obtain ⟨k, hk, hs⟩ := separates i j h
  have h1 := same_norm (same_plane k hk Real.pi (valley 1 (axis i) q + valley 1 (axis j) q'))
  rw [map_add, half_turn k hk, half_turn k hk, field_add, field_add, field_smul, field_smul,
    field_axis, field_axis] at h1
  rcases hs with ⟨a, b⟩ | ⟨a, b⟩
  · rw [ite_eq_left a, ite_eq_right b, one_smul, neg_one_smul, neg_add_eq_sub, norm_sub_rev] at h1
    exact rp_zero_of_flip h1.symm
  · rw [ite_eq_right a, ite_eq_left b, one_smul, neg_one_smul, ← sub_eq_add_neg] at h1
    exact rp_zero_of_flip h1.symm

def dl (a b : Fin 3) : ℝ := if b = a then 1 else 0

theorem R_delta (i : Fin 9) (a : Fin 3) : R i (dl a) = B (i, a) := by
  unfold R dl
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem R_pair (i : Fin 9) (a b : Fin 3) (t : ℝ) :
    R i (fun c => t * (dl a c + dl b c)) = t • (B (i, a) + B (i, b)) := by
  rw [← R_delta, ← R_delta]
  unfold R
  rw [← Finset.sum_add_distrib, Finset.smul_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [mul_smul, add_smul]

theorem delta_unit (a : Fin 3) : ∑ c, dl a c ^ 2 = 1 := by
  fin_cases a <;> simp [dl]

theorem pair_unit {a b : Fin 3} (h : a ≠ b) (t : ℝ) (ht : t ^ 2 = 1 / 2) :
    ∑ c, (t * (dl a c + dl b c)) ^ 2 = 1 := by
  have e : ∑ c, (dl a c + dl b c) ^ 2 = 2 := by
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | (simp [dl, Fin.sum_univ_three]; try norm_num)
  simp only [mul_pow, ← Finset.mul_sum, e, ht]
  norm_num

/-- **The coordinate vectors are orthogonal with equal norms.** -/
theorem B_gram (p q : SpaceIndex × ColorIndex 2) : rp (B p) (B q) = if p = q then (80 / 3 : ℝ) else 0 := by
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := q
  have hn (i : Fin 9) (a : Fin 3) : ‖B (i, a)‖ ^ 2 = 80 / 3 := by
    rw [← R_delta]; exact row_norm i _ (delta_unit a)
  by_cases hij : i = j
  · subst hij
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left rfl, rp_self, hn]
    · rw [ite_eq_right fun e => hab (congrArg Prod.snd e)]
      have ht : (Real.sqrt (1 / 2)) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
      have h1 := row_norm i _ (pair_unit hab _ ht)
      rw [R_pair, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ht, norm_add_rp, hn, hn] at h1
      linarith
  · rw [ite_eq_right fun e => hij (congrArg Prod.fst e), ← R_delta, ← R_delta]
    exact row_orthogonal hij _ _

/-- **`Re⟪Y(x)s, Y(y)s⟫ = (80/3) x·y`** at all configurations. -/
theorem field_gram (x y : Boson 2) :
    rp (FieldPowers.Y x s₀) (FieldPowers.Y y s₀) = 80 / 3 * ∑ p, x p * y p := by
  rw [field_lin, field_lin]
  exact gram_of_orthogonal B_gram x y

/-! ### The two degree-one sections -/

/-- The literal coefficients. -/
def cs (l : ℕ × ℕ) : ℤ := if l = (0, 1) then 132013055514057333800960 else -999999999999999983222784

theorem rows_first : rowsAt (0, 1) = [⟨1, .S, 1, 0, 0, 0, 0, 1, 1, 132013055514057333800960⟩] ∧
    rowsAt (1, 1) = [⟨425, .S, 1, 0, 0, 0, 1, 41, 1, -999999999999999983222784⟩] := by decide +kernel

/-- A row without invariant powers is its core. -/
theorem row_plain {E V : Type*} [AddCommMonoid V] [Module ℝ V] (s u : E → ℝ) (core : Family → ℕ → E → V)
    (r : BFSSFixed52.Row) (hs : r.sPower = 0) (hu : r.uPower = 0) (X : E) :
    rowPolynomial s u core r X = core r.family r.power X := by
  unfold rowPolynomial
  rw [hs, hu, pow_zero, pow_zero, one_mul, one_smul]

theorem row_value (lab idx deg : ℕ) (w : Fin 2) (c : ℤ) (X : Boson 2) :
    rowP pairedAlgebraData s₀ ⟨lab, .S, 1, 0, 0, 0, w, idx, deg, c⟩ X = FieldPowers.Y X s₀ := by
  have h := FieldPowers.pow_eq X s₀ 1
  rw [pow_one] at h
  exact (row_plain _ _ _ _ rfl rfl X).trans h.symm

def degOne : List (ℕ × ℕ) := [(0, 1), (1, 1)]

theorem sec_first {l : ℕ × ℕ} (h : l ∈ degOne) (X : Boson 2) :
    sec pairedAlgebraData s₀ l X = (cs l : ℝ) • FieldPowers.Y X s₀ := by
  have key (r : BFSSFixed52.Row) (hr : rowsAt l = [r]) (hc : (r.coefficient : ℝ) = cs l)
      (hv : rowP pairedAlgebraData s₀ r X = FieldPowers.Y X s₀) :
      sec pairedAlgebraData s₀ l X = (cs l : ℝ) • FieldPowers.Y X s₀ := by
    unfold sec
    rw [hr, List.map_singleton, List.sum_singleton, hv, hc]
  rcases List.mem_cons.mp h with e | e
  · subst e; exact key _ rows_first.1 rfl (row_value _ _ _ _ _ X)
  · rw [List.mem_singleton] at e
    subst e; exact key _ rows_first.2 rfl (row_value _ _ _ _ _ X)

theorem frozen_first : ∀ l ∈ degOne, ∀ r ∈ degOne,
    look BFSSFixed52TrialRows.rec_mass true l r = [((1, 0, 0), 0, ((cs l * cs r : ℤ) : ℚ) * (80 / 3))] ∧
    look BFSSFixed52TrialRows.rec_tau true l r = [((0, 0, 0), 0, 27 * (((cs l * cs r : ℤ) : ℚ) * (80 / 3)))] := by
  decide +kernel

/-- **Mass**: native Gram function `= N ·` frozen polynomial, `N = 1`, at every configuration. -/
theorem mass_identity {l r : ℕ × ℕ} (hl : l ∈ degOne) (hr : r ∈ degOne) (x : Boson 2) :
    gM (sec pairedAlgebraData s₀ l) (sec pairedAlgebraData s₀ r) x =
      1 * frz BFSSFixed52TrialRows.rec_mass true l r x := by
  rw [gM, sec_first hl, sec_first hr, rp_smul_left, rp_smul_right, field_gram, sum_sq, frz,
    (frozen_first l hl r hr).1, List.map_singleton, List.sum_singleton]
  push_cast
  ring

/-- **`τ`**: native derivative Gram function `= N ·` frozen polynomial, `N = 1`. -/
theorem tau_identity {l r : ℕ × ℕ} (hl : l ∈ degOne) (hr : r ∈ degOne) (x : Boson 2) :
    gT (sec pairedAlgebraData s₀ l) (sec pairedAlgebraData s₀ r) x =
      1 * frz BFSSFixed52TrialRows.rec_tau true l r x := by
  have hd {l : ℕ × ℕ} (hl : l ∈ degOne) (e : SpaceIndex × ColorIndex 2) :
      dP (sec pairedAlgebraData s₀ l) e x = (cs l : ℝ) • B e :=
    dP_linear (A := fun p => (cs l : ℝ) • B p) (fun y => by
      rw [sec_first hl, field_lin, Finset.smul_sum]
      exact Finset.sum_congr rfl fun p _ => smul_comm _ _ _) e x
  have hs : gT (sec pairedAlgebraData s₀ l) (sec pairedAlgebraData s₀ r) x =
      ∑ _e : SpaceIndex × ColorIndex 2, (cs l : ℝ) * ((cs r : ℝ) * (80 / 3)) := by
    unfold gT
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hd hl, hd hr, rp_smul_left, rp_smul_right, B_gram, ite_eq_left rfl]
  have hcard : (Finset.univ : Finset (SpaceIndex × ColorIndex 2)).card = 27 := by
    rw [Finset.card_univ, Fintype.card_prod]; rfl
  rw [hs, Finset.sum_const, hcard, frz, (frozen_first l hl r hr).2, List.map_singleton,
    List.sum_singleton, nsmul_eq_mul]
  push_cast
  ring

end

#print axioms field_gram
#print axioms mass_identity
#print axioms tau_identity

end FCP.DegreeOne
