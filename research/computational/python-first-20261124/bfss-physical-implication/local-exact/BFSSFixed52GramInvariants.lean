import BFSSFixed52HaffPowerSum

/-! FIXED52 O8 conversion (owner option B): the trial's Gram invariants in the power-sum basis.

For any 3 × 3 matrix over a commutative ring, `two_e2`: `2 e₂ = p₁² − p₂` and `six_det`:
`6 det = p₁³ − 3 p₁ p₂ + 2 p₃`, with `p_m = tr Mᵐ`. For the Gram matrix `Gm`, `sP = p₁`,
`uP = e₂ Gm` and `vP = det Gm` are the invariants `s, u, v` of the frozen reconstruction.

`suvPW i l n` is a computable list of power-sum monomials with rational coefficients, and
`suv_expand` proves `sP^i uP^l vP^n = Σ c · p₁^a p₂^b p₃^d` over it. `mom_suv` transfers this
to the matrix moments of every moment functional of `block K⁻¹`. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace FCP.BFSSFixed52GramInvariants

open MvPolynomial
open scoped Matrix
open FCP.BFSSFixed52GaussianVolume FCP.BFSSFixed52WeightedMoments
open FCP.BFSSFixed52MomentUniqueness FCP.BFSSFixed52GramRecursion
open FCP.BFSSFixed52HaffIdentity FCP.BFSSFixed52HaffPowerSum

/-- Second elementary invariant of a 3 × 3 matrix over a commutative ring. -/
def e2g {R : Type*} [CommRing R] (M : Matrix Color Color R) : R :=
  M 0 0 * M 1 1 + M 0 0 * M 2 2 + M 1 1 * M 2 2 - M 0 1 * M 1 0 - M 0 2 * M 2 0 - M 1 2 * M 2 1

theorem two_e2 {R : Type*} [CommRing R] (M : Matrix Color Color R) :
    2 * e2g M = (M ^ 1).trace ^ 2 - (M ^ 2).trace := by
  simp [e2g, pow_succ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.trace]
  ring

theorem six_det {R : Type*} [CommRing R] (M : Matrix Color Color R) :
    6 * M.det = (M ^ 1).trace ^ 3 - 3 * (M ^ 1).trace * (M ^ 2).trace + 2 * (M ^ 3).trace := by
  rw [Matrix.det_fin_three]
  simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.trace]
  ring

/-- The trial's Gram invariants. -/
def sP : Poly := psum 1
def uP : Poly := e2g Gm
def vP : Poly := Gm.det

/-- Rational combinations of power-sum monomials. -/
abbrev PL := List (ℚ × ℕ × ℕ × ℕ)

def evalPL : PL → Poly
  | [] => 0
  | x :: L => C (x.1 : ℝ) * pw x.2.1 x.2.2.1 x.2.2.2 + evalPL L

def plMul (L L' : PL) : PL :=
  L.flatMap fun x => L'.map fun y => (x.1 * y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

def plPow (L : PL) : ℕ → PL
  | 0 => [(1, 0, 0, 0)]
  | n + 1 => plMul (plPow L n) L

def sL : PL := [(1, 1, 0, 0)]
def uL : PL := [(1/2, 2, 0, 0), (-1/2, 0, 1, 0)]
def vL : PL := [(1/6, 3, 0, 0), (-1/2, 1, 1, 0), (1/3, 0, 0, 1)]

/-- `s^i u^l v^n` in the power-sum basis. -/
def suvPW (i l n : ℕ) : PL := plMul (plMul (plPow sL i) (plPow uL l)) (plPow vL n)

theorem evalPL_append (L L' : PL) : evalPL (L ++ L') = evalPL L + evalPL L' := by
  induction L with
  | nil => simp [evalPL]
  | cons x L ih => simp only [List.cons_append, evalPL, ih]; ring

theorem pw_add (i j l i' j' l' : ℕ) : pw (i + i') (j + j') (l + l') = pw i j l * pw i' j' l' := by
  simp only [pw, pow_add]
  ring

theorem evalPL_single (x : ℚ × ℕ × ℕ × ℕ) (L' : PL) :
    evalPL (L'.map fun y => (x.1 * y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)) =
      C (x.1 : ℝ) * pw x.2.1 x.2.2.1 x.2.2.2 * evalPL L' := by
  induction L' with
  | nil => simp [evalPL]
  | cons y L' ih =>
    simp only [List.map_cons, evalPL, ih, pw_add]
    push_cast
    simp only [map_mul]
    ring

theorem evalPL_plMul (L L' : PL) : evalPL (plMul L L') = evalPL L * evalPL L' := by
  induction L with
  | nil => simp [plMul, evalPL]
  | cons x L ih =>
    simp only [plMul, List.flatMap_cons, evalPL_append] at ih ⊢
    rw [evalPL_single, ih]
    simp only [evalPL]
    ring

theorem evalPL_plPow (L : PL) (n : ℕ) : evalPL (plPow L n) = evalPL L ^ n := by
  induction n with
  | zero => simp [plPow, evalPL, pw]
  | succ n ih => rw [plPow, evalPL_plMul, ih, pow_succ]

theorem evalPL_s : evalPL sL = sP := by
  simp [evalPL, sL, sP, pw]

theorem C_half : (C ((1 / 2 : ℚ) : ℝ) : Poly) * 2 = 1 := by
  rw [← map_ofNat C 2, ← map_mul]; norm_num

theorem C_sixth : (C ((1 / 6 : ℚ) : ℝ) : Poly) * 6 = 1 := by
  rw [← map_ofNat C 6, ← map_mul]; norm_num

theorem evalPL_u : evalPL uL = uP := by
  have hn : (C ((-1 / 2 : ℚ) : ℝ) : Poly) = -C ((1 / 2 : ℚ) : ℝ) := by
    rw [← map_neg]; norm_num
  simp only [evalPL, uL, pw, pow_zero, pow_one, mul_one, one_mul, add_zero, hn]
  calc C ((1 / 2 : ℚ) : ℝ) * psum 1 ^ 2 + -C ((1 / 2 : ℚ) : ℝ) * psum 2
      = C ((1 / 2 : ℚ) : ℝ) * ((Gm ^ 1).trace ^ 2 - (Gm ^ 2).trace) := by
        rw [show psum 1 = (Gm ^ 1).trace from rfl, show psum 2 = (Gm ^ 2).trace from rfl]; ring
    _ = C ((1 / 2 : ℚ) : ℝ) * (2 * e2g Gm) := by rw [two_e2]
    _ = uP := by rw [← mul_assoc, C_half, one_mul]; rfl

theorem evalPL_v : evalPL vL = vP := by
  have h1 : (C ((-1 / 2 : ℚ) : ℝ) : Poly) = C ((1 / 6 : ℚ) : ℝ) * (-3) := by
    rw [show (-3 : Poly) = C (-3) by rw [map_neg, map_ofNat], ← map_mul]; norm_num
  have h2 : (C ((1 / 3 : ℚ) : ℝ) : Poly) = C ((1 / 6 : ℚ) : ℝ) * 2 := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  simp only [evalPL, vL, pw, pow_zero, pow_one, mul_one, one_mul, add_zero, h1, h2]
  calc C ((1 / 6 : ℚ) : ℝ) * psum 1 ^ 3 + (C ((1 / 6 : ℚ) : ℝ) * -3 * (psum 1 * psum 2) +
        C ((1 / 6 : ℚ) : ℝ) * 2 * psum 3)
      = C ((1 / 6 : ℚ) : ℝ) * ((Gm ^ 1).trace ^ 3 - 3 * (Gm ^ 1).trace * (Gm ^ 2).trace +
          2 * (Gm ^ 3).trace) := by
        rw [show psum 1 = (Gm ^ 1).trace from rfl, show psum 2 = (Gm ^ 2).trace from rfl,
          show psum 3 = (Gm ^ 3).trace from rfl]; ring
    _ = C ((1 / 6 : ℚ) : ℝ) * (6 * Gm.det) := by rw [six_det]
    _ = vP := by rw [← mul_assoc, C_sixth, one_mul]; rfl

/-- The invariant monomial `s^i u^l v^n` as a power-sum combination. -/
theorem suv_expand (i l n : ℕ) : sP ^ i * uP ^ l * vP ^ n = evalPL (suvPW i l n) := by
  rw [suvPW, evalPL_plMul, evalPL_plMul, evalPL_plPow, evalPL_plPow, evalPL_plPow, evalPL_s,
    evalPL_u, evalPL_v]

variable {K : Mat} {F : Poly → ℝ}

/-- Moments of invariant monomials, through the power-sum matrix moments. -/
theorem mom_suv (hF : IsMomentFunctional (block K⁻¹) F) (p i l n : ℕ) (a e : Color) :
    F ((Gm ^ p) a e * (sP ^ i * uP ^ l * vP ^ n)) =
      ((suvPW i l n).map fun x => (x.1 : ℝ) * MomF F p x.2.1 x.2.2.1 x.2.2.2 a e).sum := by
  rw [suv_expand]
  generalize suvPW i l n = L
  induction L with
  | nil => simp [evalPL, moment_zero hF]
  | cons x L ih =>
    simp only [evalPL, List.map_cons, List.sum_cons, mul_add]
    rw [hF.add, ih]
    congr 1
    rw [show (Gm ^ p) a e * (C (x.1 : ℝ) * pw x.2.1 x.2.2.1 x.2.2.2) =
      C (x.1 : ℝ) * ((Gm ^ p) a e * pw x.2.1 x.2.2.1 x.2.2.2) by ring, hF.C_mul]
    rfl

#print axioms two_e2
#print axioms six_det
#print axioms suv_expand
#print axioms mom_suv

end FCP.BFSSFixed52GramInvariants

end
