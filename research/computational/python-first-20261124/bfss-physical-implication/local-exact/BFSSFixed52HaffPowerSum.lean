import BFSSFixed52HaffIdentity

/-! FIXED52 W2 step 7 (owner option B): the Stein–Haff identity on power-sum monomials,
with Cayley–Hamilton reductions, as closed relations among matrix moments.

`pw i j l = psum 1 ^ i * psum 2 ^ j * psum 3 ^ l` and
`MomF F k i j l = (F ((Gm^k) a e * pw i j l))_(a,e)`. For every moment functional `F` of
`block K⁻¹`:

* `haff_pw`: `MomF (k+1) w = ½ K⁻¹ (9 MomF k w + T_k-term + 2i MomF (k+1) w(i-1)
     + 4j MomF (k+2) w(j-1) + 6l MomF (k+3) w(l-1))` entrywise, with `T₀ = 0`,
  `T₁ = Gm + p₁ I` (`tm1`) and `T₂ = 2 Gm² + p₁ Gm + p₂ I` (`tm2`);
* `mom_zero`, `trace_mom`: scalars are `MomF 0 w = F (pw w) • 1` and traces of `MomF m`;
* `mom_ch`: Cayley–Hamilton `6 G³ = 6 p₁ G² − 3 (p₁² − p₂) G + (p₁³ − 3 p₁ p₂ + 2 p₃) I`
  inside the moments;
* `ch_elem`: for a real 3 × 3 matrix, `A³ = e₁ A² − e₂ A + det A • 1`, `tr A² = e₁² − 2 e₂`.

These are the relations a certificate checker over `ℚ[e₁, e₂, e₃]` has to verify. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace FCP.BFSSFixed52HaffPowerSum

open MvPolynomial
open scoped Matrix
open FCP.BFSSFixed52GaussianVolume FCP.BFSSFixed52WeightedMoments
open FCP.BFSSFixed52CovarianceMoments FCP.BFSSFixed52MomentUniqueness
open FCP.BFSSFixed52GramRecursion FCP.BFSSFixed52HaffIdentity

/-- Power-sum monomials. -/
def pw (i j l : ℕ) : Poly := psum 1 ^ i * psum 2 ^ j * psum 3 ^ l

/-- Matrix moments `F ((Gm^k) a e * pw i j l)`. -/
def MomF (F : Poly → ℝ) (k i j l : ℕ) : Mat :=
  Matrix.of fun a e => F ((Gm ^ k) a e * pw i j l)

/-- Cayley–Hamilton in power-sum form, for any 3 × 3 matrix over a commutative ring. -/
theorem ch_psum {R : Type*} [CommRing R] (M : Matrix Color Color R) :
    (6 : R) • M ^ 3 = (6 * (M ^ 1).trace) • M ^ 2 -
      (3 * ((M ^ 1).trace ^ 2 - (M ^ 2).trace)) • M ^ 1 +
        ((M ^ 1).trace ^ 3 - 3 * (M ^ 1).trace * (M ^ 2).trace + 2 * (M ^ 3).trace) •
          (1 : Matrix Color Color R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.trace] <;>
    ring

/-- Second elementary invariant of a real 3 × 3 matrix. -/
def e2 (A : Mat) : ℝ :=
  A 0 0 * A 1 1 + A 0 0 * A 2 2 + A 1 1 * A 2 2 - A 0 1 * A 1 0 - A 0 2 * A 2 0 - A 1 2 * A 2 1

/-- Cayley–Hamilton with elementary invariants. -/
theorem ch_elem (A : Mat) : A ^ 3 = A.trace • A ^ 2 - e2 A • A + A.det • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.trace,
      Matrix.det_fin_three, e2] <;>
    ring

theorem trace_sq (A : Mat) : (A ^ 2).trace = A.trace ^ 2 - 2 * e2 A := by
  simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.trace, e2]
  ring

theorem sum_pow_mul (k m : ℕ) (b e : Color) :
    ∑ c, (Gm ^ k) c e * (Gm ^ m) c b = (Gm ^ (k + m)) b e := by
  rw [add_comm, pow_add, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun c _ => by rw [Gm_pow_symm m b c, mul_comm]

theorem polar_pw (c b : Color) (i j l : ℕ) :
    polar c b (pw i j l) =
      C (2 * i : ℝ) * ((Gm ^ 1) c b * pw (i - 1) j l) +
        C (4 * j : ℝ) * ((Gm ^ 2) c b * pw i (j - 1) l) +
          C (6 * l : ℝ) * ((Gm ^ 3) c b * pw i j (l - 1)) := by
  have h1 : polar c b (psum 1) = 2 * (((0 : ℕ) : Poly) + 1) * (Gm ^ 1) c b := polar_psum c b 0
  have h2 : polar c b (psum 2) = 2 * (((1 : ℕ) : Poly) + 1) * (Gm ^ 2) c b := polar_psum c b 1
  have h3 : polar c b (psum 3) = 2 * (((2 : ℕ) : Poly) + 1) * (Gm ^ 3) c b := polar_psum c b 2
  simp only [pw, polar_mul, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, h1, h2, h3,
    map_mul, map_ofNat, map_natCast]
  push_cast
  ring

variable {K : Mat} {F : Poly → ℝ}

theorem moment_polar_term (hF : IsMomentFunctional (block K⁻¹) F) (k m : ℕ) (r : ℝ)
    (b e : Color) (Q : Poly) :
    ∑ c, F ((Gm ^ k) c e * (C r * ((Gm ^ m) c b * Q))) = r * F ((Gm ^ (k + m)) b e * Q) := by
  have h (c : Color) : (Gm ^ k) c e * (C r * ((Gm ^ m) c b * Q)) =
      C r * ((Gm ^ k) c e * (Gm ^ m) c b * Q) := by ring
  simp_rw [h, hF.C_mul]
  rw [← Finset.mul_sum, ← moment_sum hF, ← Finset.sum_mul, sum_pow_mul]

/-- The Stein–Haff identity on power-sum monomials. -/
theorem haff_pw (hF : IsMomentFunctional (block K⁻¹) F) (k i j l : ℕ) (a e : Color) :
    MomF F (k + 1) i j l a e =
      1 / 2 * ∑ b, K⁻¹ a b * (9 * MomF F k i j l b e + F (Tm k b e * pw i j l) +
        (2 * i) * MomF F (k + 1) (i - 1) j l b e + (4 * j) * MomF F (k + 2) i (j - 1) l b e +
          (6 * l) * MomF F (k + 3) i j (l - 1) b e) := by
  simp only [MomF, Matrix.of_apply]
  rw [haff hF]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  simp_rw [polar_pw, mul_add, hF.add, Finset.sum_add_distrib]
  rw [moment_polar_term hF, moment_polar_term hF, moment_polar_term hF]
  ring

theorem tm0 (hF : IsMomentFunctional (block K⁻¹) F) (b e : Color) (P : Poly) :
    F (Tm 0 b e * P) = 0 := by
  simp only [Tm, Matrix.zero_apply, zero_mul]
  exact moment_zero hF

theorem tm1 (hF : IsMomentFunctional (block K⁻¹) F) (b e : Color) (i j l : ℕ) :
    F (Tm 1 b e * pw i j l) = MomF F 1 i j l b e + MomF F 0 (i + 1) j l b e := by
  have h : Tm 1 b e * pw i j l = (Gm ^ 1) b e * pw i j l + (Gm ^ 0) b e * pw (i + 1) j l := by
    simp only [Tm, Matrix.zero_mul, zero_add, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      pow_zero, pw]
    ring
  rw [h, hF.add]
  rfl

theorem tm2 (hF : IsMomentFunctional (block K⁻¹) F) (b e : Color) (i j l : ℕ) :
    F (Tm 2 b e * pw i j l) =
      2 * MomF F 2 i j l b e + MomF F 1 (i + 1) j l b e + MomF F 0 i (j + 1) l b e := by
  have h : Tm 2 b e * pw i j l = C 2 * ((Gm ^ 2) b e * pw i j l) +
      (Gm ^ 1) b e * pw (i + 1) j l + (Gm ^ 0) b e * pw i (j + 1) l := by
    simp only [Tm, Matrix.zero_mul, zero_add, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.one_apply, pow_succ, pow_zero, Fin.sum_univ_three, pw, map_ofNat]
    split_ifs <;> ring
  rw [h, hF.add, hF.add, hF.C_mul]
  rfl

theorem mom_zero (hF : IsMomentFunctional (block K⁻¹) F) (i j l : ℕ) :
    MomF F 0 i j l = F (pw i j l) • (1 : Mat) := by
  ext a e
  simp only [MomF, Matrix.of_apply, pow_zero, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  split_ifs
  · rfl
  · exact moment_zero hF

theorem trace_mom (hF : IsMomentFunctional (block K⁻¹) F) (m i j l : ℕ) :
    F (psum m * pw i j l) = (MomF F m i j l).trace := by
  have h : psum m * pw i j l = ∑ a, (Gm ^ m) a a * pw i j l := by
    rw [BFSSFixed52HaffIdentity.psum, Matrix.trace, Finset.sum_mul]
    rfl
  rw [h, moment_sum hF]
  rfl

theorem scalar_s (hF : IsMomentFunctional (block K⁻¹) F) (i j l : ℕ) :
    F (pw (i + 1) j l) = (MomF F 1 i j l).trace := by
  rw [← trace_mom hF]
  congr 1
  simp only [pw]
  ring

theorem scalar_p2 (hF : IsMomentFunctional (block K⁻¹) F) (i j l : ℕ) :
    F (pw i (j + 1) l) = (MomF F 2 i j l).trace := by
  rw [← trace_mom hF]
  congr 1
  simp only [pw]
  ring

theorem scalar_p3 (hF : IsMomentFunctional (block K⁻¹) F) (i j l : ℕ) :
    F (pw i j (l + 1)) = (MomF F 3 i j l).trace := by
  rw [← trace_mom hF]
  congr 1
  simp only [pw]
  ring

/-- Cayley–Hamilton inside the moments, written without subtraction. -/
theorem mom_ch (hF : IsMomentFunctional (block K⁻¹) F) (k i j l : ℕ) (a e : Color) :
    6 * MomF F (k + 3) i j l a e + 3 * MomF F (k + 1) (i + 2) j l a e +
        3 * MomF F k (i + 1) (j + 1) l a e =
      6 * MomF F (k + 2) (i + 1) j l a e + 3 * MomF F (k + 1) i (j + 1) l a e +
        MomF F k (i + 3) j l a e + 2 * MomF F k i j (l + 1) a e := by
  have hM : (6 : Poly) • Gm ^ (k + 3) = (6 * psum 1) • Gm ^ (k + 2) -
      (3 * (psum 1 ^ 2 - psum 2)) • Gm ^ (k + 1) +
        (psum 1 ^ 3 - 3 * psum 1 * psum 2 + 2 * psum 3) • Gm ^ k := by
    have h := congrArg (fun N => Gm ^ k * N) (ch_psum Gm)
    simp only [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, ← pow_add] at h
    exact h
  have he := congrFun (congrFun hM a) e
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul] at he
  have hP : C 6 * ((Gm ^ (k + 3)) a e * pw i j l) + C 3 * ((Gm ^ (k + 1)) a e * pw (i + 2) j l) +
        C 3 * ((Gm ^ k) a e * pw (i + 1) (j + 1) l) =
      C 6 * ((Gm ^ (k + 2)) a e * pw (i + 1) j l) + C 3 * ((Gm ^ (k + 1)) a e * pw i (j + 1) l) +
        (Gm ^ k) a e * pw (i + 3) j l + C 2 * ((Gm ^ k) a e * pw i j (l + 1)) := by
    simp only [map_ofNat, pw]
    linear_combination (psum 1 ^ i * psum 2 ^ j * psum 3 ^ l) * he
  have := congrArg F hP
  simp only [hF.add, hF.C_mul] at this
  simpa only [MomF, Matrix.of_apply] using this

#print axioms ch_psum
#print axioms ch_elem
#print axioms trace_sq
#print axioms haff_pw
#print axioms tm0
#print axioms tm1
#print axioms tm2
#print axioms mom_zero
#print axioms scalar_s
#print axioms scalar_p2
#print axioms scalar_p3
#print axioms mom_ch

end FCP.BFSSFixed52HaffPowerSum

end
