import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The frozen 52 physical-width rows and the first derivative of their literal assembly. -/
set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52
noncomputable section

inductive Family where
  | S | Phi | H3
  deriving DecidableEq

def Family.degree : Family → ℕ
  | .S => 0
  | .Phi | .H3 => 3

structure Row where
  label : ℕ
  family : Family
  power : ℕ
  sPower : ℕ
  uPower : ℕ
  detPower : ℕ
  width : Fin 2
  matrixIndex : ℕ
  degree : ℕ
  coefficient : ℤ
  deriving DecidableEq

def Row.polynomialDegree (r : Row) : ℕ :=
  2 * r.sPower + 4 * r.uPower + (r.family.degree + r.power)

-- Frozen rows in manifest order.
def rows : List Row :=
[
  ⟨1, .S, 1, 0, 0, 0, 0, 1, 1, 132013055514057333800960⟩,
  ⟨2, .S, 2, 0, 0, 0, 0, 2, 2, 4309994777787383152640⟩,
  ⟨3, .S, 3, 0, 0, 0, 0, 3, 3, -1953359433471240962048⟩,
  ⟨4, .S, 4, 0, 0, 0, 0, 4, 4, 10192346984980023296⟩,
  ⟨5, .S, 5, 0, 0, 0, 0, 5, 5, 4631223461676508160⟩,
  ⟨6, .S, 6, 0, 0, 0, 0, 6, 6, -139512589709260928⟩,
  ⟨37, .Phi, 2, 0, 0, 0, 0, 11, 5, -154244599121118048⟩,
  ⟨39, .Phi, 4, 0, 0, 0, 0, 13, 7, -591208630617508⟩,
  ⟨40, .Phi, 5, 0, 0, 0, 0, 14, 8, 5137229168296⟩,
  ⟨54, .S, 1, 1, 0, 0, 0, 16, 3, 53255277504715087151104⟩,
  ⟨55, .S, 2, 1, 0, 0, 0, 17, 4, -7530876108738595389440⟩,
  ⟨56, .S, 3, 1, 0, 0, 0, 18, 5, 295465569168793403392⟩,
  ⟨57, .S, 4, 1, 0, 0, 0, 19, 6, 1652317376475548160⟩,
  ⟨58, .S, 5, 1, 0, 0, 0, 20, 7, -388999904669573376⟩,
  ⟨59, .S, 6, 1, 0, 0, 0, 21, 8, 9617217239284678⟩,
  ⟨90, .Phi, 2, 1, 0, 0, 0, 24, 7, 45918433451981312⟩,
  ⟨107, .S, 1, 0, 1, 0, 0, 27, 5, -37650478580993607335936⟩,
  ⟨108, .S, 2, 0, 1, 0, 0, 28, 6, 3111750568582379995136⟩,
  ⟨109, .S, 3, 0, 1, 0, 0, 29, 7, -27516807011003949056⟩,
  ⟨110, .S, 4, 0, 1, 0, 0, 30, 8, -158295053292066240⟩,
  ⟨160, .S, 1, 1, 1, 0, 0, 34, 7, 1660411395602951176192⟩,
  ⟨161, .S, 2, 1, 1, 0, 0, 35, 8, -118008673454276886528⟩,
  ⟨425, .S, 1, 0, 0, 0, 1, 41, 1, -999999999999999983222784⟩,
  ⟨426, .S, 2, 0, 0, 0, 1, 42, 2, -70481284686307942989824⟩,
  ⟨427, .S, 3, 0, 0, 0, 1, 43, 3, 15002281848782356217856⟩,
  ⟨428, .S, 4, 0, 0, 0, 1, 44, 4, 79539174858881269760⟩,
  ⟨429, .S, 5, 0, 0, 0, 1, 45, 5, -36261720359548518400⟩,
  ⟨430, .S, 6, 0, 0, 0, 1, 46, 6, 873057857720930688⟩,
  ⟨461, .Phi, 2, 0, 0, 0, 1, 51, 5, 4940129383876881408⟩,
  ⟨463, .Phi, 4, 0, 0, 0, 1, 53, 7, -8887777683497717⟩,
  ⟨464, .Phi, 5, 0, 0, 0, 1, 54, 8, 244117163640352⟩,
  ⟨478, .S, 1, 1, 0, 0, 1, 56, 3, -324770963707603646939136⟩,
  ⟨479, .S, 2, 1, 0, 0, 1, 57, 4, 29830368115312180592640⟩,
  ⟨480, .S, 3, 1, 0, 0, 1, 58, 5, -102701644181856550912⟩,
  ⟨481, .S, 4, 1, 0, 0, 1, 59, 6, -89214171909468061696⟩,
  ⟨482, .S, 5, 1, 0, 0, 1, 60, 7, 3301423749474391552⟩,
  ⟨483, .S, 6, 1, 0, 0, 1, 61, 8, -48131424521829976⟩,
  ⟨514, .Phi, 2, 1, 0, 0, 1, 64, 7, -441275068979590976⟩,
  ⟨531, .S, 1, 0, 1, 0, 1, 67, 5, 315770203626346840588288⟩,
  ⟨532, .S, 2, 0, 1, 0, 1, 68, 6, -5556094530610749505536⟩,
  ⟨533, .S, 3, 0, 1, 0, 1, 69, 7, -627329808654485159936⟩,
  ⟨534, .S, 4, 0, 1, 0, 1, 70, 8, 11389047011200251904⟩,
  ⟨584, .S, 1, 1, 1, 0, 1, 74, 7, -28258742089584870424576⟩,
  ⟨585, .S, 2, 1, 1, 0, 1, 75, 8, 1336709520116786659328⟩,
  ⟨1066, .H3, 2, 0, 0, 0, 0, 82, 5, 4418976406638486528⟩,
  ⟨1068, .H3, 4, 0, 0, 0, 0, 84, 7, 14795026470529974⟩,
  ⟨1069, .H3, 5, 0, 0, 0, 0, 85, 8, -252409964172480⟩,
  ⟨1094, .H3, 2, 0, 0, 0, 1, 88, 5, -139099670289464999936⟩,
  ⟨1096, .H3, 4, 0, 0, 0, 1, 90, 7, 301945319470119488⟩,
  ⟨1097, .H3, 5, 0, 0, 0, 1, 91, 8, -8123573995514086⟩,
  ⟨1150, .H3, 2, 1, 0, 0, 0, 94, 7, -956487895345667072⟩,
  ⟨1234, .H3, 2, 1, 0, 0, 1, 100, 7, 9564725954676117504⟩
]

/-- The literal large and small Gaussian widths for each profile, in manifest order. -/
def widths (i : Fin 2) : ℚ × ℚ :=
  if i = 0 then (29 / 10, 29 / 20) else (87 / 20, 29 / 20)

/-- The manifest uses positive degrees, the literal polynomial grading and no determinant power. -/
theorem rows_valid :
    rows.length = 52 ∧
      ∀ r ∈ rows, 0 < r.degree ∧ r.degree = r.polynomialDegree ∧ r.detPower = 0 := by
  have h : rows.all (fun r => decide
      (0 < r.degree ∧ r.degree = r.polynomialDegree ∧ r.detPower = 0)) = true := by decide
  exact ⟨by decide, fun r hr => of_decide_eq_true ((List.all_eq_true.mp h) r hr)⟩

#print axioms rows_valid

def firstJetCoefficient : ℤ := -867986944485942649421824

private theorem linear_rows :
    rows.filter (fun r => r.degree == 1) =
      [⟨1, .S, 1, 0, 0, 0, 0, 1, 1, 132013055514057333800960⟩, ⟨425, .S, 1, 0, 0, 0, 1, 41, 1, -999999999999999983222784⟩] := by decide

def rowPolynomial {E V : Type*} [AddCommMonoid V] [Module ℝ V]
    (s u : E → ℝ) (core : Family → ℕ → E → V) (r : Row) (X : E) : V :=
  (s X ^ r.sPower * u X ^ r.uPower) • core r.family r.power X

/-- The two invariant powers multiply the indicated core, coefficient and physical-width profile. -/
def trial {E V : Type*} [AddCommMonoid V] [Module ℝ V]
    (s u : E → ℝ) (core : Family → ℕ → E → V) (profile : ℚ × ℚ → E → ℝ) (X : E) : V :=
  (rows.map fun r =>
    ((r.coefficient : ℝ) * profile (widths r.width) X) • rowPolynomial s u core r X).sum

private theorem rowPolynomial_scale {E V : Type*} [SMul ℝ E] [AddCommMonoid V] [Module ℝ V]
    (s u : E → ℝ) (core : Family → ℕ → E → V) (r : Row) (X : E) (t : ℝ)
    (hs : s (t • X) = t ^ 2 * s X) (hu : u (t • X) = t ^ 4 * u X)
    (hc : core r.family r.power (t • X) = t ^ (r.family.degree + r.power) • core r.family r.power X) :
    rowPolynomial s u core r (t • X) = t ^ r.polynomialDegree • rowPolynomial s u core r X := by
  simp only [rowPolynomial, hs, hu, hc, mul_pow, smul_smul, Row.polynomialDegree, pow_add, pow_mul]
  congr 1
  ring

private theorem hasDerivAt_list_sum {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (rs : List ι) (f : ι → ℝ → V) (d : ι → V)
    (h : ∀ r ∈ rs, HasDerivAt (f r) (d r) 0) :
    HasDerivAt (fun t => (rs.map fun r => f r t).sum) (rs.map d).sum 0 := by
  induction rs with
  | nil => exact hasDerivAt_const 0 (0 : V)
  | cons r rs ih =>
    change HasDerivAt (fun t => f r t + (rs.map fun q => f q t).sum)
      (d r + (rs.map d).sum) 0
    exact HasDerivAt.add (h r (List.mem_cons_self ..)) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem sum_first_jet {V : Type*} [AddCommMonoid V]
    (rs : List Row) (v : Row → V) :
    (rs.map (fun r => if r.degree = 1 then v r else 0)).sum =
      ((rs.filter fun r => r.degree == 1).map v).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : r.degree = 1 <;> simp [h, ih]

private theorem row_hasDerivAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (r : Row) (hpositive : 0 < r.degree) (P : ℝ → ℝ) (d : ℝ)
    (hP : HasDerivAt P d 0) (hP0 : P 0 = 1) (v : V) :
    HasDerivAt (fun t : ℝ => ((r.coefficient : ℝ) * t ^ r.degree * P t) • v)
      (if r.degree = 1 then (r.coefficient : ℝ) • v else 0) 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).pow r.degree).const_mul (r.coefficient : ℝ)).mul hP
  have hn : r.degree ≠ 0 := Nat.ne_of_gt hpositive
  by_cases h1 : r.degree = 1
  · simpa [h1, hP0] using h.smul_const v
  · have hs : r.degree - 1 ≠ 0 := by omega
    simpa [h1, hP0, zero_pow hn, zero_pow hs] using h.smul_const v

/-- Along a ray, only the two degree-one rows contribute at the origin. -/
theorem trial_hasDerivAt_zero {E V : Type*} [SMul ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s u : E → ℝ) (core : Family → ℕ → E → V) (profile : ℚ × ℚ → E → ℝ) (X : E)
    (hs : ∀ t : ℝ, s (t • X) = t ^ 2 * s X)
    (hu : ∀ t : ℝ, u (t • X) = t ^ 4 * u X)
    (hc : ∀ (f : Family) (p : ℕ) (t : ℝ),
      core f p (t • X) = t ^ (f.degree + p) • core f p X)
    (hp : ∀ w : Fin 2, ∃ d : ℝ, HasDerivAt (fun t : ℝ => profile (widths w) (t • X)) d 0)
    (hp0 : ∀ w : Fin 2, profile (widths w) ((0 : ℝ) • X) = 1) :
    HasDerivAt (fun t : ℝ => trial s u core profile (t • X))
      ((firstJetCoefficient : ℝ) • core .S 1 X) 0 := by
  let value (r : Row) := (r.coefficient : ℝ) • rowPolynomial s u core r X
  have hrow (r : Row) (hr : r ∈ rows) :
      HasDerivAt (fun t : ℝ =>
        ((r.coefficient : ℝ) * profile (widths r.width) (t • X)) • rowPolynomial s u core r (t • X))
        (if r.degree = 1 then value r else 0) 0 := by
    obtain ⟨hpos, hdegree, _⟩ := rows_valid.2 r hr
    obtain ⟨d, hd⟩ := hp r.width
    have he : (fun t : ℝ =>
        ((r.coefficient : ℝ) * profile (widths r.width) (t • X)) • rowPolynomial s u core r (t • X)) =
        fun t : ℝ => ((r.coefficient : ℝ) * t ^ r.degree * profile (widths r.width) (t • X)) •
          rowPolynomial s u core r X := by
      funext t
      rw [rowPolynomial_scale s u core r X t (hs t) (hu t) (hc r.family r.power t),
        ← hdegree, smul_smul, mul_right_comm]
    rw [he]
    exact row_hasDerivAt r hpos _ d hd (hp0 r.width) _
  have h := hasDerivAt_list_sum rows _ _ hrow
  have hd : (rows.map fun r => if r.degree = 1 then value r else 0).sum =
      (firstJetCoefficient : ℝ) • core .S 1 X := by
    rw [sum_first_jet, linear_rows]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, value,
      rowPolynomial, pow_zero, one_mul, one_smul]
    rw [← add_smul]
    norm_num [firstJetCoefficient]
  rw [hd] at h
  exact h

#print axioms trial_hasDerivAt_zero
end
end FCP.BFSSFixed52
