import BFSSFixed52OrientationSum
import BFSSFixed52MomentChecker

/-! FIXED52 O9 step 3 (owner option B): from table triples to exact orientation integrals.

`kindRF a b c κ t` (computable) turns a triple `t = (α, β, γ')` over `ℚ[e₁, e₂, e₃]` and a
contraction kind `κ` into orientation terms. With `K(z) = pairMatrix a b c z`, `u = z.1`,
`v = z.2`, `M = evalTr K(z)⁻¹ t = α I + β K⁻¹ + γ' K⁻²` and the contractions

* `scalar`: `α` at `(tr, e₂, det) K⁻¹`;  `trace`: `tr M`;
* `uu`: `uᵀ M u`;  `vv`: `vᵀ M v`;  `uvt`: `(u·v) vᵀ M u`,

`kind_pointwise` states that the contraction times `π^(27/2) / det K(z)^(9/2)` is the sum of
`termFun` over `kindRF`, and `kind_integral` integrates it:
`∫ contraction · π^(27/2)/det^(9/2) = gaussianCommonScale b · rfValue (kindRF κ t)`,
provided every term has `r ≤ 3 + L` (a decidable check, `rfOK`). -/

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52OrientationBridge

open MeasureTheory Matrix
open scoped Matrix
open FCP.BFSSFixed52SphereLaw FCP.BFSSFixed52GaussianVolume FCP.BFSSFixed52OrientationMoment
open FCP.BFSSFixed52ScalarMargin FCP.BFSSFixed52WeightedMoments FCP.BFSSFixed52HaffPowerSum
open FCP.BFSSFixed52PairInverse FCP.BFSSFixed52OrientationSum FCP.BFSSFixed52MomentChecker

/-! ### Computable part -/

/-- `e₁^x e₂^y e₃^w` at `K⁻¹` is `k₁^y (c₀ + c₁ t²)^x / (γΔ)^(x+y+w)`; expand binomially. -/
def cpToRF (a b c : ℚ) (P : CP) : RF :=
  let γ := (a + c) / 2
  let h := (a - b) / 2
  let k := (c - b) / 2
  let c0 := (γ - h) * (γ - k) + γ * (2 * γ - h - k)
  let c1 := -(h * k)
  let k1 := 3 * γ - h - k
  P.flatMap fun T => (List.range (T.1.1 + 1)).map fun r =>
    (T.2 * k1 ^ T.1.2.1 * ((T.1.1.choose r : ℕ) : ℚ) * c0 ^ (T.1.1 - r) * c1 ^ r, r,
      T.1.1 + T.1.2.1 + T.1.2.2, T.1.1 + T.1.2.1 + T.1.2.2)

/-- Multiply by a numerator `Σ n.1 t^(2 n.2)` over `Δ^dp`. -/
def mulNum (R : RF) (N : List (ℚ × ℕ)) (dp : ℕ) : RF :=
  R.flatMap fun T => N.map fun n => (T.1 * n.1, T.2.1 + n.2, T.2.2.1 + dp, T.2.2.2)

inductive Kind
  | scalar | trace | uu | vv | uvt
  deriving DecidableEq

/-- Numerators of the contracted basis `I, K⁻¹, K⁻²` (see `uu1`, `uu2`, `vv1`, ...). -/
def numer (a b c : ℚ) : Kind → ℕ → List (ℚ × ℕ)
  | .uu, 0 => [(1, 0)]
  | .uu, 1 => [((a + c) / 2 - (c - b) / 2, 0), ((c - b) / 2, 1)]
  | .uu, _ => [(((a + c) / 2 - (c - b) / 2) ^ 2, 0), ((c - b) / 2 * (2 * ((a + c) / 2) - (c - b) / 2), 1)]
  | .vv, 0 => [(1, 0)]
  | .vv, 1 => [((a + c) / 2 - (a - b) / 2, 0), ((a - b) / 2, 1)]
  | .vv, _ => [(((a + c) / 2 - (a - b) / 2) ^ 2, 0), ((a - b) / 2 * (2 * ((a + c) / 2) - (a - b) / 2), 1)]
  | .uvt, 0 => [(1, 1)]
  | .uvt, 1 => [((a + c) / 2, 1)]
  | .uvt, _ => [(((a + c) / 2) ^ 2 - (a - b) / 2 * ((c - b) / 2), 1), ((a - b) / 2 * ((c - b) / 2), 2)]
  | _, _ => []

def kindRF (a b c : ℚ) : Kind → Tr → RF
  | .scalar, t => cpToRF a b c t.1
  | .trace, t => cpToRF a b c (trTr t)
  | κ, t => mulNum (cpToRF a b c t.1) (numer a b c κ 0) 0 ++
      mulNum (cpToRF a b c t.2.1) (numer a b c κ 1) 1 ++
        mulNum (cpToRF a b c t.2.2) (numer a b c κ 2) 2

/-- The orientation-integral hypothesis `r ≤ 3 + L`, decidably. -/
def rfOK (R : RF) : Bool := R.all fun T => T.2.1 ≤ 3 + T.2.2.1

theorem rfOK_spec {R : RF} (h : rfOK R = true) : ∀ T ∈ R, T.2.1 ≤ 3 + T.2.2.1 := by
  intro T hT
  have := List.all_eq_true.mp h T hT
  simpa using this

/-! ### Real side -/

noncomputable section

variable (a b c : ℚ)

/-- Real width parameters, as in `termFun`. -/
def gR : ℝ := ((a : ℝ) + (c : ℝ)) / 2
def hR : ℝ := ((a : ℝ) - (b : ℝ)) / 2
def kR : ℝ := ((c : ℝ) - (b : ℝ)) / 2
def dltR (t : ℝ) : ℝ := (gR a c - hR a b) * (gR a c - kR b c) - hR a b * kR b c * t ^ 2

/-- `c t^(2r) / (Δ^L γ^q)`. -/
def rawTerm (T : ℚ × ℕ × ℕ × ℕ) (t : ℝ) : ℝ :=
  (T.1 : ℝ) * t ^ (2 * T.2.1) / (dltR a b c t ^ T.2.2.1 * gR a c ^ T.2.2.2)

def rawRF (R : RF) (t : ℝ) : ℝ := (R.map fun T => rawTerm a b c T t).sum

/-- The Gaussian factor `π^(27/2) / (γΔ)^(9/2)`. -/
def gaussF (t : ℝ) : ℝ :=
  Real.pi ^ 13 * Real.sqrt Real.pi / (gR a c ^ 4 * Real.sqrt (gR a c)) /
    (dltR a b c t ^ 4 * Real.sqrt (dltR a b c t))

variable {a b c}

theorem termFun_eq (T : ℚ × ℕ × ℕ × ℕ) (t : ℝ) :
    termFun a b c T t = gaussF a b c t * rawTerm a b c T t := by
  have h : termFun a b c T t = (T.1 : ℝ) * ((Real.pi ^ 13 * Real.sqrt Real.pi /
      (gR a c ^ 4 * Real.sqrt (gR a c))) * (t ^ (2 * T.2.1) / (dltR a b c t ^ (4 + T.2.2.1) *
        Real.sqrt (dltR a b c t))) / gR a c ^ T.2.2.2) := rfl
  rw [h]
  unfold gaussF rawTerm
  generalize gR a c = G
  generalize dltR a b c t = D
  rw [pow_add]
  ring

theorem rf_eq (R : RF) (t : ℝ) :
    (R.map fun T => termFun a b c T t).sum = gaussF a b c t * rawRF a b c R t := by
  unfold rawRF
  induction R with
  | nil => simp
  | cons T R ih => simp only [List.map_cons, List.sum_cons, ih, termFun_eq T t, mul_add]

theorem rawRF_append (R S : RF) (t : ℝ) :
    rawRF a b c (R ++ S) t = rawRF a b c R t + rawRF a b c S t := by
  simp [rawRF]

theorem rawTerm_mul (T : ℚ × ℕ × ℕ × ℕ) (n : ℚ × ℕ) (dp : ℕ) (t : ℝ)
    (hd : dltR a b c t ≠ 0) :
    rawTerm a b c (T.1 * n.1, T.2.1 + n.2, T.2.2.1 + dp, T.2.2.2) t =
      rawTerm a b c T t * ((n.1 : ℝ) * t ^ (2 * n.2)) / dltR a b c t ^ dp := by
  unfold rawTerm
  push_cast
  rw [mul_add, pow_add, pow_add]
  by_cases hg : gR a c ^ T.2.2.2 = 0
  · simp [hg]
  · field_simp

theorem rawRF_mulNum (R : RF) (N : List (ℚ × ℕ)) (dp : ℕ) (t : ℝ) (hd : dltR a b c t ≠ 0) :
    rawRF a b c (mulNum R N dp) t =
      rawRF a b c R t * (N.map fun n => (n.1 : ℝ) * t ^ (2 * n.2)).sum / dltR a b c t ^ dp := by
  unfold rawRF mulNum
  induction R with
  | nil => simp
  | cons T R ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons, List.map_map]
    rw [add_mul, add_div]
    congr 1
    have hN : ∀ N : List (ℚ × ℕ), (N.map ((fun T' => rawTerm a b c T' t) ∘
        fun n => (T.1 * n.1, T.2.1 + n.2, T.2.2.1 + dp, T.2.2.2))).sum =
        rawTerm a b c T t * (N.map fun n => (n.1 : ℝ) * t ^ (2 * n.2)).sum /
          dltR a b c t ^ dp := by
      intro N
      induction N with
      | nil => simp
      | cons n N ihN =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, ihN,
          rawTerm_mul T n dp t hd]
        ring
    exact hN N

theorem list_range_sum (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- Real values of the inverse invariants at `t`. -/
def xT (t : ℝ) : ℝ × ℝ × ℝ :=
  let γ := gR a c
  let h := hR a b
  let k := kR b c
  ((dltR a b c t + γ * (2 * γ - h - k)) / (γ * dltR a b c t), (3 * γ - h - k) / (γ * dltR a b c t),
    1 / (γ * dltR a b c t))

theorem rawRF_cpToRF (P : CP) (t : ℝ) :
    rawRF a b c (cpToRF a b c P) t = evalCP (xT (a := a) (b := b) (c := c) t) P := by
  induction P with
  | nil => simp [rawRF, cpToRF, evalCP]
  | cons T P ih =>
    have hP : rawRF a b c (cpToRF a b c (T :: P)) t =
        rawRF a b c ((List.range (T.1.1 + 1)).map fun r =>
          (T.2 * (3 * ((a + c) / 2) - (a - b) / 2 - (c - b) / 2) ^ T.1.2.1 *
            ((T.1.1.choose r : ℕ) : ℚ) *
            (((a + c) / 2 - (a - b) / 2) * ((a + c) / 2 - (c - b) / 2) +
              (a + c) / 2 * (2 * ((a + c) / 2) - (a - b) / 2 - (c - b) / 2)) ^ (T.1.1 - r) *
            (-((a - b) / 2 * ((c - b) / 2))) ^ r, r,
            T.1.1 + T.1.2.1 + T.1.2.2, T.1.1 + T.1.2.1 + T.1.2.2)) t +
          rawRF a b c (cpToRF a b c P) t := by
      simp only [cpToRF, List.flatMap_cons, rawRF, List.map_append, List.sum_append]
    rw [hP, ih]
    simp only [evalCP]
    congr 1
    unfold rawRF
    rw [List.map_map, list_range_sum]
    simp only [Function.comp_apply, rawTerm, xT]
    rw [← Finset.sum_div]
    have hsum : ∑ x ∈ Finset.range (T.1.1 + 1),
        ((T.2 * (3 * ((a + c) / 2) - (a - b) / 2 - (c - b) / 2) ^ T.1.2.1 *
            ((T.1.1.choose x : ℕ) : ℚ) *
            (((a + c) / 2 - (a - b) / 2) * ((a + c) / 2 - (c - b) / 2) +
              (a + c) / 2 * (2 * ((a + c) / 2) - (a - b) / 2 - (c - b) / 2)) ^ (T.1.1 - x) *
            (-((a - b) / 2 * ((c - b) / 2))) ^ x : ℚ) : ℝ) * t ^ (2 * x) =
        (T.2 : ℝ) * (3 * gR a c - hR a b - kR b c) ^ T.1.2.1 *
          (dltR a b c t + gR a c * (2 * gR a c - hR a b - kR b c)) ^ T.1.1 := by
      have hb : dltR a b c t + gR a c * (2 * gR a c - hR a b - kR b c) =
          t ^ 2 * (-(hR a b * kR b c)) +
            ((gR a c - hR a b) * (gR a c - kR b c) + gR a c * (2 * gR a c - hR a b - kR b c)) := by
        unfold dltR
        ring
      rw [hb, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_pow, ← pow_mul]
      simp only [gR, hR, kR]
      push_cast
      ring
    rw [hsum]
    generalize hD : dltR a b c t = D
    generalize hG : gR a c = G
    simp only [div_pow, one_div, inv_pow]
    rw [show T.1.1 + T.1.2.1 + T.1.2.2 = T.1.1 + (T.1.2.1 + T.1.2.2) by ring, pow_add, pow_add,
      pow_add, pow_add, mul_pow, mul_pow, mul_pow]
    ring

/-- The pair matrix at `z` and its parameters. -/
theorem pair_delta (z : Pair) :
    delta (gR a c) (hR a b) (kR b c) (z.1.val.ofLp ⬝ᵥ z.2.val.ofLp) = dltR a b c (dot z.1 z.2) := by
  rw [axis_dot]
  rfl

theorem pair_eq (z : Pair) :
    pairMatrix a b c z = pm (gR a c) (hR a b) (kR b c) z.1.val.ofLp z.2.val.ofLp := rfl

theorem xA_pair {z : Pair} (hg : gR a c ≠ 0) (hd : dltR a b c (dot z.1 z.2) ≠ 0) :
    xA (pairMatrix a b c z)⁻¹ = xT (a := a) (b := b) (c := c) (dot z.1 z.2) := by
  have hu := axis_unit z.1
  have hv := axis_unit z.2
  have hdet : (pairMatrix a b c z).det = gR a c * dltR a b c (dot z.1 z.2) := by
    rw [pair_eq, pm_det _ _ _ hu hv, pair_delta]
  have hne : (pairMatrix a b c z).det ≠ 0 := by rw [hdet]; exact mul_ne_zero hg hd
  have htr : (pairMatrix a b c z).trace = 3 * gR a c - hR a b - kR b c := by
    rw [pair_eq, pm_trace _ _ _ hu hv]
  have he2 : e2 (pairMatrix a b c z) =
      gR a c * (2 * gR a c - hR a b - kR b c) + dltR a b c (dot z.1 z.2) := by
    rw [pair_eq, pm_e2 _ _ _ hu hv, pair_delta]
  simp only [xA, xT, inv_trace _ hne, inv_e2 _ hne, inv_det, hdet, htr, he2, one_div]
  refine Prod.ext ?_ (Prod.ext rfl rfl)
  simp only
  ring

/-- `π^(27/2) / det K(z)^(9/2)` is the factor `gaussF`. -/
theorem gauss_pair {z : Pair} (hg : 0 < gR a c) (hd : 0 < dltR a b c (dot z.1 z.2)) :
    (Real.sqrt Real.pi) ^ 27 / (Real.sqrt (pairMatrix a b c z).det) ^ 9 =
      gaussF a b c (dot z.1 z.2) := by
  have hu := axis_unit z.1
  have hv := axis_unit z.2
  have hdet : (pairMatrix a b c z).det = gR a c * dltR a b c (dot z.1 z.2) := by
    rw [pair_eq, pm_det _ _ _ hu hv, pair_delta]
  have hodd (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : Real.sqrt x ^ (2 * n + 1) = x ^ n * Real.sqrt x := by
    rw [pow_succ, pow_mul, Real.sq_sqrt hx]
  rw [hdet, Real.sqrt_mul hg.le, mul_pow, show (27 : ℕ) = 2 * 13 + 1 by norm_num,
    show (9 : ℕ) = 2 * 4 + 1 by norm_num, hodd _ Real.pi_pos.le, hodd _ hg.le, hodd _ hd.le]
  unfold gaussF
  generalize gR a c = G
  generalize dltR a b c (dot z.1 z.2) = D
  ring

/-- Contraction of `evalTr A t` by a kind. -/
def contractVal (κ : Kind) (z : Pair) (A : Mat) (t : Tr) : ℝ :=
  match κ with
  | .scalar => evalCP (xA A) t.1
  | .trace => (evalTr A t).trace
  | .uu => z.1.val.ofLp ⬝ᵥ (evalTr A t *ᵥ z.1.val.ofLp)
  | .vv => z.2.val.ofLp ⬝ᵥ (evalTr A t *ᵥ z.2.val.ofLp)
  | .uvt => (z.1.val.ofLp ⬝ᵥ z.2.val.ofLp) * (z.2.val.ofLp ⬝ᵥ (evalTr A t *ᵥ z.1.val.ofLp))

theorem evalTr_contract (A : Mat) (t : Tr) (x y : Color → ℝ) :
    x ⬝ᵥ (evalTr A t *ᵥ y) = evalCP (xA A) t.1 * (x ⬝ᵥ y) +
      evalCP (xA A) t.2.1 * (x ⬝ᵥ (A *ᵥ y)) + evalCP (xA A) t.2.2 * (x ⬝ᵥ ((A * A) *ᵥ y)) := by
  simp only [evalTr, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, sq]

theorem numer_sum (κ : Kind) (j : ℕ) (t : ℝ) :
    ((numer a b c κ j).map fun n => (n.1 : ℝ) * t ^ (2 * n.2)).sum =
      match κ, j with
      | .uu, 0 => 1
      | .uu, 1 => (gR a c - kR b c) + kR b c * t ^ 2
      | .uu, _ => (gR a c - kR b c) ^ 2 + kR b c * (2 * gR a c - kR b c) * t ^ 2
      | .vv, 0 => 1
      | .vv, 1 => (gR a c - hR a b) + hR a b * t ^ 2
      | .vv, _ => (gR a c - hR a b) ^ 2 + hR a b * (2 * gR a c - hR a b) * t ^ 2
      | .uvt, 0 => t ^ 2
      | .uvt, 1 => gR a c * t ^ 2
      | .uvt, _ => (gR a c ^ 2 - hR a b * kR b c) * t ^ 2 + hR a b * kR b c * t ^ 4
      | _, _ => 0 := by
  rcases κ with _ | _ | _ | _ | _ <;> rcases j with _ | _ | j <;>
    simp [numer, gR, hR, kR]

/-- Pointwise bridge: the contracted moment times the Gaussian factor is the term sum. -/
theorem kind_pointwise {a b c : ℚ} (hb : 0 < b) (hba : b ≤ a) (hbc : b ≤ c) (κ : Kind) (t : Tr)
    (z : Pair) :
    contractVal κ z (pairMatrix a b c z)⁻¹ t *
        ((Real.sqrt Real.pi) ^ 27 / (Real.sqrt (pairMatrix a b c z).det) ^ 9) =
      ((kindRF a b c κ t).map fun T => termFun a b c T (dot z.1 z.2)).sum := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hg : 0 < gR a c := by
    have : (b : ℝ) ≤ a := by exact_mod_cast hba
    have : (b : ℝ) ≤ c := by exact_mod_cast hbc
    unfold gR; linarith
  have hd : 0 < dltR a b c (dot z.1 z.2) := delta_pos hb hba hbc z
  have hu := axis_unit z.1
  have hv := axis_unit z.2
  rw [gauss_pair hg hd, rf_eq, mul_comm]
  congr 1
  have hx := xA_pair (z := z) hg.ne' hd.ne'
  have hdelta := pair_delta (a := a) (b := b) (c := c) z
  have hdn : delta (gR a c) (hR a b) (kR b c) (z.1.val.ofLp ⬝ᵥ z.2.val.ofLp) ≠ 0 := by
    rw [hdelta]; exact hd.ne'
  have hdot : z.1.val.ofLp ⬝ᵥ z.2.val.ofLp = dot z.1 z.2 := (axis_dot _ _).symm
  rcases κ with _ | _ | _ | _ | _
  · simp only [contractVal, kindRF, rawRF_cpToRF, hx]
  · simp only [contractVal, kindRF, rawRF_cpToRF, ← evalCP_trTr, hx]
  · simp only [contractVal, kindRF, rawRF_append, rawRF_mulNum _ _ _ _ hd.ne', rawRF_cpToRF,
      numer_sum, evalTr_contract, hu, hx]
    rw [show (pairMatrix a b c z) = pm (gR a c) (hR a b) (kR b c) z.1.val.ofLp z.2.val.ofLp
      from pair_eq z, uu1 hu hv hg.ne' hdn, uu2 hu hv hg.ne' hdn, hdelta, hdot]
    field_simp
  · simp only [contractVal, kindRF, rawRF_append, rawRF_mulNum _ _ _ _ hd.ne', rawRF_cpToRF,
      numer_sum, evalTr_contract, hv, hx]
    rw [show (pairMatrix a b c z) = pm (gR a c) (hR a b) (kR b c) z.1.val.ofLp z.2.val.ofLp
      from pair_eq z, vv1 hu hv hg.ne' hdn, vv2 hu hv hg.ne' hdn, hdelta, hdot]
    field_simp
  · have hvu1 : z.2.val.ofLp ⬝ᵥ ((pm (gR a c) (hR a b) (kR b c) z.1.val.ofLp z.2.val.ofLp)⁻¹ *ᵥ
        z.1.val.ofLp) = gR a c * dot z.1 z.2 / dltR a b c (dot z.1 z.2) := by
      rw [inv_u hu hv hg.ne' hdn, dotProduct_smul, dotProduct_add, dotProduct_smul,
        dotProduct_smul, hv, dotProduct_comm z.2.val.ofLp z.1.val.ofLp, hdelta, hdot]
      simp only [smul_eq_mul]
      field_simp
      ring
    simp only [contractVal, kindRF, rawRF_append, rawRF_mulNum _ _ _ _ hd.ne', rawRF_cpToRF,
      numer_sum, evalTr_contract, hx]
    rw [show (pairMatrix a b c z) = pm (gR a c) (hR a b) (kR b c) z.1.val.ofLp z.2.val.ofLp
      from pair_eq z, hvu1, uv2 hu hv hg.ne' hdn, hdelta, dotProduct_comm z.2.val.ofLp, hdot]
    field_simp

/-- The exact orientation integral of a contracted table triple. -/
theorem kind_integral {a b c : ℚ} (hb : 0 < b) (hba : b ≤ a) (hbc : b ≤ c) (κ : Kind) (t : Tr)
    (hok : rfOK (kindRF a b c κ t) = true) :
    (∫ z, contractVal κ z (pairMatrix a b c z)⁻¹ t *
        ((Real.sqrt Real.pi) ^ 27 / (Real.sqrt (pairMatrix a b c z).det) ^ 9) ∂law.prod law) =
      gaussianCommonScale (b : ℝ) * (rfValue a b c (kindRF a b c κ t) : ℝ) := by
  simp_rw [kind_pointwise hb hba hbc κ t]
  exact rf_integral hb hba hbc _ (rfOK_spec hok)

#print axioms termFun_eq
#print axioms rawRF_cpToRF
#print axioms xA_pair
#print axioms gauss_pair
#print axioms kind_pointwise
#print axioms kind_integral

end

end FCP.BFSSFixed52OrientationBridge
