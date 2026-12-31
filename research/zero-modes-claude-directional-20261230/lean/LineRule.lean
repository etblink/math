import ConsumerNT
import Uniq
import MixedRecords

/-! LOCAL CANDIDATE, not qualified. Derivatives along the three diagonal directions.

`dP P (sp j, j)` at a diagonal point is the ordinary derivative in the `j`th entry (`line`). `Dm e`: `σ₀ ∂₀` of `s^a u^b v^c` as a list with
powers of `t = σ₀²`. `cor_mon`: a core is a homogeneous polynomial in `σ`; `line_mon`: so is its derivative; `cubic`: the derivative of a cubic
from three values. **`nu_swap`**: `σ₀∂₀ Re⟪P, Q⟫` splits into the two one-sided pairings. -/

set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace FCP.LineRule
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ReducedTrial FCP.FieldPackage FCP.LiteralGenerators
open FCP.DiagonalForm FCP.QuarticForm FCP.InvariantPowers FCP.SeedMoments FCP.SectionParity FCP.CoreShape FCP.MatField FCP.PairCov FCP.HigherMoments FCP.PureRecords FCP.BFSSFixed52ChargeIBP
open FCP.TriangleGauge (sp)

/-! ### Lines -/
/-- The diagonal point as a configuration. -/
def Lp (σ : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 9 × Fin 3) := WithLp.toLp 2 (lit σ)

section Generic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
theorem line_pt (σ : Fin 3 → ℝ) (j : Fin 3) (z : ℝ) : Lp (Function.update σ j z) = Lp σ + (z - σ j) • ed (sp j, j) := by
  ext ⟨i, a⟩
  have inj : ∀ a b : Fin 3, sp a = sp b → a = b := by decide
  unfold Lp ed lit
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, Prod.mk.injEq]
  by_cases h : i = sp a
  · subst h
    by_cases ha : a = j
    · subst ha; simp
    · have : ¬ (sp a = sp j ∧ a = j) := fun h => ha h.2
      simp [ha, this]
  · have : ¬ (i = sp j ∧ a = j) := fun h' => h (h'.2 ▸ h'.1)
    simp [h, this]
/-- **Derivative along a diagonal direction.** -/
theorem line {P : EuclideanSpace ℝ (Fin 9 × Fin 3) → V} (hP : P.HasTemperateGrowth) (σ : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (fun z => P (Lp (Function.update σ j z))) (dP P (sp j, j) (Lp σ)) (σ j) := by
  have d : HasFDerivAt P (fderiv ℝ P (Lp σ)) (Lp σ) := (hP.1.differentiable (by simp)).differentiableAt.hasFDerivAt
  have l : HasDerivAt (fun z : ℝ => Lp σ + (z - σ j) • ed (sp j, j)) (ed (sp j, j)) (σ j) := by
    have := (((hasDerivAt_id (σ j)).sub_const (σ j)).smul_const (ed (sp j, j) : EuclideanSpace ℝ (Fin 9 × Fin 3))).const_add (Lp σ)
    simpa using this
  have e : Lp σ = Lp σ + (σ j - σ j) • ed (sp j, j) := by rw [sub_self, zero_smul, add_zero]
  rw [e] at d
  have h := d.comp_hasDerivAt (σ j) l
  simp only [line_pt]
  rw [← e] at h; exact h

theorem rp_deriv {f g : ℝ → V} {f' g' : V} {z : ℝ} (hf : HasDerivAt f f' z) (hg : HasDerivAt g g' z) : HasDerivAt (fun z => rp (f z) (g z)) (rp f' (g z) + rp (f z) g') z := by
  have a := (hf.inner ℂ hg)
  have b := (Complex.reCLM.hasFDerivAt (x := inner ℂ (f z) (g z))).comp_hasDerivAt z a
  have : Complex.reCLM (inner ℂ (f z) g' + inner ℂ f' (g z)) = rp f' (g z) + rp (f z) g' := by rw [map_add, add_comm]; rfl
  rw [this] at b; exact b

/-- Sum of the two one-sided pairings. -/
theorem nu_swap {P Q : EuclideanSpace ℝ (Fin 9 × Fin 3) → V} (hP : P.HasTemperateGrowth) (hQ : Q.HasTemperateGrowth) (σ : Fin 3 → ℝ) (j : Fin 3) {F : (Fin 3 → ℝ) → ℝ} {d : ℝ}
    (hF : ∀ σ, rp (P (Lp σ)) (Q (Lp σ)) = F σ) (hd : HasDerivAt (fun z => F (Function.update σ j z)) d (σ j)) :
    rp (P (Lp σ)) (dP Q (sp j, j) (Lp σ)) + rp (Q (Lp σ)) (dP P (sp j, j) (Lp σ)) = d := by
  have a := rp_deriv (line hP σ j) (line hQ σ j)
  simp only [hF, Function.update_eq_self] at a
  have := a.unique hd
  rw [← this, add_comm, ReducedTrial.rp_comm (Q (Lp σ))]

/-! ### Polynomials along a line -/
theorem line_mon {n : ℕ} {f : (Fin 3 → ℝ) → V} (hf : f ∈ VMon V (n + 1)) : ∃ g ∈ VMon V n, ∀ σ, HasDerivAt (fun z => f (Function.update σ 0 z)) (g σ) (σ 0) := by
  induction hf using Submodule.span_induction with
  | zero => exact ⟨0, Submodule.zero_mem _, fun σ => hasDerivAt_const _ _⟩
  | add a b _ _ ha hb => obtain ⟨g, h1, h2⟩ := ha; obtain ⟨g', h1', h2'⟩ := hb; exact ⟨g + g', Submodule.add_mem _ h1 h1', fun σ => (h2 σ).add (h2' σ)⟩
  | smul r a _ ha => obtain ⟨g, h1, h2⟩ := ha; exact ⟨r • g, Submodule.smul_mem _ _ h1, fun σ => (h2 σ).const_smul r⟩
  | mem a ha =>
    obtain ⟨⟨i, j, k⟩, w, ht, rfl⟩ := ha
    dsimp only at ht
    have u1 (σ : Fin 3 → ℝ) (z : ℝ) : (Function.update σ 0 z) 1 = σ 1 := Function.update_of_ne (by decide) _ _
    have u2 (σ : Fin 3 → ℝ) (z : ℝ) : (Function.update σ 0 z) 2 = σ 2 := Function.update_of_ne (by decide) _ _
    cases i with
    | zero =>
      refine ⟨0, Submodule.zero_mem _, fun σ => ?_⟩
      have : (fun z => mn (0, j, k) (Function.update σ 0 z) • w) = fun _ => mn (0, j, k) σ • w := by funext z; simp only [mn, u1, u2, pow_zero]
      rw [this]; exact hasDerivAt_const _ _
    | succ i =>
      refine ⟨fun σ => mn (i, j, k) σ • (((i + 1 : ℕ) : ℝ) • w), Submodule.subset_span ⟨(i, j, k), _, by dsimp only; omega, rfl⟩, fun σ => ?_⟩
      have d := ((((hasDerivAt_pow (i + 1) (σ 0)).mul_const (σ 1 ^ j)).mul_const (σ 2 ^ k)).smul_const w)
      have e : (fun z => mn (i + 1, j, k) (Function.update σ 0 z) • w) = fun z => (z ^ (i + 1) * σ 1 ^ j * σ 2 ^ k) • w := by funext z; simp only [mn, u1, u2, Function.update_self]
      rw [e]; convert d using 1
      dsimp only; rw [smul_smul]; congr 1; simp only [mn, Nat.add_sub_cancel]; push_cast; ring

/-- The unit vector. -/
def e1 (j : Fin 3) : Fin 3 → ℝ := fun a => if a = j then 1 else 0
theorem upd_add (σ : Fin 3 → ℝ) (j : Fin 3) (r : ℝ) : Function.update σ j (σ j + r) = fun a => σ a + r * e1 j a := by
  funext a; unfold e1
  by_cases h : a = j
  · subst h; simp
  · simp [h]
/-- **Derivative of a homogeneous cubic from three values.** -/
theorem cubic {f : (Fin 3 → ℝ) → V} (hf : f ∈ VMon V 3) (σ : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (fun z => f (Function.update σ j z)) ((1 / 2 : ℝ) • (f (Function.update σ j (σ j + 1)) - f (Function.update σ j (σ j + -1)) - (2 : ℝ) • f (e1 j))) (σ j) := by
  induction hf using Submodule.span_induction with
  | zero => simpa using hasDerivAt_const (σ j) (0 : V)
  | add a b _ _ ha hb => convert ha.add hb using 1; simp only [Pi.add_apply, smul_add, smul_sub]; abel
  | smul r a _ ha => convert ha.const_smul r using 1; simp only [Pi.smul_apply, smul_sub, smul_smul]; congr 1 <;> [congr 1; skip] <;> congr 1 <;> ring
  | mem a ha =>
    obtain ⟨⟨i, k, l⟩, w, ht, rfl⟩ := ha
    dsimp only at ht
    have p (n : ℕ) (hn : n ≤ 3) (s : ℝ) : HasDerivAt (fun z : ℝ => z ^ n) (((s + 1) ^ n - (s + -1) ^ n - 2 * (if n = 3 then 1 else 0)) / 2) s := by
      have d := hasDerivAt_pow n s
      convert d using 1
      interval_cases n <;> norm_num <;> ring
    have key (g : ℝ → ℝ) (d : ℝ) (hd : HasDerivAt g d (σ j)) (e : ∀ z, mn (i, k, l) (Function.update σ j z) = g z) (e' : (g (σ j + 1) - g (σ j + -1) - 2 * mn (i, k, l) (e1 j)) / 2 = d) :
        HasDerivAt (fun z => mn (i, k, l) (Function.update σ j z) • w) ((1 / 2 : ℝ) • (mn (i, k, l) (Function.update σ j (σ j + 1)) • w - mn (i, k, l) (Function.update σ j (σ j + -1)) • w - (2 : ℝ) • mn (i, k, l) (e1 j) • w)) (σ j) := by
      simp only [e]
      convert hd.smul_const w using 1
      rw [← e', ← sub_smul, smul_smul, ← sub_smul, smul_smul]; congr 1; ring
    have z0 (n : ℕ) : (0 : ℝ) ^ n = if n = 0 then 1 else 0 := by split_ifs with h; exacts [by rw [h, pow_zero], zero_pow h]
    fin_cases j
    · refine key (fun z => z ^ i * (σ 1 ^ k * σ 2 ^ l)) _ ((p i (by omega) (σ 0)).mul_const _) (fun z => by simp [mn, Function.update]; ring) ?_
      have : mn (i, k, l) (e1 0) = (if i = 3 then 1 else 0) * (σ 1 ^ k * σ 2 ^ l) := by
        by_cases h : i = 3
        · have : k = 0 ∧ l = 0 := by omega
          simp [mn, e1, h, this.1, this.2]
        · have : k ≠ 0 ∨ l ≠ 0 := by omega
          rcases this with h' | h' <;> simp [mn, e1, h, h', z0]
      simp only [Fin.zero_eta] at *; rw [this]; ring
    · refine key (fun z => z ^ k * (σ 0 ^ i * σ 2 ^ l)) _ ((p k (by omega) (σ 1)).mul_const _) (fun z => by simp [mn, Function.update]; ring) ?_
      have : mn (i, k, l) (e1 1) = (if k = 3 then 1 else 0) * (σ 0 ^ i * σ 2 ^ l) := by
        by_cases h : k = 3
        · have : i = 0 ∧ l = 0 := by omega
          simp [mn, e1, h, this.1, this.2]
        · have : i ≠ 0 ∨ l ≠ 0 := by omega
          rcases this with h' | h' <;> simp [mn, e1, h, h', z0]
      simp only [Fin.mk_one] at *; rw [this]; ring
    · refine key (fun z => z ^ l * (σ 0 ^ i * σ 1 ^ k)) _ ((p l (by omega) (σ 2)).mul_const _) (fun z => by simp [mn, Function.update]; ring) ?_
      have : mn (i, k, l) (e1 2) = (if l = 3 then 1 else 0) * (σ 0 ^ i * σ 1 ^ k) := by
        by_cases h : l = 3
        · have : i = 0 ∧ k = 0 := by omega
          simp [mn, e1, h, this.1, this.2]
        · have : i ≠ 0 ∨ k ≠ 0 := by omega
          rcases this with h' | h' <;> simp [mn, e1, h, h', z0]
      simp only [Fin.reduceFinMk] at *; rw [this]; ring
end Generic

/-! ### The scalars along a line -/
/-- Value of a list at a diagonal point, first entry. -/
def val (R : List MRow) (σ : Fin 3 → ℝ) : ℝ := (R.map fun r => (r.2.2 : ℝ) * sm r.1 (lit σ) * (σ 0 ^ 2) ^ r.2.1).sum
theorem val_mat (R : List MRow) (σ : Fin 3 → ℝ) : mat R (lit σ) 0 0 = val R σ := mat_lit R σ 0
/-- `σ₀ ∂₀ (s^a u^b v^c)`. -/
def Dm (e : Ix) : List MRow := [((e.1 - 1, e.2.1, e.2.2), 1, 2 * e.1), ((e.1 + 1, e.2.1 - 1, e.2.2), 1, 2 * e.2.1), ((e.1, e.2.1 - 1, e.2.2), 2, -2 * e.2.1), (e, 0, 2 * e.2.2)]
theorem sm_deriv (e : Ix) (σ : Fin 3 → ℝ) : ∃ d, HasDerivAt (fun z => sm e (lit (Function.update σ 0 z))) d (σ 0) ∧ σ 0 * d = val (Dm e) σ := by
  obtain ⟨a, b, c⟩ := e
  have u1 (z : ℝ) : (Function.update σ 0 z) 1 = σ 1 := Function.update_of_ne (by decide) _ _
  have u2 (z : ℝ) : (Function.update σ 0 z) 2 = σ 2 := Function.update_of_ne (by decide) _ _
  simp only [sm_lit, Function.update_self, u1, u2]
  have h0 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * σ 0) (σ 0) := by simpa using hasDerivAt_pow 2 (σ 0)
  have h1 := ((h0.add_const (σ 1 ^ 2)).add_const (σ 2 ^ 2)).fun_pow a
  have h2 := (((h0.mul_const (σ 1 ^ 2)).add (h0.mul_const (σ 2 ^ 2))).add_const (σ 1 ^ 2 * σ 2 ^ 2)).fun_pow b
  have h3 := ((h0.mul_const (σ 1 ^ 2)).mul_const (σ 2 ^ 2)).fun_pow c
  refine ⟨_, (h1.mul h2).mul h3, ?_⟩
  unfold val Dm; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sm_lit, Pi.add_apply, Pi.mul_apply]
  push_cast
  cases a <;> cases b <;> cases c <;> simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, zero_add, pow_zero, mul_one, one_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] <;> ring

/-- The polynomial of the inner products, on a diagonal point. -/
theorem ev_lit (L : Poly) (σ : Fin 3 → ℝ) : ev L (Lp σ) = (L.map fun r => (r.2 : ℝ) * sm r.1 (lit σ)).sum := by
  unfold ev; refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  rw [← FCP.ConsumerNT.sm_eq]; rfl
/-- `σ₀ ∂₀` of a polynomial. -/
def Dp (L : Poly) : List MRow := L.flatMap fun r => (Dm r.1).map fun d => (d.1, d.2.1, r.2 * d.2.2)
theorem val_append (R S : List MRow) (σ) : val (R ++ S) σ = val R σ + val S σ := by unfold val; rw [List.map_append, List.sum_append]
theorem val_nil (σ) : val [] σ = 0 := rfl
theorem val_scale (q : ℚ) (R : List MRow) (σ) : val (R.map fun d => (d.1, d.2.1, q * d.2.2)) σ = q * val R σ := by
  unfold val; rw [List.map_map, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_congr_left fun r _ => by dsimp only [Function.comp_apply]; push_cast; ring)
theorem val_flat {α : Type*} (A : List α) (f : α → List MRow) (σ) : val (A.flatMap f) σ = (A.map fun a => val (f a) σ).sum := by
  induction A with
  | nil => rfl
  | cons a A ih => rw [List.flatMap_cons, val_append, ih, List.map_cons, List.sum_cons]
theorem ev_deriv (L : Poly) (σ : Fin 3 → ℝ) : ∃ d, HasDerivAt (fun z => ev L (Lp (Function.update σ 0 z))) d (σ 0) ∧ σ 0 * d = val (Dp L) σ := by
  simp only [ev_lit]
  induction L with
  | nil => exact ⟨0, hasDerivAt_const _ _, by rw [mul_zero]; rfl⟩
  | cons r L ih =>
    obtain ⟨d, h1, h2⟩ := ih
    obtain ⟨d', h1', h2'⟩ := sm_deriv r.1 σ
    refine ⟨r.2 * d' + d, by simp only [List.map_cons, List.sum_cons]; exact (h1'.const_mul _).add h1, ?_⟩
    have : Dp (r :: L) = (Dm r.1).map (fun d => (d.1, d.2.1, r.2 * d.2.2)) ++ Dp L := by unfold Dp; rw [List.flatMap_cons]
    rw [this, val_append, val_scale, ← h2, ← h2']; ring

#print axioms line
#print axioms cubic
#print axioms ev_deriv
end
end FCP.LineRule
