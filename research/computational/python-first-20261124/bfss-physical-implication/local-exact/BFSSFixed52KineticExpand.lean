import BFSSFixed52KindFamily

/-! FIXED52 kinetic bridge, part 5 (owner option B): the derivative of the 52-row trial and the
pointwise expansion of `½ Σ_d ‖∂_d ψ‖²` into ordered section pairs.

For differentiable row polynomials `V_ρ` (any `s`, `u`, cores):

* `trial_hasFDerivAt`, `trial_fderiv_apply`: `∂_v ψ = Σ_ρ c_ρ (F_ρ ∂_v V_ρ + (∂_v F_ρ) V_ρ)`;
* `kinetic_expand`: `½ Σ_d ‖∂_d ψ‖² = Σ_{(l,r)} ½ (T₁ + T₂ + T₃ + T₄)` with
  `T₁ = (Σ_d ∂_d F_l ∂_d F_r) · rowPair l r` (profile gradients),
  `T₂ = Σ_d ∂_d F_l · F_r · nuA l r d`, `nuA l r d = Σ c c' ⟨V_ρ, ∂_d V_ρ'⟩`,
  `T₃ = Σ_d F_l · ∂_d F_r · nuB l r d`, `nuB l r d = Σ c c' ⟨∂_d V_ρ, V_ρ'⟩`,
  `T₄ = F_l F_r · tauR l r`, `tauR l r = Σ_d Σ c c' ⟨∂_d V_ρ, ∂_d V_ρ'⟩`.

Local Lean replay only; not CI-qualified. -/

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52KineticExpand

noncomputable section

open MeasureTheory
open FCP.BFSSFixed52SphereLaw FCP.BFSSFixed52GaussianVolume
open FCP.BFSSFixed52TrialAssembly FCP.BFSSFixed52TrialContribs FCP.BFSSFixed52NativeProfileBinding
open FCP.BFSSFixed52MassBridge FCP.BFSSFixed52ProfileGradient

local notation "Fermion2" => OAI.BFSSQuantum.Fermion 2

/-! ### Finite-sum algebra -/

theorem list_finset_comm {ι κ : Type*} [Fintype κ] (L : List ι) (f : ι → κ → ℝ) :
    (L.map fun i => ∑ d : κ, f i d).sum = ∑ d : κ, (L.map fun i => f i d).sum := by
  induction L with
  | nil => simp
  | cons i L ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

theorem sum_mul_right' {ι : Type*} (L : List ι) (a : ℝ) (f : ι → ℝ) :
    (L.map fun i => f i * a).sum = (L.map f).sum * a := by
  induction L with
  | nil => simp
  | cons i L ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

theorem sum_add4 {ι : Type*} (L : List ι) (f g h k : ι → ℝ) :
    (L.map fun i => f i + g i + h i + k i).sum =
      (L.map f).sum + (L.map g).sum + (L.map h).sum + (L.map k).sum := by
  induction L with
  | nil => simp
  | cons i L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Regrouping a double row sum by ordered section pairs. -/
theorem pair_group (Φ : NRow → NRow → ℝ) :
    (FCP.BFSSFixed52.rows.map fun ρ => (FCP.BFSSFixed52.rows.map fun ρ' => Φ ρ ρ').sum).sum =
      (pairs.map fun lr => ((rowsAt lr.1).map fun ρ => ((rowsAt lr.2).map fun ρ' => Φ ρ ρ').sum).sum).sum := by
  have hcov : ∀ ρ ∈ FCP.BFSSFixed52.rows, secOf ρ ∈ sections := fun ρ hρ => by
    simpa using List.all_eq_true.mp rows_cover ρ hρ
  rw [group_sum _ secOf _ sections_nodup hcov]
  have step (l : Sec) :
      ((rowsAt l).map fun ρ => (FCP.BFSSFixed52.rows.map fun ρ' => Φ ρ ρ').sum).sum =
        (sections.map fun r => ((rowsAt l).map fun ρ => ((rowsAt r).map fun ρ' => Φ ρ ρ').sum).sum).sum := by
    have h1 : ∀ ρ ∈ rowsAt l, (FCP.BFSSFixed52.rows.map fun ρ' => Φ ρ ρ').sum =
        (sections.map fun r => ((rowsAt r).map fun ρ' => Φ ρ ρ').sum).sum := fun ρ _ =>
      group_sum _ secOf _ sections_nodup hcov
    rw [List.map_congr_left h1, sum_comm]
  refine (congrArg List.sum (List.map_congr_left fun l _ => step l)).trans ?_
  rw [pairs, sum_flatMap]
  simp only [List.map_map, Function.comp_def]

/-! ### Derivative of the trial -/

theorem hasFDerivAt_list_sum {ι : Type*} (L : List ι) (f : ι → Boson → Fermion2)
    (f' : ι → Boson →L[ℝ] Fermion2) (x : Boson) (h : ∀ i ∈ L, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y => (L.map fun i => f i y).sum) (L.map f').sum x := by
  induction L with
  | nil => simpa using hasFDerivAt_const (0 : Fermion2) x
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem prof_hasFDerivAt (w : ℚ × ℚ) (x : Boson) :
    HasFDerivAt (FCP.BFSSFixed52.gaussianProfile w) (averagedD w.1 w.2 x) x := by
  have h : FCP.BFSSFixed52.gaussianProfile w = averaged w.1 w.2 :=
    funext fun X => gaussianProfile_eq w.1 w.2 X
  rw [h]
  exact averaged_hasFDerivAt _ _ x

variable (s u : Boson → ℝ) (core : FCP.BFSSFixed52.Family → ℕ → Boson → Fermion2)

/-- Row polynomial. -/
abbrev V (ρ : NRow) : Boson → Fermion2 := FCP.BFSSFixed52.rowPolynomial s u core ρ

/-- Basis directions. -/
def ed (d : Index) : Boson := EuclideanSpace.single d 1

/-- Row profile and its derivative. -/
abbrev Fr (ρ : NRow) : Boson → ℝ := FCP.BFSSFixed52.gaussianProfile (FCP.BFSSFixed52.widths ρ.width)

def DFr (ρ : NRow) (x : Boson) : Boson →L[ℝ] ℝ :=
  averagedD (FCP.BFSSFixed52.widths ρ.width).1 (FCP.BFSSFixed52.widths ρ.width).2 x

/-- The trial's derivative. -/
def Dψ (x : Boson) : Boson →L[ℝ] Fermion2 :=
  (FCP.BFSSFixed52.rows.map fun ρ => (((ρ.coefficient : ℝ) * Fr ρ x) • fderiv ℝ (V s u core ρ) x +
    ((ρ.coefficient : ℝ) • DFr ρ x).smulRight (V s u core ρ x))).sum

theorem trial_hasFDerivAt (hdiff : ∀ ρ : NRow, Differentiable ℝ (V s u core ρ)) (x : Boson) :
    HasFDerivAt (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile) (Dψ s u core x) x := by
  refine hasFDerivAt_list_sum FCP.BFSSFixed52.rows
    (fun ρ y => ((ρ.coefficient : ℝ) * Fr ρ y) • V s u core ρ y) _ x fun ρ _ => ?_
  exact ((prof_hasFDerivAt _ x).const_mul (ρ.coefficient : ℝ)).smul ((hdiff ρ) x).hasFDerivAt

/-- The per-row derivative vector. -/
def W (ρ : NRow) (x v : Boson) : Fermion2 :=
  ((ρ.coefficient : ℝ) * Fr ρ x) • fderiv ℝ (V s u core ρ) x v +
    ((ρ.coefficient : ℝ) * DFr ρ x v) • V s u core ρ x

theorem trial_fderiv_apply (hdiff : ∀ ρ : NRow, Differentiable ℝ (V s u core ρ)) (x v : Boson) :
    fderiv ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile) x v =
      (FCP.BFSSFixed52.rows.map fun ρ => W s u core ρ x v).sum := by
  rw [(trial_hasFDerivAt s u core hdiff x).fderiv, Dψ]
  induction FCP.BFSSFixed52.rows with
  | nil => rfl
  | cons ρ L ih =>
    simp only [List.map_cons, List.sum_cons, add_apply, ih]
    simp only [W, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]

/-! ### Pair quantities -/

def dprof (l : Sec) (x : Boson) (d : Index) : ℝ := averagedD (wd l.1).1 (wd l.1).2 x (ed d)

def dV (ρ : NRow) (x : Boson) (d : Index) : Fermion2 := fderiv ℝ (V s u core ρ) x (ed d)

def nuA (l r : Sec) (x : Boson) (d : Index) : ℝ :=
  ((rowsAt l).map fun ρ => ((rowsAt r).map fun ρ' => (ρ.coefficient : ℝ) * ρ'.coefficient *
    inner ℝ (V s u core ρ x) (dV s u core ρ' x d)).sum).sum

def nuB (l r : Sec) (x : Boson) (d : Index) : ℝ :=
  ((rowsAt l).map fun ρ => ((rowsAt r).map fun ρ' => (ρ.coefficient : ℝ) * ρ'.coefficient *
    inner ℝ (dV s u core ρ x d) (V s u core ρ' x)).sum).sum

def tauR (l r : Sec) (x : Boson) : ℝ :=
  ((rowsAt l).map fun ρ => ((rowsAt r).map fun ρ' => ∑ d : Index, (ρ.coefficient : ℝ) * ρ'.coefficient *
    inner ℝ (dV s u core ρ x d) (dV s u core ρ' x d)).sum).sum

/-- The four kinetic terms of an ordered section pair. -/
def kinPair (l r : Sec) (x : Boson) : ℝ :=
  (∑ d : Index, dprof l x d * dprof r x d) * rowPair s u core l r x +
    ∑ d : Index, dprof l x d * prof r x * nuA s u core l r x d +
    ∑ d : Index, prof l x * dprof r x d * nuB s u core l r x d +
    prof l x * prof r x * tauR s u core l r x

theorem DFr_of_mem {l : Sec} {ρ : NRow} (h : ρ ∈ rowsAt l) (x v : Boson) :
    DFr ρ x v = averagedD (wd l.1).1 (wd l.1).2 x v := by
  simp only [DFr, width_of_mem h]

theorem Fr_of_mem {l : Sec} {ρ : NRow} (h : ρ ∈ rowsAt l) (x : Boson) : Fr ρ x = prof l x := by
  simp only [Fr, prof, width_of_mem h]

theorem inner_W {l r : Sec} {ρ ρ' : NRow} (hρ : ρ ∈ rowsAt l) (hρ' : ρ' ∈ rowsAt r) (x : Boson)
    (d : Index) :
    inner ℝ (W s u core ρ x (ed d)) (W s u core ρ' x (ed d)) =
      dprof l x d * dprof r x d * ((ρ.coefficient : ℝ) * ρ'.coefficient *
          inner ℝ (V s u core ρ x) (V s u core ρ' x)) +
        dprof l x d * prof r x * ((ρ.coefficient : ℝ) * ρ'.coefficient *
          inner ℝ (V s u core ρ x) (dV s u core ρ' x d)) +
        prof l x * dprof r x d * ((ρ.coefficient : ℝ) * ρ'.coefficient *
          inner ℝ (dV s u core ρ x d) (V s u core ρ' x)) +
        prof l x * prof r x * ((ρ.coefficient : ℝ) * ρ'.coefficient *
          inner ℝ (dV s u core ρ x d) (dV s u core ρ' x d)) := by
  simp only [W, DFr_of_mem hρ, DFr_of_mem hρ', Fr_of_mem hρ, Fr_of_mem hρ', inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, dprof, dV]
  ring

/-- **Kinetic expansion.** -/
theorem kinetic_expand (hdiff : ∀ ρ : NRow, Differentiable ℝ (V s u core ρ)) (x : Boson) :
    (1 / 2 : ℝ) * ∑ d : Index,
        ‖fderiv ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile) x (ed d)‖ ^ 2 =
      (pairs.map fun lr => (1 / 2 : ℝ) * kinPair s u core lr.1 lr.2 x).sum := by
  have hsq (d : Index) :
      ‖fderiv ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile) x (ed d)‖ ^ 2 =
        (FCP.BFSSFixed52.rows.map fun ρ => (FCP.BFSSFixed52.rows.map fun ρ' =>
          inner ℝ (W s u core ρ x (ed d)) (W s u core ρ' x (ed d))).sum).sum := by
    rw [← real_inner_self_eq_norm_sq, trial_fderiv_apply s u core hdiff, inner_sum_left]
    simp_rw [inner_sum_right]
  simp_rw [hsq]
  have hcomm : (∑ d : Index, (FCP.BFSSFixed52.rows.map fun ρ => (FCP.BFSSFixed52.rows.map fun ρ' =>
      inner ℝ (W s u core ρ x (ed d)) (W s u core ρ' x (ed d))).sum).sum) =
      (FCP.BFSSFixed52.rows.map fun ρ => (FCP.BFSSFixed52.rows.map fun ρ' => ∑ d : Index,
        inner ℝ (W s u core ρ x (ed d)) (W s u core ρ' x (ed d))).sum).sum := by
    rw [← list_finset_comm]
    exact congrArg List.sum (List.map_congr_left fun ρ _ => (list_finset_comm _ _).symm)
  rw [hcomm, pair_group, ← sum_mul_left]
  refine congrArg List.sum (List.map_congr_left fun lr _ => ?_)
  congr 1
  have hrow : ∀ ρ ∈ rowsAt lr.1, ((rowsAt lr.2).map fun ρ' => ∑ d : Index,
      inner ℝ (W s u core ρ x (ed d)) (W s u core ρ' x (ed d))).sum =
      ((rowsAt lr.2).map fun ρ' => ∑ d : Index,
        (dprof lr.1 x d * dprof lr.2 x d * ((ρ.coefficient : ℝ) * ρ'.coefficient *
          inner ℝ (V s u core ρ x) (V s u core ρ' x)) +
        dprof lr.1 x d * prof lr.2 x * ((ρ.coefficient : ℝ) * ρ'.coefficient *
          inner ℝ (V s u core ρ x) (dV s u core ρ' x d)) +
        prof lr.1 x * dprof lr.2 x d * ((ρ.coefficient : ℝ) * ρ'.coefficient *
          inner ℝ (dV s u core ρ x d) (V s u core ρ' x)) +
        prof lr.1 x * prof lr.2 x * ((ρ.coefficient : ℝ) * ρ'.coefficient *
          inner ℝ (dV s u core ρ x d) (dV s u core ρ' x d)))).sum := fun ρ hρ =>
    congrArg List.sum (List.map_congr_left fun ρ' hρ' =>
      Finset.sum_congr rfl fun d _ => inner_W s u core hρ hρ' x d)
  rw [List.map_congr_left hrow]
  simp only [Finset.sum_add_distrib, sum_add4, kinPair, rowPair, nuA, nuB, tauR]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · simp only [← Finset.sum_mul, sum_mul_left]
  · simp only [list_finset_comm, sum_mul_left]
  · simp only [list_finset_comm, sum_mul_left]
  · simp only [← Finset.mul_sum, sum_mul_left]

end

#print axioms trial_fderiv_apply
#print axioms kinetic_expand

end FCP.BFSSFixed52KineticExpand
