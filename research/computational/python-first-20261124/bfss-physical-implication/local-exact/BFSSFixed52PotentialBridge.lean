import BFSSFixed52MassBridge

/-! FIXED52 potential bridge (owner option B): the potential part of the H identity,
`∫ (u ‖ψ‖² + ⟪ψ, Y ψ⟫_ℝ)`, for the native 52-row Gaussian trial, with the mass and `y` family
polynomial identities (O5) as explicit hypotheses.

* `family_bridge`: for any per-pair list of scalar contributions whose keys carry the pair's
  widths and Gram power `0` (decided by the kernel), a pointwise identity
  `G l r = N · famPoly l r` on all ordered section pairs gives
  `∫ Σ_{(l,r)} prof_l prof_r G l r = N · assembled (pairs.flatMap fam)`.
* `pair_expand`: `⟪ψ, Y ψ⟫_ℝ` expands into section pairs for any real-linear pointwise `Y`.
* `uPair_eq` (kernel): the audit's `u`-shifted mass contributions are the mass keys with the
  `u` exponent raised by one, so the `u` term follows from O5 mass alone.
* `potential_bridge`: O5 mass and O5 y imply `∫ (u ‖ψ‖² + ⟪ψ, Y ψ⟫_ℝ) = N · potLoc`, where
  `potLoc` assembles the `u`-shifted mass and the `y` contributions of the H list.

Nothing is assumed about the cores or about `Y` beyond real linearity; O5 is the only premise.
Local Lean replay only; not CI-qualified. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 2000

namespace FCP.BFSSFixed52PotentialBridge

open MeasureTheory MvPolynomial
open FCP.BFSSFixed52SphereLaw FCP.BFSSFixed52GaussianVolume FCP.BFSSFixed52WeightedMoments
open FCP.BFSSFixed52OrientationBridge FCP.BFSSFixed52RequestIntegral
open FCP.BFSSFixed52Assembly FCP.BFSSFixed52TrialAssembly
open FCP.BFSSFixed52TrialContribs FCP.BFSSFixed52GramInvariants FCP.BFSSFixed52NativeProfileBinding
open FCP.BFSSFixed52MassBridge

/-! ### Computable part -/

/-- The `u`-shifted mass contributions of one ordered section pair (H list). -/
def uPair (l r : Sec) : List (ℚ × RKey) :=
  (rowsContribs l.1 r.1 1 .scalar (0, 1, 0) 0 .common
    ((rowsOf FCP.BFSSFixed52TrialRows.rec_mass true l r).getD [])).2.1

/-- The `y` contributions of one ordered section pair (H list). -/
def yPair (l r : Sec) : List (ℚ × RKey) :=
  (rowsContribs l.1 r.1 1 .scalar (0, 0, 0) 0 .common
    ((rowsOf FCP.BFSSFixed52TrialRows.rec_y true l r).getD [])).2.1

/-- Raise the `u` exponent of a key by one. -/
def shiftU (k : RKey) : RKey := (k.1, k.2.1, (k.2.2.1.1, k.2.2.1.2.1 + 1, k.2.2.1.2.2), k.2.2.2)

/-- Every key of a family carries the pair's widths, Gram power `0` and the scalar kind. -/
def keysOKf (fam : Sec → Sec → List (ℚ × RKey)) : Bool := pairs.all fun lr =>
  (fam lr.1 lr.2).all fun ck =>
    decide (ck.2.1 = ((wd lr.1.1).1, (wd lr.1.1).2, (wd lr.2.1).1) ∧ ck.2.2.1 = 0 ∧
      ck.2.2.2.2 = Kind.scalar)

theorem keysOK_y : keysOKf yPair = true := by decide +kernel

theorem keysOK_mass : keysOKf massPair = true := by decide +kernel

set_option synthInstance.maxSize 2000 in
/-- The `u`-shifted mass contributions are the mass contributions with `u ↦ u + 1`. -/
theorem uPair_eq : pairs.all (fun lr =>
    decide (uPair lr.1 lr.2 = (massPair lr.1 lr.2).map fun ck => (ck.1, shiftU ck.2))) = true := by
  decide +kernel

/-! ### Real side -/

noncomputable section

local notation "Fermion2" => OAI.BFSSQuantum.Fermion 2

/-- The frozen polynomial of a family on an ordered section pair. -/
def famPoly (fam : Sec → Sec → List (ℚ × RKey)) (l r : Sec) (x : Boson) : ℝ :=
  ((fam l r).map fun ck => (ck.1 : ℝ) * eval x.ofLp (keyPoly ck.2)).sum

/-- One term of a family with valid keys: integrable, with integral `Jint`. -/
theorem fam_term {fam : Sec → Sec → List (ℚ × RKey)} (hkeys : keysOKf fam = true)
    {lr : Sec × Sec} (hlr : lr ∈ pairs) {ck : ℚ × RKey} (hck : ck ∈ fam lr.1 lr.2) :
    Integrable (fun x => prof lr.1 x * prof lr.2 x * eval x.ofLp (keyPoly ck.2)) ∧
      (∫ x, prof lr.1 x * prof lr.2 x * eval x.ofLp (keyPoly ck.2)) = Jint ck.2 := by
  have hk := List.all_eq_true.mp (List.all_eq_true.mp hkeys lr hlr) ck hck
  simp only [decide_eq_true_eq] at hk
  obtain ⟨hw, hp, hκ⟩ := hk
  obtain ⟨l, r⟩ := lr
  obtain ⟨hl, hr⟩ := mem_pairs hlr
  have sl := List.all_eq_true.mp secOK_true l hl
  have sr := List.all_eq_true.mp secOK_true r hr
  simp only [decide_eq_true_eq] at sl sr
  obtain ⟨hb, hba, hlb⟩ := sl
  obtain ⟨-, hrb', hrb⟩ := sr
  obtain ⟨co, abc, p, e, κ⟩ := ck
  simp only at hw hp hκ ⊢
  subst hw hp hκ
  have hpl : prof l = FCP.BFSSFixed52.gaussianProfile ((wd l.1).1, (wd l.1).2) := rfl
  have hpr : prof r = FCP.BFSSFixed52.gaussianProfile ((wd r.1).1, (wd l.1).2) := by
    rw [hlb, ← hrb]
    rfl
  rw [hpl, hpr, Jint_scalar]
  exact term_integral hb hba (by rw [hlb, ← hrb]; exact hrb')
    (keyPoly (_, 0, e, Kind.scalar))

/-- The family bridge: a pointwise family identity on all pairs gives the assembled integral. -/
theorem family_bridge (fam : Sec → Sec → List (ℚ × RKey)) (hkeys : keysOKf fam = true)
    (G : Sec → Sec → Boson → ℝ) (N : ℝ)
    (hG : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x, G l r x = N * famPoly fam l r x) :
    Integrable (fun x => (pairs.map fun lr => prof lr.1 x * prof lr.2 x * G lr.1 lr.2 x).sum) ∧
      (∫ x, (pairs.map fun lr => prof lr.1 x * prof lr.2 x * G lr.1 lr.2 x).sum) =
        N * assembled (pairs.flatMap fun lr => fam lr.1 lr.2) := by
  let T (lr : Sec × Sec) (ck : ℚ × RKey) (x : Boson) : ℝ :=
    N * ck.1 * (prof lr.1 x * prof lr.2 x * eval x.ofLp (keyPoly ck.2))
  have hpt (x : Boson) :
      (pairs.map fun lr => prof lr.1 x * prof lr.2 x * G lr.1 lr.2 x).sum =
        (pairs.map fun lr => ((fam lr.1 lr.2).map fun ck => T lr ck x).sum).sum := by
    refine congrArg List.sum (List.map_congr_left fun lr hlr => ?_)
    rw [hG _ (mem_pairs hlr).1 _ (mem_pairs hlr).2, famPoly, ← sum_mul_left, ← sum_mul_left]
    refine congrArg List.sum (List.map_congr_left fun ck _ => ?_)
    simp only [T]
    ring
  have hterm {lr : Sec × Sec} (hlr : lr ∈ pairs) {ck : ℚ × RKey} (hck : ck ∈ fam lr.1 lr.2) :
      Integrable (T lr ck) ∧ (∫ x, T lr ck x) = N * (ck.1 * Jint ck.2) := by
    obtain ⟨hi, he⟩ := fam_term hkeys hlr hck
    refine ⟨hi.const_mul _, ?_⟩
    simp only [T]
    rw [integral_const_mul, he]
    ring
  have hinner {lr : Sec × Sec} (hlr : lr ∈ pairs) :=
    integral_list_sum (fam lr.1 lr.2) (T lr) fun ck hck => (hterm hlr hck).1
  have hout := integral_list_sum pairs _ fun lr hlr => (hinner hlr).1
  simp_rw [hpt]
  refine ⟨hout.1, ?_⟩
  rw [hout.2, assembled_map, sum_flatMap, ← sum_mul_left]
  refine congrArg List.sum (List.map_congr_left fun lr hlr => ?_)
  rw [(hinner hlr).2, ← sum_mul_left]
  exact congrArg List.sum (List.map_congr_left fun ck hck => (hterm hlr hck).2)

variable (s u : Boson → ℝ) (core : FCP.BFSSFixed52.Family → ℕ → Boson → Fermion2)

/-- The row-pair sum of `⟪P_ρ, Y P_ρ'⟫_ℝ` over an ordered section pair. -/
def rowPairY (Y : Boson → Fermion2 →ₗ[ℝ] Fermion2) (l r : Sec) (x : Boson) : ℝ :=
  ((rowsAt l).map fun ρ => ((rowsAt r).map fun ρ' =>
    (ρ.coefficient : ℝ) * ρ'.coefficient *
      inner ℝ (FCP.BFSSFixed52.rowPolynomial s u core ρ x)
        (Y x (FCP.BFSSFixed52.rowPolynomial s u core ρ' x))).sum).sum

/-- O2 for an inserted real-linear operator: `⟪ψ, Y ψ⟫_ℝ` in section pairs. -/
theorem pair_expand (Y : Boson → Fermion2 →ₗ[ℝ] Fermion2) (x : Boson) :
    inner ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x)
        (Y x (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x)) =
      (pairs.map fun lr => prof lr.1 x * prof lr.2 x * rowPairY s u core Y lr.1 lr.2 x).sum := by
  set R := FCP.BFSSFixed52.rows
  set V := fun ρ : NRow => FCP.BFSSFixed52.rowPolynomial s u core ρ x
  set A := fun ρ : NRow =>
    (ρ.coefficient : ℝ) * FCP.BFSSFixed52.gaussianProfile (FCP.BFSSFixed52.widths ρ.width) x
  have hψ : FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x =
      (R.map fun ρ => A ρ • V ρ).sum := rfl
  have hcov : ∀ ρ ∈ R, secOf ρ ∈ sections := fun ρ hρ => by
    simpa using List.all_eq_true.mp rows_cover ρ hρ
  have hA {l : Sec} {ρ : NRow} (h : ρ ∈ rowsAt l) : A ρ = ρ.coefficient * prof l x := by
    simp only [A, prof, width_of_mem h]
  have hY : Y x (R.map fun ρ => A ρ • V ρ).sum = (R.map fun ρ => A ρ • Y x (V ρ)).sum := by
    rw [map_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun ρ _ => by simp [map_smul])
  rw [hψ, hY, inner_sum_left]
  simp_rw [inner_sum_right, real_inner_smul_left, real_inner_smul_right]
  rw [group_sum R secOf _ sections_nodup hcov]
  have step (l : Sec) :
      ((rowsAt l).map fun ρ => (R.map fun ρ' => A ρ * (A ρ' * inner ℝ (V ρ) (Y x (V ρ')))).sum).sum =
        (sections.map fun r => prof l x * prof r x * rowPairY s u core Y l r x).sum := by
    have h1 : ∀ ρ ∈ rowsAt l, (R.map fun ρ' => A ρ * (A ρ' * inner ℝ (V ρ) (Y x (V ρ')))).sum =
        (sections.map fun r => ((rowsAt r).map fun ρ' =>
          prof l x * prof r x * ((ρ.coefficient : ℝ) * ρ'.coefficient *
            inner ℝ (V ρ) (Y x (V ρ')))).sum).sum := by
      intro ρ hρ
      rw [group_sum R secOf _ sections_nodup hcov]
      refine congrArg List.sum (List.map_congr_left fun r _ =>
        congrArg List.sum (List.map_congr_left fun ρ' hρ' => ?_))
      rw [hA hρ, hA hρ']
      ring
    rw [List.map_congr_left h1, sum_comm]
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    simp only [rowPairY, V, ← sum_mul_left]
  refine (congrArg List.sum (List.map_congr_left fun l _ => step l)).trans ?_
  rw [pairs, sum_flatMap]
  simp only [List.map_map, Function.comp_def]

theorem keyPoly_shiftU (k : RKey) : keyPoly (shiftU k) = uP * keyPoly k := by
  simp only [keyPoly, shiftU, pow_succ]
  ring

theorem keysOK_u : keysOKf uPair = true := by
  unfold keysOKf
  rw [List.all_eq_true]
  intro lr hlr
  have h := List.all_eq_true.mp uPair_eq lr hlr
  simp only [decide_eq_true_eq] at h
  have hm := List.all_eq_true.mp keysOK_mass lr hlr
  rw [h, List.all_eq_true]
  intro ck hck
  obtain ⟨ck', hck', rfl⟩ := List.mem_map.mp hck
  have := List.all_eq_true.mp hm ck' hck'
  simp only [decide_eq_true_eq] at this ⊢
  exact this

/-- The `u` polynomial of a pair is `u` times its mass polynomial. -/
theorem uPoly_eq {l r : Sec} (h : (l, r) ∈ pairs) (x : Boson) :
    famPoly uPair l r x = eval x.ofLp uP * massPoly l r x := by
  have hu := List.all_eq_true.mp uPair_eq (l, r) h
  simp only [decide_eq_true_eq] at hu
  rw [famPoly, hu, massPoly, List.map_map, ← sum_mul_left]
  refine congrArg List.sum (List.map_congr_left fun ck _ => ?_)
  simp only [Function.comp_apply, keyPoly_shiftU, eval_mul]
  ring

/-- The assembled potential contributions: `u`-shifted mass and `y`. -/
def potLoc : ℝ :=
  assembled (pairs.flatMap fun lr => uPair lr.1 lr.2) +
    assembled (pairs.flatMap fun lr => yPair lr.1 lr.2)

/-- **Potential bridge.** O5 mass and O5 y (one common `N`) give
`∫ (u ‖ψ‖² + ⟪ψ, Y ψ⟫_ℝ) = N · potLoc`, where `u` is the audit's Gram invariant `e₂`. -/
theorem potential_bridge (Y : Boson → Fermion2 →ₗ[ℝ] Fermion2) (N : ℝ)
    (hmass : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x, rowPair s u core l r x = N * massPoly l r x)
    (hy : ∀ l ∈ sections, ∀ r ∈ sections, ∀ x,
      rowPairY s u core Y l r x = N * famPoly yPair l r x) :
    (∫ x, (eval x.ofLp uP *
        ‖FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x‖ ^ 2 +
      inner ℝ (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x)
        (Y x (FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x)))) =
      N * potLoc := by
  have hU := family_bridge uPair keysOK_u (fun l r x => eval x.ofLp uP * rowPair s u core l r x) N
    (fun l hl r hr x => by
      have hp : (l, r) ∈ pairs := by
        simp only [pairs, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
        exact ⟨l, hl, r, hr, rfl, rfl⟩
      simp only
      rw [hmass l hl r hr x, uPoly_eq hp]
      ring)
  have hYb := family_bridge yPair keysOK_y (rowPairY s u core Y) N hy
  have hptU (x : Boson) : eval x.ofLp uP *
      ‖FCP.BFSSFixed52.trial s u core FCP.BFSSFixed52.gaussianProfile x‖ ^ 2 =
        (pairs.map fun lr => prof lr.1 x * prof lr.2 x *
          (eval x.ofLp uP * rowPair s u core lr.1 lr.2 x)).sum := by
    rw [norm_sq_expand, ← sum_mul_left]
    refine congrArg List.sum (List.map_congr_left fun lr _ => ?_)
    ring
  simp_rw [hptU, pair_expand s u core Y]
  rw [integral_add hU.1 hYb.1, hU.2, hYb.2, potLoc]
  ring

end

#print axioms keysOK_y
#print axioms uPair_eq
#print axioms family_bridge
#print axioms pair_expand
#print axioms potential_bridge

end FCP.BFSSFixed52PotentialBridge
