import MixedAnchorSeed

/-! LOCAL CANDIDATE, not qualified. **From the anchor to every rank-one point.** The pointwise form of the finite rotation law, and gauge covariance, carry
`MixedAnchorSeed.original_norm` to all points `n ⊗ q` with unit `n ∈ ℝ⁹`, `q ∈ ℝ³`. The pattern follows `Transport.same_axis` and `Transport.same_colour`, which are stated only for
norms of polynomials of the field and cannot be applied to the multiplier. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

namespace FCP.MixedTransport
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BFSSSU2GaugeG1A FCP.MixedAlgebra FCP.MixedType FCP.BFSSFixed52 FCP.FrameField FCP.Transport FCP.AnchorLevels FCP.GramAnchor Finset
open FCP.BFSSP3AuxHardyG18G FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8 FCP.BFSSP3AuxHardyG18HBD11
local notation "M" => pairedAlgebraData
local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData

/-! ### The invariant. -/

/-- `z · n`. -/
def dz (n : Fin 9 → ℝ) (z : Fin 9 → ℂ) : ℂ := ∑ l, z l * (n l : ℂ)
def herm (z w : Fin 9 → ℂ) : ℂ := ∑ l, (starRingEnd ℂ) (z l) * w l

/-- `|z·n|^{2(2m+1)} (|Pz|² |Pw|² − |⟪Pz, Pw⟫|²)`, `P` the projection orthogonal to the unit vector `n`. -/
def val (n : Fin 9 → ℝ) (m : ℕ) (z w : Fin 9 → ℂ) : ℝ := (‖dz n z‖ ^ 2) ^ (2 * m + 1) *
  ((∑ l, ‖z l‖ ^ 2 - ‖dz n z‖ ^ 2) * (∑ l, ‖w l‖ ^ 2 - ‖dz n w‖ ^ 2) - ‖herm z w - (starRingEnd ℂ) (dz n z) * dz n w‖ ^ 2)

theorem herm_self (z : Fin 9 → ℂ) : herm z z = ((∑ l, ‖z l‖ ^ 2 : ℝ) : ℂ) := by
  unfold herm; push_cast; exact sum_congr rfl fun l _ => Complex.conj_mul' _

variable {O : Matrix (Fin 9) (Fin 9) ℝ}
def tr (O : Matrix (Fin 9) (Fin 9) ℝ) (n : Fin 9 → ℝ) : Fin 9 → ℝ := fun k => ∑ l, O l k * n l

theorem dz_turn (n : Fin 9 → ℝ) (z : Fin 9 → ℂ) : dz n ((O.map Complex.ofReal).mulVec z) = dz (tr O n) z := by
  simp only [dz, tr, Matrix.mulVec, dotProduct, Matrix.map_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  push_cast; rw [mul_sum]; exact sum_congr rfl fun l _ => by ring

theorem herm_turn (h : O.transpose * O = 1) (z w : Fin 9 → ℂ) : herm ((O.map Complex.ofReal).mulVec z) ((O.map Complex.ofReal).mulVec w) = herm z w := by
  have k : ∀ a b, ∑ l, ((O l a : ℝ) : ℂ) * (O l b : ℂ) = if a = b then 1 else 0 := fun a b => by
    have e := congrArg (fun r : ℝ => (r : ℂ)) (congrFun (congrFun h a) b)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at e
    push_cast at e; rw [e]; split_ifs <;> simp
  simp only [herm, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, Complex.conj_ofReal, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  have e : ∀ b, ∑ l, (O l a : ℂ) * (starRingEnd ℂ) (z a) * ((O l b : ℂ) * w b) = (if a = b then 1 else 0) * ((starRingEnd ℂ) (z a) * w b) := fun b => by
    rw [← k, sum_mul]; exact sum_congr rfl fun l _ => by ring
  simp only [e, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

theorem val_turn (h : O.transpose * O = 1) (n : Fin 9 → ℝ) (m : ℕ) (z w : Fin 9 → ℂ) : val n m ((O.map Complex.ofReal).mulVec z) ((O.map Complex.ofReal).mulVec w) = val (tr O n) m z w := by
  have k : ∀ z : Fin 9 → ℂ, ∑ l, ‖(O.map Complex.ofReal).mulVec z l‖ ^ 2 = ∑ l, ‖z l‖ ^ 2 := fun z => by
    have e := herm_turn h z z
    rw [herm_self, herm_self] at e; exact Complex.ofReal_injective e
  unfold val; rw [dz_turn, dz_turn, herm_turn h, k, k]

theorem val_neg (n : Fin 9 → ℝ) (m : ℕ) (z w : Fin 9 → ℂ) : val (fun i => -n i) m z w = val n m z w := by
  have e : ∀ z, dz (fun i => -n i) z = -dz n z := fun z => by simp [dz]
  unfold val; simp only [e, norm_neg, map_neg, neg_mul_neg]

theorem val_axis (m : ℕ) (z w : Fin 9 → ℂ) : val (axis 8) m z w = (‖z 8‖ ^ 2) ^ (2 * m + 1) *
    ((∑ i, ‖z (up i)‖ ^ 2) * (∑ i, ‖w (up i)‖ ^ 2) - ‖∑ i, (starRingEnd ℂ) (z (up i)) * w (up i)‖ ^ 2) := by
  have e : ∀ z, dz (axis 8) z = z 8 := fun z => by
    have k : ∀ l, z l * ((axis 8 l : ℝ) : ℂ) = if l = 8 then z l else 0 := fun l => by unfold axis; split_ifs <;> simp
    unfold dz; simp only [k, sum_ite_eq', mem_univ, ite_true]
  have s : ∀ {α : Type} [AddCommGroup α] (f : Fin 9 → α), ∑ l, f l - f 8 = ∑ i, f (up i) := fun f => by
    rw [Fin.sum_univ_castSucc]; exact add_sub_cancel_right _ _
  unfold val herm; rw [e, e, s fun l => ‖z l‖ ^ 2, s fun l => ‖w l‖ ^ 2, s fun l => (starRingEnd ℂ) (z l) * w l]

/-! ### The rotation law at one point. -/

/-- Every fermion vector is a value of a core function (same proof as `PlaneCovariance.value`, repeated to avoid its imports). -/
theorem value {N : ℕ} (x : Boson N) (v : Fermion N) : ∃ f : SmoothCore N, f x = v := by
  let b : ContDiffBump x := default
  refine ⟨⟨fun y => b y • v, b.contDiff.smul contDiff_const, b.hasCompactSupport.smul_right, fun _ _ => trivial⟩, ?_⟩
  change b x • v = v
  rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), one_smul]

theorem point_plane (m : ℕ) (z w : Fin 9 → ℂ) (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) (x : Boson 2) (v : Fermion 2) :
    planeFiber M i t (Φx M m z w (orbitalPlaneIsometry i t x) v) = Φx M m ((Sm i t).mulVec z) ((Sm i t).mulVec w) x (planeFiber M i t v) := by
  obtain ⟨f, hf⟩ := value (orbitalPlaneIsometry i t x) v
  have h := DFunLike.congr_fun (plane_law m z w i hi t f) x
  rwa [pairedPlaneCoreAction_apply, Φ_apply, Φ_apply, pairedPlaneCoreAction_apply, hf] at h

/-- The norm version, with the turned point and the turned vector as variables. -/
theorem point_norm (m : ℕ) (z w : Fin 9 → ℂ) (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) {x y : Boson 2} {v v' : Fermion 2} (hy : orbitalPlaneIsometry i t x = y) (hv : planeFiber M i t v = v') :
    ‖Φx M m ((Sm i t).mulVec z) ((Sm i t).mulVec w) x v'‖ = ‖Φx M m z w y v‖ := by
  subst hy; subst hv
  rw [← point_plane m z w i hi t x v, LinearIsometryEquiv.norm_map]

/-! ### Transport. -/

/-- The formula at the point `n ⊗ q`. -/
def Good (n : Fin 9 → ℝ) (q : Fin 3 → ℝ) : Prop := ∀ (m : ℕ) (z w : Fin 9 → ℂ), ‖Φx M m z w (valley 1 n q) (Zp (valley 1 n q))‖ ^ 2 = 16 * z₀ ^ 2 * val n m z w

def turn (i : Fin 9) (t : ℝ) (n : Fin 9 → ℝ) : Fin 9 → ℝ := fun k => if k = i then Real.cos t * n i - Real.sin t * n 8 else if k = 8 then Real.cos t * n 8 + Real.sin t * n i else n k

theorem tr_turn (i : Fin 9) (hi : i ≠ 8) (t : ℝ) (n : Fin 9 → ℝ) : tr (realSpatialPlaneRotation i t) n = turn i t n := by
  funext k
  have h := congrFun (congrArg WithLp.ofLp (plane_valley i hi t n fun _ => 1)) (k, (0 : Fin 3))
  refine Eq.trans ?_ (h.trans ?_)
  · refine Eq.trans ?_ (orbitalPlaneIsometry_apply i t _ k (0 : Fin 3)).symm
    refine sum_congr rfl fun l _ => ?_
    change _ = realSpatialPlaneRotation i t l k * (1 * n l * 1)
    ring
  · change 1 * _ * 1 = _
    rw [one_mul, mul_one]; rfl

theorem good_turn {i : Fin 9} (hi : i ≠ 8) (t : ℝ) {n : Fin 9 → ℝ} {q : Fin 3 → ℝ} (h : Good (turn i t n) q) : Good n q := fun m z w => by
  have o := realSpatialPlaneRotation_orthogonal i t
  have back : ∀ u : Fin 9 → ℂ, (Sm i t).mulVec (((realSpatialPlaneRotation i t).transpose.map Complex.ofReal).mulVec u) = u := fun u => by
    rw [Matrix.mulVec_mulVec]
    unfold Sm; rw [map_orth o.2, Matrix.one_mulVec]
  obtain ⟨z', rfl⟩ : ∃ z', (Sm i t).mulVec z' = z := ⟨_, back z⟩
  obtain ⟨w', rfl⟩ : ∃ w', (Sm i t).mulVec w' = w := ⟨_, back w⟩
  have y : orbitalPlaneIsometry i t (valley 1 n q) = valley 1 (turn i t n) q := plane_valley i hi t n q
  have p : planeFiber M i t (Zp (valley 1 (turn i t n) q)) = Zp (valley 1 n q) := by
    have e := FieldPowers.Z_plane AnchorLevels.P i hi t (valley 1 n q)
    rw [y] at e; exact e
  rw [point_norm m z' w' i hi t y p, h m z' w', ← tr_turn i hi]
  unfold Sm; rw [val_turn o.1]

/-- Induction over the plane rotations: a property inherited from a turned vector and true on the axis holds for every unit vector. -/
theorem axis_induction {P : (Fin 9 → ℝ) → Prop} (h8 : P (axis 8)) (step : ∀ i : Fin 9, i ≠ 8 → ∀ t n, P (turn i t n) → P n) (k : ℕ) :
    ∀ n : Fin 9 → ℝ, ∑ i, n i ^ 2 = 1 → (∀ i : Fin 9, k ≤ i.val → i ≠ 8 → n i = 0) → P n := by
  induction k with
  | zero =>
    intro n h1 h0
    have h2 : n 8 ^ 2 = 1 := by
      rw [← h1]; exact (sum_eq_single (f := fun i => n i ^ 2) (8 : Fin 9) (fun i _ hi => by simp only [h0 i (Nat.zero_le _) hi]; ring) (fun h => absurd (mem_univ _) h)).symm
    rcases sq_eq_one_iff.mp h2 with h | h
    · have e : n = axis 8 := by
        funext i; unfold axis; split_ifs with hi
        · rw [hi, h]
        · exact h0 i (Nat.zero_le _) hi
      rw [e]; exact h8
    · refine step 0 (by decide) Real.pi n ?_
      have e : turn 0 Real.pi n = axis 8 := by
        funext i; unfold axis turn
        by_cases hi : i = 0
        · subst hi; simp [h0 0 (Nat.zero_le _) (by decide)]
        · by_cases hi8 : i = 8
          · subst hi8; simp [h]
          · simp [hi, hi8, h0 i (Nat.zero_le _) hi8]
      rw [e]; exact h8
  | succ k ih =>
    intro n h1 h0
    by_cases hk : k < 8
    · let i : Fin 9 := ⟨k, by omega⟩
      have hi : i ≠ 8 := fun e => by have := congrArg Fin.val e; simp [i] at this; omega
      obtain ⟨t, ht⟩ := exists_move (n i) (n 8)
      refine step i hi t n (ih _ ?_ ?_)
      · rw [← h1]
        have hcs := Real.sin_sq_add_cos_sq t
        have key : ∀ f : Fin 9 → ℝ, ∑ j, f j = f i + f 8 + ∑ j ∈ (univ.erase i).erase 8, f j := fun f => by
          rw [← add_sum_erase _ f (mem_univ i), ← add_sum_erase _ f (mem_erase.mpr ⟨Ne.symm hi, mem_univ _⟩), add_assoc]
        rw [key, key fun j => n j ^ 2]
        congr 1
        · simp only [turn, ite_true, Ne.symm hi, ite_false]
          linear_combination (n i ^ 2 + n 8 ^ 2) * hcs
        · refine sum_congr rfl fun j hj => ?_
          rw [mem_erase, mem_erase] at hj
          simp [turn, hj.1, hj.2.1]
      · intro j hj hj8
        by_cases hji : j = i
        · simp only [turn, hji, ite_true]; exact ht
        · have : j.val ≠ k := fun e => hji (Fin.ext e)
          simp only [turn, hji, hj8, ite_false]
          exact h0 j (by omega) hj8
    · exact ih n h1 fun i hi hi8 => absurd (Fin.ext (by have := i.isLt; change i.val = 8; omega)) hi8

/-- One gauge element carries `q` to the first colour, for all `n` at once. -/
theorem colour {q : Fin 3 → ℝ} (hq : ∑ b, q b ^ 2 = 1) (h0 : 0 ≤ q 0) : ∃ h : GaugeGroup 2, ∀ n, (G).boson h (valley 1 n q) = valley 1 n fun b => if b = 0 then 1 else 0 := by
  have hp : 0 < 2 * (1 + q 0) := by linarith
  have hs := Real.sq_sqrt hp.le
  let m : Fin 3 → ℝ := fun b => (q b + if b = 0 then 1 else 0) / Real.sqrt (2 * (1 + q 0))
  have hq' : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := by rw [← hq, Fin.sum_univ_three]
  have hm : ∑ b, m b ^ 2 = 1 := by
    simp only [m, div_pow, hs, ← sum_div, Fin.sum_univ_three]
    rw [div_eq_one_iff_eq hp.ne']; simp; linarith
  refine ⟨⟨half m, half_mem hm⟩, fun n => ?_⟩
  have all : ∀ (i : Fin 9) (a : Fin 3), (G).boson ⟨half m, half_mem hm⟩ (valley 1 n q) (i, a) = 1 * n i * if a = 0 then 1 else 0 := fun i a => by
    refine (FCP.BFSSFixed52ActualCoreBinding.actualColor_coordinates ⟨half m, half_mem hm⟩ (valley 1 n q) i a).trans ?_
    change ∑ b : Fin 3, FCP.BFSSFixed52ActualCoreBinding.actualColor ⟨half m, half_mem hm⟩ a b * (1 * n i * q b) = 1 * n i * if a = (0 : Fin 3) then 1 else 0
    have h4 : 1 + q 0 ≠ 0 := by linarith
    have h3 : ∀ a b : Fin 3, 2 * m a * m b = (q a + if a = 0 then 1 else 0) * (q b + if b = 0 then 1 else 0) / (1 + q 0) := fun a b => by
      simp only [m]
      rw [mul_assoc, div_mul_div_comm, ← sq, hs, eq_div_iff h4]
      field_simp
    have h5 : ∑ b : Fin 3, FCP.BFSSFixed52ActualCoreBinding.actualColor ⟨half m, half_mem hm⟩ a b * (1 * n i * q b) = n i * ((q a + if a = (0 : Fin 3) then 1 else 0) * (∑ b, (q b + if b = 0 then 1 else 0) * q b) / (1 + q 0) - ∑ b, (if a = b then 1 else 0) * q b) := by
      rw [mul_sub, mul_sum, mul_sum, sum_div, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun b _ => by rw [half_adjoint hm, h3]; ring
    have h6 : ∑ b, (q b + if b = 0 then 1 else 0) * q b = 1 + q 0 := by
      rw [Fin.sum_univ_three]; simp; linarith
    have h7 : ∑ b, (if a = b then (1 : ℝ) else 0) * q b = q a := by simp
    rw [h5, h6, h7, mul_div_assoc, div_self h4]; ring
  ext ⟨i, a⟩
  exact all i a

theorem anchor_valley : valley 1 (axis 8) (fun b => if b = 0 then 1 else 0) = anchorRay := by
  ext ⟨i, a⟩
  change 1 * (if i = 8 then (1 : ℝ) else 0) * (if a = (0 : Fin 3) then 1 else 0) = (EuclideanSpace.single ((8 : SpaceIndex), (0 : TrialColor)) (1 : ℝ) : Boson 2) (i, a)
  rw [PiLp.single_apply]
  by_cases h : i = 8 <;> by_cases h' : a = (0 : Fin 3) <;> simp [h, h', Prod.ext_iff]

theorem good_first {n : Fin 9 → ℝ} (hn : ∑ i, n i ^ 2 = 1) : Good n fun b => if b = 0 then 1 else 0 :=
  axis_induction (P := fun n => Good n fun b => if b = 0 then 1 else 0) (fun m z w => by rw [anchor_valley, val_axis, ← mul_assoc]; exact MixedAnchorSeed.original_norm m z w)
    (fun _ hi t _ h => good_turn hi t h) 8 n hn fun i hi hi8 => absurd (Fin.ext (by have := i.isLt; change i.val = 8; omega)) hi8

/-- **The norm of the literal multiplier at every rank-one unit point `n ⊗ q`**, for the original vector and arbitrary complex polarizations. -/
theorem rank_one_norm {n : Fin 9 → ℝ} {q : Fin 3 → ℝ} (hn : ∑ i, n i ^ 2 = 1) (hq : ∑ b, q b ^ 2 = 1) (m : ℕ) (z w : Fin 9 → ℂ) :
    ‖Φx M m z w (valley 1 n q) (Zp (valley 1 n q))‖ ^ 2 = 16 * z₀ ^ 2 * val n m z w := by
  have key : ∀ (n : Fin 9 → ℝ) (q : Fin 3 → ℝ), ∑ i, n i ^ 2 = 1 → ∑ b, q b ^ 2 = 1 → 0 ≤ q 0 → Good n q := fun n q hn hq h0 m z w => by
    obtain ⟨h, hh⟩ := colour hq h0
    have c : (G).fermion h (Zp (valley 1 n q)) = Zp (valley 1 n fun b => if b = 0 then 1 else 0) := by
      rw [← hh n]; exact FieldPowers.Z_gauge AnchorLevels.P h _
    rw [← good_first hn m z w, ← c, ← hh n, gauge_law, LinearIsometryEquiv.norm_map]
  by_cases h0 : 0 ≤ q 0
  · exact key n q hn hq h0 m z w
  · have e : valley 1 n q = valley 1 (fun i => -n i) (fun b => -q b) := by
      ext ⟨i, a⟩; change 1 * n i * q a = 1 * -n i * -q a; ring
    rw [e, key _ _ (by simpa using hn) (by simpa using hq) (by linarith) m z w, val_neg]

/-- The source polarizations: `ρ = |z·n|² = n₈² + n₇²`, and `val = ρ^{2m+1} (4 − 2ρ − 2σ)` with `σ = |w·n|² = n₆² + n₅²`. -/
theorem zw_values (n : Fin 9 → ℝ) : ‖dz n zv‖ ^ 2 = n 8 ^ 2 + n 7 ^ 2 ∧
    ∀ m : ℕ, val n m zv wv = (n 8 ^ 2 + n 7 ^ 2) ^ (2 * m + 1) * (4 - 2 * (n 8 ^ 2 + n 7 ^ 2) - 2 * (n 6 ^ 2 + n 5 ^ 2)) := by
  have e : ∀ a b : ℝ, ‖(a : ℂ) + Complex.I * b‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    rw [← Complex.normSq_eq_norm_sq, mul_comm, Complex.normSq_add_mul_I]
  have hz : zv = ![0, 0, 0, 0, 0, 0, 0, Complex.I, 1] := by funext l; fin_cases l <;> rfl
  have hw : wv = ![0, 0, 0, 0, 0, Complex.I, 1, 0, 0] := by funext l; fin_cases l <;> rfl
  have nine : ∀ {α : Type} [AddCommMonoid α] (f : Fin 9 → α), ∑ l, f l = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := fun f => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]; rfl
  have a1 : dz n zv = (n 8 : ℂ) + Complex.I * n 7 := by unfold dz; rw [nine, hz]; simp; ring
  have a2 : dz n wv = (n 6 : ℂ) + Complex.I * n 5 := by unfold dz; rw [nine, hw]; simp; ring
  have a3 : herm zv wv = 0 := by unfold herm; rw [nine, hz, hw]; simp
  have a4 : ∑ l, ‖zv l‖ ^ 2 = 2 := by rw [nine, hz]; simp; norm_num
  have a5 : ∑ l, ‖wv l‖ ^ 2 = 2 := by rw [nine, hw]; simp; norm_num
  refine ⟨by rw [a1, e], fun m => ?_⟩
  unfold val
  rw [a3, a4, a5, zero_sub, norm_neg, norm_mul, mul_pow, RCLike.norm_conj, a1, a2, e, e]
  ring

/-- For `z = e₈ + i e₇`, `w = e₆ + i e₅`, with `ρ = |z·n|² = n₈² + n₇²` and `σ = |w·n|² = n₆² + n₅²`: the squared norm is `16 z₀² ρ^{2m+1} (4 − 2ρ − 2σ)`. -/
theorem rank_one_norm_zw {n : Fin 9 → ℝ} {q : Fin 3 → ℝ} (hn : ∑ i, n i ^ 2 = 1) (hq : ∑ b, q b ^ 2 = 1) (m : ℕ) :
    ‖Φx M m zv wv (valley 1 n q) (Zp (valley 1 n q))‖ ^ 2 = 16 * z₀ ^ 2 * (n 8 ^ 2 + n 7 ^ 2) ^ (2 * m + 1) * (4 - 2 * (n 8 ^ 2 + n 7 ^ 2) - 2 * (n 6 ^ 2 + n 5 ^ 2)) := by
  rw [rank_one_norm hn hq, (zw_values n).2 m]; ring

/-! ### Radius, and the literal core operator `Φ`. -/

/-- The multiplier is homogeneous of degree `2m + 4` in the point: generic form. -/
theorem mixedP_scale {ι κ n V : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι] [Fintype κ] [Fintype n] (g : ι → Matrix n n ℂ) {c c' : ι → κ → ℂ} {R R' : n → Module.End ℂ V} (r : ℂ)
    (hc : ∀ i A, c' i A = r * c i A) (hR : ∀ b, R' b = r • R b) (m : ℕ) (z w : ι → ℂ) (v : V) : mixedP g c' R' m z w v = r ^ (2 * m + 4) • mixedP g c R m z w v := by
  have q : ∀ B, quad R' B = r ^ 2 • quad R B := fun B => by
    simp only [quad, hR, Finset.smul_sum, smul_mul_smul_comm, smul_smul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by congr 1; ring
  have e : ∀ i j, ∑ A, c' i A * c' j A = r ^ 2 * ∑ A, c i A * c j A := fun i j => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun A _ => by rw [hc, hc]; ring
  unfold mixedP
  rw [mixed_scalar, mixed_scalar]
  have h1 : ∑ k, ∑ l, z k * z l * ∑ A, c' k A * c' l A = r ^ 2 * ∑ k, ∑ l, z k * z l * ∑ A, c k A * c l A := by
    simp only [e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun A _ => by ring
  have h2 : ∀ j, ∑ k, z k * ∑ A, c' k A * c' j A = r ^ 2 * ∑ k, z k * ∑ A, c k A * c j A := fun j => by
    simp only [e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun A _ => by ring
  have h3 : ∀ B : ι → Matrix n n ℂ, ∑ j, (∑ k, z k * ∑ A, c' k A * c' j A) • quad R' (B j) = r ^ 4 • ∑ j, (∑ k, z k * ∑ A, c k A * c j A) • quad R (B j) := fun B => by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [h2, q, smul_smul, smul_smul]; congr 1; ring
  rw [h1, h3, smul_smul, mul_pow, ← LinearMap.smul_apply, smul_smul]
  congr 2; ring

theorem multiplier_scale {N : ℕ} (D : AlgebraData N) (m : ℕ) (z w : Fin 9 → ℂ) (r : ℝ) (x : Boson N) (v : Fermion N) : Φx D m z w (r • x) v = (r : ℂ) ^ (2 * m + 4) • Φx D m z w x v := by
  refine mixedP_scale (V := Fermion N) (g D) (r : ℂ) (fun i A => ?_) (fun b => ?_) m z w v
  · change ((r * x (i, A) : ℝ) : ℂ) = _; push_cast; rfl
  · refine LinearMap.ext fun u => ?_
    change D.principalSymbol (Pi.single b 1) (r • x) u = (r : ℂ) • D.principalSymbol (Pi.single b 1) x u
    rw [D.principalSymbol_basis_apply, D.principalSymbol_basis_apply]
    simp only [smul_sum, smul_smul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun A _ => sum_congr rfl fun c _ => ?_
    change ((D.gamma i b c * (r * x (i, A)) : ℝ) : ℂ) • _ = _
    congr 1; push_cast; ring

/-- **The literal `Φ` of the smooth core**: if the core function `f` takes the value `c Zp(n ⊗ q)` at the point `r n ⊗ q`, then the value of `Φ f` there has the stated norm. -/
theorem core_norm {n : Fin 9 → ℝ} {q : Fin 3 → ℝ} (hn : ∑ i, n i ^ 2 = 1) (hq : ∑ b, q b ^ 2 = 1) (m : ℕ) (z w : Fin 9 → ℂ) (r : ℝ) (c : ℂ) {f : SmoothCore 2}
    (hf : f (r • valley 1 n q) = c • Zp (valley 1 n q)) : ‖Φ M m z w f (r • valley 1 n q)‖ ^ 2 = ‖c‖ ^ 2 * r ^ (4 * m + 8) * (16 * z₀ ^ 2 * val n m z w) := by
  rw [Φ_apply, hf, multiplier_scale, map_smul, norm_smul, norm_smul, mul_pow, mul_pow, rank_one_norm hn hq, norm_pow, Complex.norm_real, ← pow_mul,
    show (2 * m + 4) * 2 = 2 * (2 * m + 4) by ring, pow_mul, Real.norm_eq_abs, sq_abs, ← pow_mul]
  ring

#print axioms point_plane
#print axioms rank_one_norm
#print axioms rank_one_norm_zw
#print axioms core_norm
end
end FCP.MixedTransport
