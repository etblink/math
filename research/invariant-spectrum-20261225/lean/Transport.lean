import Channel
import RankOne
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD45OrbitalFiniteTurns

/-! LOCAL CANDIDATE, not qualified. Obligation S4: every rank-one point is carried to `e₈ ⊗ e₀`.

`Same x y`: for every polynomial `q` the vectors `q(Y x) s` and `q(Y y) s` have the same norm. Rotations and gauge transformations give `Same`.
In space: at most nine rotations in the planes `(i, 8)`. In colour: one element, the half turn `i m·σ` about the bisector `m` of `q` and `e₀`. -/
set_option autoImplicit false

namespace FCP.Transport
noncomputable section
open OAI OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.BFSSP3AuxHardyG18HBD7 FCP.BFSSP3AuxHardyG18HBD8 FCP.FrameField Polynomial
open private planeProjection rotation_trig from OAI.MathematicalPhysics.BFSS.Contrib.Kotler.P3AuxHardyG18HBD45OrbitalFiniteTurns

local notation "G" => FCP.BFSSSU2GaugeG4J.pairedGaugeData

def Same (x y : Boson 2) : Prop := ∀ q : ℝ[X], ‖FieldPowers.Z q x‖ = ‖FieldPowers.Z q y‖

theorem Same.trans {x y z : Boson 2} (h : Same x y) (h' : Same y z) : Same x z := fun q => (h q).trans (h' q)
theorem Same.symm {x y : Boson 2} (h : Same x y) : Same y x := fun q => (h q).symm

theorem same_gauge (g : GaugeGroup 2) (x : Boson 2) : Same x ((G).boson g x) := fun q => by
  rw [← FieldPowers.Z_gauge, LinearIsometryEquiv.norm_map]

theorem same_plane (i : SpaceIndex) (hi : i ≠ 8) (t : ℝ) (x : Boson 2) : Same (orbitalPlaneIsometry i t x) x := fun q => by
  rw [← FieldPowers.Z_plane q i hi t x]
  exact ((Unitary.linearIsometryEquiv (FCP.BFSSP3AuxHardyG18G.planeUnitary pairedAlgebraData i t)).norm_map _).symm

/-! ### Space. -/

/-- The unit vector on axis `o`. -/
def axis (o : Fin 9) : Fin 9 → ℝ := fun j => if j = o then 1 else 0

theorem plane_valley (i : Fin 9) (hi : i ≠ 8) (t : ℝ) (n : Fin 9 → ℝ) (q : Fin 3 → ℝ) :
    orbitalPlaneIsometry i t (valley 1 n q) = valley 1 (fun k => if k = i then Real.cos t * n i - Real.sin t * n 8 else if k = 8 then Real.cos t * n 8 + Real.sin t * n i else n k) q := by
  ext ⟨k, C⟩
  rw [orbitalPlaneIsometry_apply]
  change ∑ l : Fin 9, realSpatialPlaneRotation i t l k * (1 * n l * q C) = 1 * _ * q C
  have h : ∀ l, realSpatialPlaneRotation i t l k = (if l = k then 1 else 0) + (Real.cos t - 1) * ((if i = l ∧ i = k then 1 else 0) + (if 8 = l ∧ 8 = k then 1 else 0)) + Real.sin t * ((if i = l ∧ 8 = k then 1 else 0) - (if 8 = l ∧ i = k then 1 else 0)) := fun l => by
    rw [rotation_trig i hi]
    unfold planeProjection realSpatialPlaneGenerator
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.single_apply, smul_eq_mul]
    ring
  have h1 : ∀ (a b : Fin 9) (f : Fin 9 → ℝ), ∑ l, (if a = l ∧ b = k then (1 : ℝ) else 0) * f l = if b = k then f a else 0 := fun a b f => by
    by_cases hb : b = k <;> simp [hb]
  have h2 : ∑ l, (if l = k then (1 : ℝ) else 0) * (1 * n l * q C) = n k * q C := by simp
  have h3 : ∑ l : Fin 9, realSpatialPlaneRotation i t l k * (1 * n l * q C) =
      ∑ l, (if l = k then (1 : ℝ) else 0) * (1 * n l * q C) + (Real.cos t - 1) * (∑ l, (if i = l ∧ i = k then (1 : ℝ) else 0) * (1 * n l * q C) + ∑ l, (if 8 = l ∧ 8 = k then (1 : ℝ) else 0) * (1 * n l * q C)) + Real.sin t * (∑ l, (if i = l ∧ 8 = k then (1 : ℝ) else 0) * (1 * n l * q C) - ∑ l, (if 8 = l ∧ i = k then (1 : ℝ) else 0) * (1 * n l * q C)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [h l]; ring
  rw [h3, h2, h1, h1, h1, h1]
  by_cases h4 : k = i
  · subst h4; simp [Ne.symm hi]; ring
  · by_cases h5 : k = 8
    · subst h5; simp [hi, h4]; ring
    · simp [h4, h5, Ne.symm h4, Ne.symm h5]

theorem exists_angle {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : ∃ t, Real.cos t = a ∧ Real.sin t = b := by
  have hz : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]; linarith
  have h0 : (⟨a, b⟩ : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  exact ⟨Complex.arg ⟨a, b⟩, by rw [Complex.cos_arg h0, hz, div_one], by rw [Complex.sin_arg, hz, div_one]⟩

/-- An angle that moves component `i` into component 8. -/
theorem exists_move (a b : ℝ) : ∃ t, Real.cos t * a - Real.sin t * b = 0 := by
  by_cases h : a = 0 ∧ b = 0
  · exact ⟨0, by rw [h.1, h.2]; ring⟩
  · have hp : 0 < a ^ 2 + b ^ 2 := by
      rcases not_and_or.mp h with h | h <;> positivity
    have hs := Real.sq_sqrt hp.le
    have h0 := (Real.sqrt_pos.mpr hp).ne'
    obtain ⟨t, h1, h2⟩ := exists_angle (a := b / Real.sqrt (a ^ 2 + b ^ 2)) (b := a / Real.sqrt (a ^ 2 + b ^ 2)) (by
      rw [div_pow, div_pow, ← add_div, hs, add_comm]; exact div_self hp.ne')
    exact ⟨t, by rw [h1, h2]; ring⟩

theorem same_axis (q : Fin 3 → ℝ) (k : ℕ) : ∀ n : Fin 9 → ℝ, ∑ i, n i ^ 2 = 1 → (∀ i : Fin 9, k ≤ i.val → i ≠ 8 → n i = 0) → Same (valley 1 n q) (valley 1 (axis 8) q) := by
  induction k with
  | zero =>
    intro n h1 h0
    have h8 : n 8 ^ 2 = 1 := by
      rw [← h1]
      exact (Finset.sum_eq_single (f := fun i => n i ^ 2) (8 : Fin 9) (fun i _ hi => by simp only [h0 i (Nat.zero_le _) hi]; ring) (fun h => absurd (Finset.mem_univ _) h)).symm
    rcases sq_eq_one_iff.mp h8 with h | h
    · have : n = axis 8 := by
        funext i; unfold axis; split_ifs with hi
        · rw [hi, h]
        · exact h0 i (Nat.zero_le _) hi
      rw [this]; exact fun _ => rfl
    · have h2 := (same_plane 0 (by decide) Real.pi (valley 1 n q)).symm
      rw [plane_valley 0 (by decide)] at h2
      have : (fun k : Fin 9 => if k = 0 then Real.cos Real.pi * n 0 - Real.sin Real.pi * n 8 else if k = 8 then Real.cos Real.pi * n 8 + Real.sin Real.pi * n 0 else n k) = axis 8 := by
        funext i; unfold axis
        by_cases hi : i = 0
        · subst hi; simp [h0 0 (Nat.zero_le _) (by decide)]
        · by_cases hi8 : i = 8
          · subst hi8; simp [h]
          · simp [hi, hi8, h0 i (Nat.zero_le _) hi8]
      rwa [this] at h2
  | succ k ih =>
    intro n h1 h0
    by_cases hk : k < 8
    · let i : Fin 9 := ⟨k, by omega⟩
      have hi : i ≠ 8 := fun e => by have := congrArg Fin.val e; simp [i] at this; omega
      obtain ⟨t, ht⟩ := exists_move (n i) (n 8)
      have h2 := (same_plane i hi t (valley 1 n q)).symm
      rw [plane_valley i hi] at h2
      refine h2.trans (ih _ ?_ ?_)
      · rw [← h1]
        have hcs := Real.sin_sq_add_cos_sq t
        have key : ∀ f : Fin 9 → ℝ, ∑ j, f j = f i + f 8 + ∑ j ∈ (Finset.univ.erase i).erase 8, f j := fun f => by
          rw [← Finset.add_sum_erase _ f (Finset.mem_univ i), ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ _⟩), add_assoc]
        rw [key, key fun j => n j ^ 2]
        congr 1
        · simp only [ite_true, Ne.symm hi, ite_false]
          linear_combination (n i ^ 2 + n 8 ^ 2) * hcs
        · refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hj
          simp [hj.1, hj.2.1]
      · intro j hj hj8
        by_cases hji : j = i
        · simp only [hji, ite_true]; exact ht
        · have : j.val ≠ k := fun e => hji (Fin.ext e)
          simp only [hji, hj8, ite_false]
          exact h0 j (by omega) hj8
    · exact ih n h1 fun i hi hi8 => absurd (Fin.ext (by have := i.isLt; change i.val = 8; omega)) hi8

/-! ### Colour. -/

/-- `i m·σ`. -/
def half (m : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I * m 2, Complex.I * m 0 + m 1; Complex.I * m 0 - m 1, -(Complex.I * m 2)]

theorem half_mem {m : Fin 3 → ℝ} (h : ∑ b, m b ^ 2 = 1) : half m ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have h' : (m 0 : ℂ) ^ 2 + (m 1 : ℂ) ^ 2 + (m 2 : ℂ) ^ 2 = 1 := by rw [Fin.sum_univ_three] at h; exact_mod_cast h
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [half, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;> ring_nf <;> simp only [Complex.I_sq] <;> linear_combination h'
  · rw [half, Matrix.det_fin_two_of]; ring_nf; simp only [Complex.I_sq]; linear_combination h'

theorem half_star (m : Fin 3 → ℝ) : (half m).conjTranspose = -half m := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [half, Matrix.conjTranspose_apply] <;> ring

theorem half_trace {m : Fin 3 → ℝ} (h : (m 0 : ℂ) ^ 2 + (m 1 : ℂ) ^ 2 + (m 2 : ℂ) ^ 2 = 1) (B A : Fin 3) :
    Matrix.trace (FCP.BFSSSU2.pauli B * (half m * FCP.BFSSSU2.pauli A * -half m)) = 2 * (2 * m B * m A - if B = A then 1 else 0) := by
  have hI := Complex.I_sq
  fin_cases B <;> fin_cases A <;>
    simp only [half, FCP.BFSSSU2.pauli, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ite_true, ite_false] <;>
    ring_nf <;> simp only [Complex.I_sq, show Complex.I ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; ring] <;> ring_nf <;>
    first | done | linear_combination 2 * h | linear_combination -2 * h

theorem half_adjoint {m : Fin 3 → ℝ} (h : ∑ b, m b ^ 2 = 1) (B A : Fin 3) : FCP.BFSSFixed52ActualCoreBinding.actualColor ⟨half m, half_mem h⟩ B A = 2 * m B * m A - if B = A then 1 else 0 := by
  have h' : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1 := by rw [← h, Fin.sum_univ_three]
  have h1 : FCP.BFSSFixed52ActualCoreBinding.actualColor ⟨half m, half_mem h⟩ B A = (Matrix.trace (FCP.BFSSSU2.normalizedPauli B * (half m * FCP.BFSSSU2.normalizedPauli A * (half m).conjTranspose))).re := rfl
  have h2 : (FCP.BFSSSU2.pauliScale : ℂ) * FCP.BFSSSU2.pauliScale = ((1 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, FCP.BFSSSU2.pauliScale_sq]
  have h3 : Matrix.trace (FCP.BFSSSU2.normalizedPauli B * (half m * FCP.BFSSSU2.normalizedPauli A * (half m).conjTranspose)) = ((1 / 2 : ℝ) : ℂ) * Matrix.trace (FCP.BFSSSU2.pauli B * (half m * FCP.BFSSSU2.pauli A * (half m).conjTranspose)) := by
    unfold FCP.BFSSSU2.normalizedPauli
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, h2, smul_eq_mul]
  have h4 := half_trace (by exact_mod_cast h') B A
  rw [h1, h3, half_star, h4]
  by_cases hBA : B = A
  · simp only [hBA, ite_true]; norm_cast; ring
  · simp only [hBA, ite_false]; norm_cast; ring

theorem same_colour (n : Fin 9 → ℝ) (q : Fin 3 → ℝ) (hq : ∑ b, q b ^ 2 = 1) (h0 : 0 ≤ q 0) : Same (valley 1 n q) (valley 1 n fun b => if b = 0 then 1 else 0) := by
  have hp : 0 < 2 * (1 + q 0) := by linarith
  have hs := Real.sq_sqrt hp.le
  have hs0 := (Real.sqrt_pos.mpr hp).ne'
  let m : Fin 3 → ℝ := fun b => (q b + if b = 0 then 1 else 0) / Real.sqrt (2 * (1 + q 0))
  have hq' : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := by rw [← hq, Fin.sum_univ_three]
  have hm : ∑ b, m b ^ 2 = 1 := by
    simp only [m, div_pow, hs, ← Finset.sum_div, Fin.sum_univ_three]
    rw [div_eq_one_iff_eq hp.ne']; simp; linarith
  have h1 := same_gauge ⟨half m, half_mem hm⟩ (valley 1 n q)
  have h2 : (G).boson ⟨half m, half_mem hm⟩ (valley 1 n q) = valley 1 n fun b => if b = 0 then 1 else 0 := by
    have hc : ∀ (i : Fin 9) (a : Fin 3), (G).boson ⟨half m, half_mem hm⟩ (valley 1 n q) (i, a) = 1 * n i * if a = 0 then 1 else 0 := fun i a => by
      refine (FCP.BFSSFixed52ActualCoreBinding.actualColor_coordinates ⟨half m, half_mem hm⟩ (valley 1 n q) i a).trans ?_
      change ∑ b : Fin 3, FCP.BFSSFixed52ActualCoreBinding.actualColor ⟨half m, half_mem hm⟩ a b * (1 * n i * q b) = _
      have h4 : 1 + q 0 ≠ 0 := by linarith
      have h3 : ∀ a b : Fin 3, 2 * m a * m b = (q a + if a = 0 then 1 else 0) * (q b + if b = 0 then 1 else 0) / (1 + q 0) := fun a b => by
        simp only [m]
        rw [mul_assoc, div_mul_div_comm, ← sq, hs, eq_div_iff h4]
        field_simp
      have h5 : ∑ b : Fin 3, FCP.BFSSFixed52ActualCoreBinding.actualColor ⟨half m, half_mem hm⟩ a b * (1 * n i * q b) = n i * ((q a + if a = 0 then 1 else 0) * (∑ b, (q b + if b = 0 then 1 else 0) * q b) / (1 + q 0) - ∑ b, (if a = b then 1 else 0) * q b) := by
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun b _ => by rw [half_adjoint hm, h3]; ring
      have h6 : ∑ b, (q b + if b = 0 then 1 else 0) * q b = 1 + q 0 := by
        rw [Fin.sum_univ_three]; simp; linarith
      have h7 : ∑ b, (if a = b then (1 : ℝ) else 0) * q b = q a := by simp
      rw [h5, h6, h7, mul_div_assoc, div_self h4]; ring
    ext ⟨i, a⟩
    exact hc i a
  rwa [h2] at h1

/-- **Every rank-one point looks like the anchor.** -/
theorem same_anchor (n : Fin 9 → ℝ) (q : Fin 3 → ℝ) (hn : ∑ i, n i ^ 2 = 1) (hq : ∑ b, q b ^ 2 = 1) : Same (valley 1 n q) anchorRay := by
  have h1 : valley 1 (axis 8) (fun b => if b = 0 then 1 else 0) = anchorRay := by
    ext ⟨i, a⟩
    change 1 * (if i = 8 then (1 : ℝ) else 0) * (if a = (0 : Fin 3) then 1 else 0) = (EuclideanSpace.single ((8 : SpaceIndex), (0 : TrialColor)) (1 : ℝ) : Boson 2) (i, a)
    rw [PiLp.single_apply]
    by_cases h : i = 8 <;> by_cases h' : a = (0 : Fin 3) <;> simp [h, h', Prod.ext_iff]
  have key : ∀ (n : Fin 9 → ℝ) (q : Fin 3 → ℝ), ∑ i, n i ^ 2 = 1 → ∑ b, q b ^ 2 = 1 → 0 ≤ q 0 → Same (valley 1 n q) anchorRay := fun n q hn hq h0 => by
    rw [← h1]
    exact (same_colour n q hq h0).trans (same_axis _ 8 n hn fun i hi hi8 => absurd (Fin.ext (by have := i.isLt; change i.val = 8; omega)) hi8)
  by_cases h0 : 0 ≤ q 0
  · exact key n q hn hq h0
  · have h2 : valley 1 n q = valley 1 (fun i => -n i) (fun b => -q b) := by
      ext ⟨i, a⟩; change 1 * n i * q a = 1 * -n i * -q a; ring
    rw [h2]
    exact key _ _ (by simpa using hn) (by simpa using hq) (by linarith)

#print axioms same_anchor
end
end FCP.Transport
