import HigherMoments
import ConsumerBridge

/-! LOCAL CANDIDATE, not qualified. All mass and Yukawa records between the ten pure-seed sections.

The sections of degree `1, 2, 3, 4, 6` (both widths) contain only rows `s^a u^b Y^p s`. `massL`, `yL` compute their
products from `HigherMoments.mcoef`; `records_agree` compares them with the frozen records for all 100 ordered pairs in
each family, including the pairs of the wrong parity, where the archive has no record and the native value is zero.
* `mass_pure`, `yukawa_pure`: the native identities with constant `N = 1`;
* `O5_mass_pure`, `O5_y_pure`: the same in the form of the O5 consumer. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace FCP.PureRecords
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ReducedTrial FCP.FieldPackage FCP.LiteralGenerators
open FCP.SeedMoments FCP.HigherMoments FCP.ConsumerBridge
open FCP.BFSSFixed52NativePotentialBridge FCP.BFSSFixed52MassBridge FCP.BFSSFixed52KineticExpand FCP.BFSSFixed52KineticBridge
open FCP.BFSSFixed52PotentialBridge FCP.BFSSFixed52CorrExpand FCP.BFSSFixed52ACorr FCP.BFSSFixed52NativeAOps

local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
local notation "MP" => pairedAlgebraData

abbrev Poly := List ((ℕ × ℕ × ℕ) × ℚ)

/-! ### Comparing coefficient lists -/
def co (L : Poly) (t : ℕ × ℕ × ℕ) : ℚ := (L.map fun r => if r.1 = t then r.2 else 0).sum
def eqv (L L' : Poly) : Bool := (L ++ L').all fun r => decide (co L r.1 = co L' r.1)

theorem ev_sum (L : Poly) (S : Finset (ℕ × ℕ × ℕ)) (h : ∀ r ∈ L, r.1 ∈ S) (x : Boson 2) : ev L x = ∑ t ∈ S, (co L t : ℝ) * emon t x := by
  induction L with
  | nil => unfold ev co; simp
  | cons r L ih =>
    have e : ev (r :: L) x = r.2 * emon r.1 x + ev L x := by unfold ev; rw [List.map_cons, List.sum_cons]
    have c (t) : (co (r :: L) t : ℝ) * emon t x = (if r.1 = t then (r.2 : ℝ) * emon t x else 0) + co L t * emon t x := by
      unfold co; rw [List.map_cons, List.sum_cons]; push_cast; split_ifs <;> ring
    rw [e, ih fun r hr => h r (List.mem_cons_of_mem _ hr)]
    simp only [c, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq S r.1 (fun t => (r.2 : ℝ) * emon t x), ite_eq_left (h r List.mem_cons_self)]
theorem ev_eqv {L L' : Poly} (h : eqv L L' = true) (x : Boson 2) : ev L x = ev L' x := by
  have m (r) (hr : r ∈ L ++ L') : r.1 ∈ ((L ++ L').map Prod.fst).toFinset := List.mem_toFinset.mpr (List.mem_map_of_mem hr)
  rw [ev_sum L _ (fun r hr => m r (List.mem_append_left _ hr)), ev_sum L' _ (fun r hr => m r (List.mem_append_right _ hr))]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  rw [of_decide_eq_true (List.all_eq_true.mp h r hr)]
theorem ev_append (L L' : Poly) (x : Boson 2) : ev (L ++ L') x = ev L x + ev L' x := by unfold ev; rw [List.map_append, List.sum_append]
theorem ev_flat {α : Type*} (A : List α) (f : α → Poly) (x : Boson 2) : ev (A.flatMap f) x = (A.map fun a => ev (f a) x).sum := by
  induction A with
  | nil => rfl
  | cons a A ih => rw [List.flatMap_cons, ev_append, ih, List.map_cons, List.sum_cons]

/-! ### Products of rows -/
/-- `c s^a u^b` times a moment. -/
def mulM (c : ℚ) (a b : ℕ) (L : Poly) : Poly := L.map fun r => ((r.1.1 + a, r.1.2.1 + b, r.1.2.2), c * r.2)
theorem ev_mulM (c : ℚ) (a b : ℕ) (L : Poly) (x : Boson 2) : ev (mulM c a b L) x = c * (‖x‖ ^ 2) ^ a * invariantU (trialCoordinates x) ^ b * ev L x := by
  unfold ev mulM
  rw [List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
  unfold emon; simp only [Function.comp_apply, pow_add]; push_cast; ring

/-- Moment of total degree `d`. -/
def md (d : ℕ) : Poly := if d % 2 = 0 then mcoef (d / 2) else []
def okd (d : ℕ) : Bool := Nat.ble 2 d && Nat.ble d 12

theorem md_eval {m n : ℕ} (hd : okd (m + n) = true ∨ (m + n) % 2 = 1) (x : Boson 2) :
    rp (originalTrialCore MP s₀ .S m x) (originalTrialCore MP s₀ .S n x) = ev (md (m + n)) x := by
  unfold md
  by_cases e : (m + n) % 2 = 0
  · rw [ite_eq_left e, mass_even (q := (m + n) / 2) (by omega)]
    rcases hd with a | a
    · unfold okd at a; rw [Bool.and_eq_true] at a
      have a1 := Nat.le_of_ble_eq_true a.1
      have a2 := Nat.le_of_ble_eq_true a.2
      exact moments (by omega) (by omega) x
    · omega
  · rw [ite_eq_right e, mass_odd (by rw [Nat.even_iff]; exact e)]; rfl

def pureRow (ρ : BFSSFixed52.Row) : Bool := decide (ρ.family = .S)

theorem row_pure {ρ : BFSSFixed52.Row} (h : ρ.family = .S) (x : Boson 2) :
    rowP MP s₀ ρ x = ((‖x‖ ^ 2) ^ ρ.sPower * invariantU (trialCoordinates x) ^ ρ.uPower) • originalTrialCore MP s₀ .S ρ.power x := by
  unfold rowP rowPolynomial; rw [h, Function.comp_apply, Function.comp_apply, FCP.LowRecords.s_norm]

/-- The ten pure sections. -/
def pureS : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (1, 1), (1, 2), (1, 3), (1, 4), (1, 6)]
theorem pure_rows : (pureS.all fun l => (FCP.ReducedTrial.rowsAt l).all fun ρ => pureRow ρ && (Nat.ble 1 ρ.power && Nat.ble ρ.power 6)) = true := by decide +kernel
theorem pure_spec {l : ℕ × ℕ} (h : l ∈ pureS) {ρ : BFSSFixed52.Row} (hρ : ρ ∈ FCP.ReducedTrial.rowsAt l) : ρ.family = .S ∧ 1 ≤ ρ.power ∧ ρ.power ≤ 6 := by
  have := List.all_eq_true.mp (List.all_eq_true.mp pure_rows l h) ρ hρ
  rw [Bool.and_eq_true, Bool.and_eq_true] at this
  exact ⟨of_decide_eq_true this.1, Nat.le_of_ble_eq_true this.2.1, Nat.le_of_ble_eq_true this.2.2⟩

theorem yv_core (m : ℕ) (x : Boson 2) : yv th x (originalTrialCore MP s₀ .S m x) = originalTrialCore MP s₀ .S (m + 1) x := by
  rw [← FieldPowers.pow_eq, ← FieldPowers.pow_eq, pow_succ', mul_apply_eq_comp, FCP.LowRecords.Y_literal]

/-- Every product of two rows. -/
theorem row_prod (e : ℕ) {ρ ρ' : BFSSFixed52.Row} (h : ρ.family = .S ∧ 1 ≤ ρ.power ∧ ρ.power ≤ 6) (h' : ρ'.family = .S ∧ 1 ≤ ρ'.power ∧ ρ'.power ≤ 6)
    (he : ρ.power + (ρ'.power + e) ≤ 13) (x : Boson 2) :
    FCP.ConsumerBridge.co ρ * FCP.ConsumerBridge.co ρ' * rp (rowP MP s₀ ρ x) (((‖x‖ ^ 2) ^ ρ'.sPower * invariantU (trialCoordinates x) ^ ρ'.uPower) • originalTrialCore MP s₀ .S (ρ'.power + e) x) =
      ev (mulM (ρ.coefficient * ρ'.coefficient : ℤ) (ρ.sPower + ρ'.sPower) (ρ.uPower + ρ'.uPower) (md (ρ.power + (ρ'.power + e)))) x := by
  rw [row_pure h.1, rp_smul_left, rp_smul_right, ev_mulM, md_eval (by
    by_cases k : (ρ.power + (ρ'.power + e)) % 2 = 1
    · exact Or.inr k
    · refine Or.inl ?_
      unfold okd; rw [Bool.and_eq_true]
      exact ⟨Nat.ble_eq_true_of_le (by omega), Nat.ble_eq_true_of_le (by omega)⟩)]
  unfold FCP.ConsumerBridge.co; push_cast; rw [pow_add, pow_add]; ring

/-- Computed products; `e = 0` for the mass, `e = 1` for the Yukawa form. -/
def prodL (e : ℕ) (l r : ℕ × ℕ) : Poly := (FCP.ReducedTrial.rowsAt l).flatMap fun ρ => (FCP.ReducedTrial.rowsAt r).flatMap fun ρ' =>
  mulM (ρ.coefficient * ρ'.coefficient : ℤ) (ρ.sPower + ρ'.sPower) (ρ.uPower + ρ'.uPower) (md (ρ.power + (ρ'.power + e)))

theorem prod_eval (e : ℕ) {l r : ℕ × ℕ} (hl : l ∈ pureS) (hr : r ∈ pureS) (he : e ≤ 1) (x : Boson 2) :
    ((FCP.ReducedTrial.rowsAt l).map fun ρ => ((FCP.ReducedTrial.rowsAt r).map fun ρ' => FCP.ConsumerBridge.co ρ * FCP.ConsumerBridge.co ρ' *
      rp (rowP MP s₀ ρ x) (((‖x‖ ^ 2) ^ ρ'.sPower * invariantU (trialCoordinates x) ^ ρ'.uPower) • originalTrialCore MP s₀ .S (ρ'.power + e) x)).sum).sum = ev (prodL e l r) x := by
  unfold prodL; rw [ev_flat]
  refine congrArg List.sum (List.map_congr_left fun ρ hρ => ?_)
  rw [ev_flat]
  refine congrArg List.sum (List.map_congr_left fun ρ' hρ' => ?_)
  have a := pure_spec hl hρ
  have b := pure_spec hr hρ'
  exact row_prod e a b (by omega) x

theorem mass_prod {l r : ℕ × ℕ} (hl : l ∈ pureS) (hr : r ∈ pureS) (x : Boson 2) : gM (sec MP s₀ l) (sec MP s₀ r) x = ev (prodL 0 l r) x := by
  rw [← prod_eval 0 hl hr (by norm_num)]
  unfold gM; rw [sec_lsum, sec_lsum, rp_list]
  refine congrArg List.sum (List.map_congr_left fun ρ _ => congrArg List.sum (List.map_congr_left fun ρ' hρ' => ?_))
  rw [row_pure (pure_spec hr hρ').1, add_zero]
theorem y_prod {l r : ℕ × ℕ} (hl : l ∈ pureS) (hr : r ∈ pureS) (x : Boson 2) : rp (sec MP s₀ l x) (yv th x (sec MP s₀ r x)) = ev (prodL 1 l r) x := by
  rw [← prod_eval 1 hl hr le_rfl]
  rw [sec_lsum, sec_lsum, yv_list, rp_list]
  refine congrArg List.sum (List.map_congr_left fun ρ _ => congrArg List.sum (List.map_congr_left fun ρ' hρ' => ?_))
  rw [row_pure (pure_spec hr hρ').1, yv_real, yv_core]

/-! ### The frozen records -/
def frzL (R : List FCP.BFSSFixed52TrialRows.Row) : Poly := R.map fun row => (row.1, row.2.2)
theorem frz_ev (recs : List (((ℕ × ℕ) × (ℕ × ℕ)) × List FCP.BFSSFixed52TrialRows.Row)) (sym : Bool) (l r : ℕ × ℕ) (x : Boson 2) :
    frz recs sym l r x = ev (frzL (look recs sym l r)) x := by
  unfold frz ev frzL; rw [List.map_map]; rfl

/-- **Coefficient agreement**, 100 ordered mass pairs and 100 ordered Yukawa pairs. -/
theorem mass_agree : (pureS.all fun l => pureS.all fun r => eqv (prodL 0 l r) (frzL (look FCP.BFSSFixed52TrialRows.rec_mass true l r))) = true := by decide +kernel
theorem y_agree : (pureS.all fun l => pureS.all fun r => eqv (prodL 1 l r) (frzL (look FCP.BFSSFixed52TrialRows.rec_y true l r))) = true := by decide +kernel
theorem agree {F : (ℕ × ℕ) → (ℕ × ℕ) → Bool} (h : (pureS.all fun l => pureS.all fun r => F l r) = true) {l r} (hl : l ∈ pureS) (hr : r ∈ pureS) : F l r = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h l hl) r hr

/-- **Mass records of the pure sections**, `N = 1`. -/
theorem mass_pure {l r : ℕ × ℕ} (hl : l ∈ pureS) (hr : r ∈ pureS) (x : Boson 2) :
    gM (sec MP s₀ l) (sec MP s₀ r) x = 1 * frz FCP.BFSSFixed52TrialRows.rec_mass true l r x := by
  rw [mass_prod hl hr, ev_eqv (agree mass_agree hl hr), frz_ev, one_mul]
/-- **One-sided Yukawa records of the pure sections**, `N = 1`. -/
theorem yukawa_pure {l r : ℕ × ℕ} (hl : l ∈ pureS) (hr : r ∈ pureS) (x : Boson 2) :
    rp (sec MP s₀ l x) (yv th x (sec MP s₀ r x)) = 1 * frz FCP.BFSSFixed52TrialRows.rec_y true l r x := by
  rw [y_prod hl hr, ev_eqv (agree y_agree hl hr), frz_ev, one_mul]

theorem pure_secs : ∀ l ∈ pureS, l ∈ secs := by decide
/-- **O5 mass premises**, 100 ordered pairs, `N = 1`. -/
theorem O5_mass_pure {l r : ℕ × ℕ} (hl : l ∈ pureS) (hr : r ∈ pureS) (x : Boson 2) :
    FCP.BFSSFixed52MassBridge.rowPair Sn Un (originalTrialCore MP s₀) l r x = 1 * FCP.BFSSFixed52MassBridge.massPoly l r x := by
  rw [rowPair_eq, massPoly_eq (pure_secs l hl) (pure_secs r hr)]; exact mass_pure hl hr x
/-- **O5 Yukawa premises**, 100 ordered pairs, `N = 1`. -/
theorem O5_y_pure {l r : ℕ × ℕ} (hl : l ∈ pureS) (hr : r ∈ pureS) (x : Boson 2) :
    rowPairY Sn Un (originalTrialCore MP s₀) Yn l r x = 1 * famPoly yPair l r x := by
  rw [rowPairY_eq, yPoly_eq (pure_secs l hl) (pure_secs r hr)]; exact yukawa_pure hl hr x

#print axioms mass_agree
#print axioms mass_pure
#print axioms yukawa_pure
#print axioms O5_mass_pure
#print axioms O5_y_pure

end
end FCP.PureRecords
