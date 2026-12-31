import MixedMoments

/-! LOCAL CANDIDATE, not qualified. Every mass and one-sided Yukawa record of the FIXED52 trial, all sixteen sections.

`mdF f g t` collects the inner products of the literal cores for the three families. `prodF` computes the products of the
rows of two sections, for all 256 ordered pairs, and the kernel compares them with the frozen records (`agM_all`,
`agY_all`), wrong parities included. **`O5_mass_all`, `O5_y_all`**: the premises of the O5 consumer with `N = 1`. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace FCP.MixedRecords
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ReducedTrial FCP.FieldPackage FCP.LiteralGenerators
open FCP.SeedMoments FCP.HigherMoments FCP.ConsumerBridge FCP.PureRecords FCP.CoreShape FCP.MixedMoments
open FCP.BFSSFixed52NativePotentialBridge FCP.BFSSFixed52MassBridge FCP.BFSSFixed52KineticExpand FCP.BFSSFixed52KineticBridge
open FCP.BFSSFixed52PotentialBridge FCP.BFSSFixed52CorrExpand FCP.BFSSFixed52ACorr FCP.BFSSFixed52NativeAOps

local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
local notation "MP" => pairedAlgebraData

/-! ### The table of inner products -/
/-- Inner product of two cores with total power `t`. -/
def mdF : Family → Family → ℕ → Poly
  | .S, .S, t => if t % 2 = 0 then (if t ≤ 12 then mcoef (t / 2) else mxSS t) else []
  | .S, .Phi, t => mxSP t
  | .Phi, .S, t => mxSP t
  | .S, .H3, t => mxSH t
  | .H3, .S, t => mxSH t
  | .Phi, .Phi, t => mxPP t
  | .Phi, .H3, t => mxPH t
  | .H3, .Phi, t => mxPH t
  | .H3, .H3, t => mxHH t
def okF : Family → Family → ℕ → Bool
  | .S, .S, t => Nat.ble 2 t && Nat.ble t 17
  | .S, _, t => Nat.ble t 14
  | _, .S, t => Nat.ble t 14
  | _, _, t => Nat.ble t 11

theorem oddF {f g : Family} {t : ℕ} (h : ¬ Even ((t + f.degree) + (0 + g.degree))) (x : Boson 2) : cform f t g 0 x = ev [] x := cform_odd f t g 0 h x
theorem ssF (t : ℕ) (h1 : 2 ≤ t) (h2 : t ≤ 17) (x : Boson 2) : cform .S t .S 0 x = ev (mdF .S .S t) x := by
  by_cases h : t ≤ 12
  · have := md_eval (m := t) (n := 0) (by
      by_cases k : (t + 0) % 2 = 1
      · exact Or.inr k
      · left; unfold okd; rw [Bool.and_eq_true]; exact ⟨Nat.ble_eq_true_of_le (by omega), Nat.ble_eq_true_of_le (by omega)⟩) x
    unfold md at this
    change _ = ev (if t % 2 = 0 then (if t ≤ 12 then mcoef (t / 2) else mxSS t) else []) x
    rw [ite_eq_left h]; exact this
  · have : t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact oddF (by decide) x
    · exact m_SS_14 x
    · exact oddF (by decide) x
    · exact m_SS_16 x
    · exact oddF (by decide) x
theorem spF (t : ℕ) (h : t ≤ 14) (x : Boson 2) : cform .S t .Phi 0 x = ev (mxSP t) x :=
  match t, h with
  | 0, _ => oddF (f := .S) (g := .Phi) (t := 0) (by decide) x
  | 1, _ => m_SP_1 x
  | 2, _ => oddF (f := .S) (g := .Phi) (t := 2) (by decide) x
  | 3, _ => m_SP_3 x
  | 4, _ => oddF (f := .S) (g := .Phi) (t := 4) (by decide) x
  | 5, _ => m_SP_5 x
  | 6, _ => oddF (f := .S) (g := .Phi) (t := 6) (by decide) x
  | 7, _ => m_SP_7 x
  | 8, _ => oddF (f := .S) (g := .Phi) (t := 8) (by decide) x
  | 9, _ => m_SP_9 x
  | 10, _ => oddF (f := .S) (g := .Phi) (t := 10) (by decide) x
  | 11, _ => m_SP_11 x
  | 12, _ => oddF (f := .S) (g := .Phi) (t := 12) (by decide) x
  | 13, _ => m_SP_13 x
  | 14, _ => oddF (f := .S) (g := .Phi) (t := 14) (by decide) x
  | n + 15, h => absurd h (by omega)
theorem shF (t : ℕ) (h : t ≤ 14) (x : Boson 2) : cform .S t .H3 0 x = ev (mxSH t) x :=
  match t, h with
  | 0, _ => oddF (f := .S) (g := .H3) (t := 0) (by decide) x
  | 1, _ => m_SH_1 x
  | 2, _ => oddF (f := .S) (g := .H3) (t := 2) (by decide) x
  | 3, _ => m_SH_3 x
  | 4, _ => oddF (f := .S) (g := .H3) (t := 4) (by decide) x
  | 5, _ => m_SH_5 x
  | 6, _ => oddF (f := .S) (g := .H3) (t := 6) (by decide) x
  | 7, _ => m_SH_7 x
  | 8, _ => oddF (f := .S) (g := .H3) (t := 8) (by decide) x
  | 9, _ => m_SH_9 x
  | 10, _ => oddF (f := .S) (g := .H3) (t := 10) (by decide) x
  | 11, _ => m_SH_11 x
  | 12, _ => oddF (f := .S) (g := .H3) (t := 12) (by decide) x
  | 13, _ => m_SH_13 x
  | 14, _ => oddF (f := .S) (g := .H3) (t := 14) (by decide) x
  | n + 15, h => absurd h (by omega)
theorem ppF (t : ℕ) (h : t ≤ 11) (x : Boson 2) : cform .Phi t .Phi 0 x = ev (mxPP t) x :=
  match t, h with
  | 0, _ => m_PP_0 x
  | 1, _ => oddF (f := .Phi) (g := .Phi) (t := 1) (by decide) x
  | 2, _ => m_PP_2 x
  | 3, _ => oddF (f := .Phi) (g := .Phi) (t := 3) (by decide) x
  | 4, _ => m_PP_4 x
  | 5, _ => oddF (f := .Phi) (g := .Phi) (t := 5) (by decide) x
  | 6, _ => m_PP_6 x
  | 7, _ => oddF (f := .Phi) (g := .Phi) (t := 7) (by decide) x
  | 8, _ => m_PP_8 x
  | 9, _ => oddF (f := .Phi) (g := .Phi) (t := 9) (by decide) x
  | 10, _ => m_PP_10 x
  | 11, _ => oddF (f := .Phi) (g := .Phi) (t := 11) (by decide) x
  | n + 12, h => absurd h (by omega)
theorem phF (t : ℕ) (h : t ≤ 11) (x : Boson 2) : cform .Phi t .H3 0 x = ev (mxPH t) x :=
  match t, h with
  | 0, _ => m_PH_0 x
  | 1, _ => oddF (f := .Phi) (g := .H3) (t := 1) (by decide) x
  | 2, _ => m_PH_2 x
  | 3, _ => oddF (f := .Phi) (g := .H3) (t := 3) (by decide) x
  | 4, _ => m_PH_4 x
  | 5, _ => oddF (f := .Phi) (g := .H3) (t := 5) (by decide) x
  | 6, _ => m_PH_6 x
  | 7, _ => oddF (f := .Phi) (g := .H3) (t := 7) (by decide) x
  | 8, _ => m_PH_8 x
  | 9, _ => oddF (f := .Phi) (g := .H3) (t := 9) (by decide) x
  | 10, _ => m_PH_10 x
  | 11, _ => oddF (f := .Phi) (g := .H3) (t := 11) (by decide) x
  | n + 12, h => absurd h (by omega)
theorem hhF (t : ℕ) (h : t ≤ 11) (x : Boson 2) : cform .H3 t .H3 0 x = ev (mxHH t) x :=
  match t, h with
  | 0, _ => m_HH_0 x
  | 1, _ => oddF (f := .H3) (g := .H3) (t := 1) (by decide) x
  | 2, _ => m_HH_2 x
  | 3, _ => oddF (f := .H3) (g := .H3) (t := 3) (by decide) x
  | 4, _ => m_HH_4 x
  | 5, _ => oddF (f := .H3) (g := .H3) (t := 5) (by decide) x
  | 6, _ => m_HH_6 x
  | 7, _ => oddF (f := .H3) (g := .H3) (t := 7) (by decide) x
  | 8, _ => m_HH_8 x
  | 9, _ => oddF (f := .H3) (g := .H3) (t := 9) (by decide) x
  | 10, _ => m_HH_10 x
  | 11, _ => oddF (f := .H3) (g := .H3) (t := 11) (by decide) x
  | n + 12, h => absurd h (by omega)

/-- **The table is correct.** -/
theorem mdF_eval {f g : Family} {p q : ℕ} (h : okF f g (p + q) = true) (x : Boson 2) : cform f p g q x = ev (mdF f g (p + q)) x := by
  have sw : ∀ f g : Family, cform f p g q x = cform g (p + q) f 0 x := fun f g => by rw [cform_comm, cform_sum, add_comm]
  match f, g with
  | .S, .S => rw [cform_sum]; exact ssF _ (Nat.le_of_ble_eq_true ((Bool.and_eq_true _ _).mp h).1) (Nat.le_of_ble_eq_true ((Bool.and_eq_true _ _).mp h).2) x
  | .S, .Phi => rw [cform_sum]; exact spF _ (Nat.le_of_ble_eq_true h) x
  | .S, .H3 => rw [cform_sum]; exact shF _ (Nat.le_of_ble_eq_true h) x
  | .Phi, .S => rw [sw]; exact spF _ (Nat.le_of_ble_eq_true h) x
  | .H3, .S => rw [sw]; exact shF _ (Nat.le_of_ble_eq_true h) x
  | .Phi, .Phi => rw [cform_sum]; exact ppF _ (Nat.le_of_ble_eq_true h) x
  | .Phi, .H3 => rw [cform_sum]; exact phF _ (Nat.le_of_ble_eq_true h) x
  | .H3, .Phi => rw [sw]; exact phF _ (Nat.le_of_ble_eq_true h) x
  | .H3, .H3 => rw [cform_sum]; exact hhF _ (Nat.le_of_ble_eq_true h) x

/-! ### Products of rows -/
theorem row_any (ρ : BFSSFixed52.Row) (x : Boson 2) :
    rowP MP s₀ ρ x = ((‖x‖ ^ 2) ^ ρ.sPower * invariantU (trialCoordinates x) ^ ρ.uPower) • originalTrialCore MP s₀ ρ.family ρ.power x := by
  unfold rowP rowPolynomial; rw [Function.comp_apply, Function.comp_apply, FCP.LowRecords.s_norm]

theorem row_prodF (e : ℕ) {ρ ρ' : BFSSFixed52.Row} (h : okF ρ.family ρ'.family (ρ.power + (ρ'.power + e)) = true) (x : Boson 2) :
    FCP.ConsumerBridge.co ρ * FCP.ConsumerBridge.co ρ' * rp (rowP MP s₀ ρ x) (((‖x‖ ^ 2) ^ ρ'.sPower * invariantU (trialCoordinates x) ^ ρ'.uPower) • originalTrialCore MP s₀ ρ'.family (ρ'.power + e) x) =
      ev (mulM (ρ.coefficient * ρ'.coefficient : ℤ) (ρ.sPower + ρ'.sPower) (ρ.uPower + ρ'.uPower) (mdF ρ.family ρ'.family (ρ.power + (ρ'.power + e)))) x := by
  rw [row_any, rp_smul_left, rp_smul_right, ev_mulM, ← mdF_eval h]
  unfold FCP.ConsumerBridge.co cform; push_cast; rw [pow_add, pow_add]; ring

/-- Computed products; `e = 0` for the mass, `e = 1` for the Yukawa form. -/
def prodF (e : ℕ) (l r : ℕ × ℕ) : Poly := (FCP.ReducedTrial.rowsAt l).flatMap fun ρ => (FCP.ReducedTrial.rowsAt r).flatMap fun ρ' =>
  mulM (ρ.coefficient * ρ'.coefficient : ℤ) (ρ.sPower + ρ'.sPower) (ρ.uPower + ρ'.uPower) (mdF ρ.family ρ'.family (ρ.power + (ρ'.power + e)))
/-- All powers are inside the table. -/
def okP (e : ℕ) (l r : ℕ × ℕ) : Bool := (FCP.ReducedTrial.rowsAt l).all fun ρ => (FCP.ReducedTrial.rowsAt r).all fun ρ' => okF ρ.family ρ'.family (ρ.power + (ρ'.power + e))
theorem okP_all : (secs.all fun l => secs.all fun r => okP 0 l r && okP 1 l r) = true := by decide +kernel

theorem prodF_eval (e : ℕ) {l r : ℕ × ℕ} (h : okP e l r = true) (x : Boson 2) :
    ((FCP.ReducedTrial.rowsAt l).map fun ρ => ((FCP.ReducedTrial.rowsAt r).map fun ρ' => FCP.ConsumerBridge.co ρ * FCP.ConsumerBridge.co ρ' *
      rp (rowP MP s₀ ρ x) (((‖x‖ ^ 2) ^ ρ'.sPower * invariantU (trialCoordinates x) ^ ρ'.uPower) • originalTrialCore MP s₀ ρ'.family (ρ'.power + e) x)).sum).sum = ev (prodF e l r) x := by
  unfold prodF; rw [ev_flat]
  refine congrArg List.sum (List.map_congr_left fun ρ hρ => ?_)
  rw [ev_flat]
  exact congrArg List.sum (List.map_congr_left fun ρ' hρ' => row_prodF e (List.all_eq_true.mp (List.all_eq_true.mp h ρ hρ) ρ' hρ') x)

theorem yv_any (f : Family) (m : ℕ) (x : Boson 2) : yv th x (originalTrialCore MP s₀ f m x) = originalTrialCore MP s₀ f (m + 1) x := FCP.SectionParity.yv_fam f m x

theorem mass_prodF {l r : ℕ × ℕ} (h : okP 0 l r = true) (x : Boson 2) : gM (sec MP s₀ l) (sec MP s₀ r) x = ev (prodF 0 l r) x := by
  rw [← prodF_eval 0 h]
  unfold gM; rw [sec_lsum, sec_lsum, rp_list]
  refine congrArg List.sum (List.map_congr_left fun ρ _ => congrArg List.sum (List.map_congr_left fun ρ' _ => ?_))
  rw [row_any ρ', add_zero]
theorem y_prodF {l r : ℕ × ℕ} (h : okP 1 l r = true) (x : Boson 2) : rp (sec MP s₀ l x) (yv th x (sec MP s₀ r x)) = ev (prodF 1 l r) x := by
  rw [← prodF_eval 1 h]
  rw [sec_lsum, sec_lsum, yv_list, rp_list]
  refine congrArg List.sum (List.map_congr_left fun ρ _ => congrArg List.sum (List.map_congr_left fun ρ' _ => ?_))
  rw [row_any ρ', yv_real, yv_any]

/-! ### The frozen records -/
/-- Exponents `(a, b, c)` with `a + 2 b + 3 c = n`. -/
def mons (n : ℕ) : List (ℕ × ℕ × ℕ) := (List.range (n / 3 + 1)).flatMap fun c => (List.range ((n - 3 * c) / 2 + 1)).map fun b => (n - 3 * c - 2 * b, b, c)
/-- Equality of coefficient lists on given exponents. -/
def eqS (S : List (ℕ × ℕ × ℕ)) (L L' : Poly) : Bool := (S.all fun t => decide (co L t = co L' t)) && ((L.all fun r => S.elem r.1) && L'.all fun r => S.elem r.1)
theorem ev_eqS {S : List (ℕ × ℕ × ℕ)} {L L' : Poly} (h : eqS S L L' = true) (x : Boson 2) : ev L x = ev L' x := by
  unfold eqS at h; rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have m (A : Poly) (hA : (A.all fun r => S.elem r.1) = true) : ∀ r ∈ A, r.1 ∈ S.toFinset := fun r hr => List.mem_toFinset.mpr (List.elem_iff.mp (List.all_eq_true.mp hA r hr))
  rw [ev_sum L _ (m L h.2.1), ev_sum L' _ (m L' h.2.2)]
  exact Finset.sum_congr rfl fun t ht => by rw [of_decide_eq_true (List.all_eq_true.mp h.1 t (List.mem_toFinset.mp ht))]
/-- One left section against all right sections. -/
def agM (l : ℕ × ℕ) : Bool := secs.all fun r => eqS (mons ((l.2 + r.2) / 2)) (prodF 0 l r) (frzL (look FCP.BFSSFixed52TrialRows.rec_mass true l r))
def agY (l : ℕ × ℕ) : Bool := secs.all fun r => eqS (mons ((l.2 + r.2 + 1) / 2)) (prodF 1 l r) (frzL (look FCP.BFSSFixed52TrialRows.rec_y true l r))
theorem m01 : agM (0, 1) = true := by decide +kernel
theorem y01 : agY (0, 1) = true := by decide +kernel
theorem m02 : agM (0, 2) = true := by decide +kernel
theorem y02 : agY (0, 2) = true := by decide +kernel
theorem m03 : agM (0, 3) = true := by decide +kernel
theorem y03 : agY (0, 3) = true := by decide +kernel
theorem m04 : agM (0, 4) = true := by decide +kernel
theorem y04 : agY (0, 4) = true := by decide +kernel
theorem m05 : agM (0, 5) = true := by decide +kernel
theorem y05 : agY (0, 5) = true := by decide +kernel
theorem m06 : agM (0, 6) = true := by decide +kernel
theorem y06 : agY (0, 6) = true := by decide +kernel
theorem m07 : agM (0, 7) = true := by decide +kernel
theorem y07 : agY (0, 7) = true := by decide +kernel
theorem m08 : agM (0, 8) = true := by decide +kernel
theorem y08 : agY (0, 8) = true := by decide +kernel
theorem m11 : agM (1, 1) = true := by decide +kernel
theorem y11 : agY (1, 1) = true := by decide +kernel
theorem m12 : agM (1, 2) = true := by decide +kernel
theorem y12 : agY (1, 2) = true := by decide +kernel
theorem m13 : agM (1, 3) = true := by decide +kernel
theorem y13 : agY (1, 3) = true := by decide +kernel
theorem m14 : agM (1, 4) = true := by decide +kernel
theorem y14 : agY (1, 4) = true := by decide +kernel
theorem m15 : agM (1, 5) = true := by decide +kernel
theorem y15 : agY (1, 5) = true := by decide +kernel
theorem m16 : agM (1, 6) = true := by decide +kernel
theorem y16 : agY (1, 6) = true := by decide +kernel
theorem m17 : agM (1, 7) = true := by decide +kernel
theorem y17 : agY (1, 7) = true := by decide +kernel
theorem m18 : agM (1, 8) = true := by decide +kernel
theorem y18 : agY (1, 8) = true := by decide +kernel
theorem sec_cases : ∀ l ∈ secs, l = (0, 1) ∨ l = (0, 2) ∨ l = (0, 3) ∨ l = (0, 4) ∨ l = (0, 5) ∨ l = (0, 6) ∨ l = (0, 7) ∨ l = (0, 8) ∨ l = (1, 1) ∨ l = (1, 2) ∨ l = (1, 3) ∨ l = (1, 4) ∨ l = (1, 5) ∨ l = (1, 6) ∨ l = (1, 7) ∨ l = (1, 8) := by decide
/-- **Coefficient agreement**, 256 ordered mass pairs. -/
theorem agM_all {l : ℕ × ℕ} (h : l ∈ secs) : agM l = true := by
  rcases sec_cases l h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exacts [m01, m02, m03, m04, m05, m06, m07, m08, m11, m12, m13, m14, m15, m16, m17, m18]
/-- **Coefficient agreement**, 256 ordered Yukawa pairs. -/
theorem agY_all {l : ℕ × ℕ} (h : l ∈ secs) : agY l = true := by
  rcases sec_cases l h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exacts [y01, y02, y03, y04, y05, y06, y07, y08, y11, y12, y13, y14, y15, y16, y17, y18]

theorem agreeF {F : (ℕ × ℕ) → (ℕ × ℕ) → Bool} (h : (secs.all fun l => secs.all fun r => F l r) = true) {l r} (hl : l ∈ secs) (hr : r ∈ secs) : F l r = true :=
  List.all_eq_true.mp (List.all_eq_true.mp h l hl) r hr
theorem okP_get {l r : ℕ × ℕ} (hl : l ∈ secs) (hr : r ∈ secs) : okP 0 l r = true ∧ okP 1 l r = true := (Bool.and_eq_true _ _).mp (agreeF okP_all hl hr)

/-- **Mass records of all sections**, `N = 1`. -/
theorem mass_all_sections {l r : ℕ × ℕ} (hl : l ∈ secs) (hr : r ∈ secs) (x : Boson 2) :
    gM (sec MP s₀ l) (sec MP s₀ r) x = 1 * frz FCP.BFSSFixed52TrialRows.rec_mass true l r x := by
  rw [mass_prodF (okP_get hl hr).1, ev_eqS (List.all_eq_true.mp (agM_all hl) r hr), frz_ev, one_mul]
/-- **One-sided Yukawa records of all sections**, `N = 1`. -/
theorem yukawa_all_sections {l r : ℕ × ℕ} (hl : l ∈ secs) (hr : r ∈ secs) (x : Boson 2) :
    rp (sec MP s₀ l x) (yv th x (sec MP s₀ r x)) = 1 * frz FCP.BFSSFixed52TrialRows.rec_y true l r x := by
  rw [y_prodF (okP_get hl hr).2, ev_eqS (List.all_eq_true.mp (agY_all hl) r hr), frz_ev, one_mul]

/-- **O5 mass premises**, all 256 ordered pairs, `N = 1`. -/
theorem O5_mass_all {l r : ℕ × ℕ} (hl : l ∈ secs) (hr : r ∈ secs) (x : Boson 2) :
    FCP.BFSSFixed52MassBridge.rowPair Sn Un (originalTrialCore MP s₀) l r x = 1 * FCP.BFSSFixed52MassBridge.massPoly l r x := by
  rw [rowPair_eq, massPoly_eq hl hr]; exact mass_all_sections hl hr x
/-- **O5 Yukawa premises**, all 256 ordered pairs, `N = 1`. -/
theorem O5_y_all {l r : ℕ × ℕ} (hl : l ∈ secs) (hr : r ∈ secs) (x : Boson 2) :
    rowPairY Sn Un (originalTrialCore MP s₀) Yn l r x = 1 * famPoly yPair l r x := by
  rw [rowPairY_eq, yPoly_eq hl hr]; exact yukawa_all_sections hl hr x

#print axioms agM_all
#print axioms agY_all
#print axioms mass_all_sections
#print axioms yukawa_all_sections
#print axioms O5_mass_all
#print axioms O5_y_all

end
end FCP.MixedRecords
