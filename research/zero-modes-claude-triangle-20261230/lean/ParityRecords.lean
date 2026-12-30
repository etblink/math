import BetaParity
import ConsumerBridge

/-! LOCAL CANDIDATE, not qualified. The parity zeros in the form of the O5 consumer.

For the 16 sections there are 128 ordered pairs of opposite and 128 of equal degree parity. `zeros_frozen`: the archive has
no `mass`, `τ`, `β` record for the first and no Yukawa record for the second kind. Together with `SectionParity` and
`BetaParity`: `O5_mass_zero`, `O5_tau_zero`, `O5_beta_zero`, `O5_y_zero`, 128 ordered pairs in each family, for every
constant `N`. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 4096

namespace FCP.ParityRecords
noncomputable section
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ReducedTrial FCP.ConsumerBridge FCP.SectionParity FCP.BetaParity
open FCP.BFSSFixed52NativePotentialBridge FCP.BFSSFixed52MassBridge FCP.BFSSFixed52KineticExpand FCP.BFSSFixed52KineticBridge
open FCP.BFSSFixed52PotentialBridge FCP.BFSSFixed52CorrExpand FCP.BFSSFixed52ACorr FCP.BFSSFixed52NativeAOps

local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
local notation "MP" => pairedAlgebraData

def odd (l r : ℕ × ℕ) : Prop := (l.2 + r.2) % 2 = 1
instance (l r) : Decidable (odd l r) := by unfold odd; infer_instance

set_option maxRecDepth 100000 in
theorem counts : ((secs.flatMap fun l => secs.map fun r => (l, r)).filter fun p => decide (odd p.1 p.2)).length = 128 ∧ (secs.flatMap fun l => secs.map fun r => (l, r)).length = 256 := by decide +kernel
set_option maxRecDepth 100000 in
theorem zeros_frozen : (secs.all fun l => secs.all fun r => decide (if odd l r then
    (look FCP.BFSSFixed52TrialRows.rec_mass true l r).length = 0 ∧ (look FCP.BFSSFixed52TrialRows.rec_tau true l r).length = 0 ∧ (look FCP.BFSSFixed52TrialRows.rec_beta false l r).length = 0
    else (look FCP.BFSSFixed52TrialRows.rec_y true l r).length = 0)) = true := by decide +kernel

theorem frz_nil {recs} {sym : Bool} {l r : ℕ × ℕ} (h : (look recs sym l r).length = 0) (x : Boson 2) : frz recs sym l r x = 0 := by
  unfold frz; rw [List.eq_nil_of_length_eq_zero h]; rfl
theorem not_even {l r : ℕ × ℕ} (h : odd l r) : ¬ Even (l.2 + r.2) := by rw [Nat.even_iff]; unfold odd at h; omega

theorem O5_mass_zero {l r : ℕ × ℕ} (hl : l ∈ secs) (hr : r ∈ secs) (h : odd l r) (N : ℝ) (x : Boson 2) :
    rowPair Sn Un (originalTrialCore MP s₀) l r x = N * massPoly l r x := by
  have z := all_pairs zeros_frozen hl hr; rw [ite_eq_left h] at z
  rw [rowPair_eq, massPoly_eq hl hr, frz_nil z.1, mul_zero]; exact mass_parity (not_even h) x
theorem O5_tau_zero {l r : ℕ × ℕ} (hl : l ∈ secs) (hr : r ∈ secs) (h : odd l r) (N : ℝ) (x : Boson 2) :
    tauR Sn Un (originalTrialCore MP s₀) l r x = N * rowsScal (tauRows l r) x := by
  have z := all_pairs zeros_frozen hl hr; rw [ite_eq_left h] at z
  rw [tauR_eq, tau_scal hl hr, frz_nil z.2.1, mul_zero]; exact tau_parity (not_even h) x
theorem O5_beta_zero {l r : ℕ × ℕ} (hl : l ∈ secs) (hr : r ∈ secs) (h : odd l r) (N : ℝ) (x : Boson 2) :
    betaR Sn Un (originalTrialCore MP s₀) Btn l r x = 2 * N * rowsScal (betaRows l r) x := by
  have z := all_pairs zeros_frozen hl hr; rw [ite_eq_left h] at z
  rw [betaR_eq, beta_scal hl hr, frz_nil z.2.2, mul_zero]; exact beta_parity (not_even h) x
theorem O5_y_zero {l r : ℕ × ℕ} (hl : l ∈ secs) (hr : r ∈ secs) (h : ¬ odd l r) (N : ℝ) (x : Boson 2) :
    rowPairY Sn Un (originalTrialCore MP s₀) Yn l r x = N * famPoly yPair l r x := by
  have z := all_pairs zeros_frozen hl hr; rw [ite_eq_right h] at z
  rw [rowPairY_eq, yPoly_eq hl hr, frz_nil z, mul_zero]
  exact yukawa_parity (by rw [Nat.even_iff]; unfold odd at h; omega) x

#print axioms zeros_frozen
#print axioms O5_mass_zero
#print axioms O5_tau_zero
#print axioms O5_beta_zero
#print axioms O5_y_zero

end
end FCP.ParityRecords
