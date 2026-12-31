import MixedRecords

/-! LOCAL CANDIDATE, not qualified. The `β` premises with right degree one, all sixteen left sections.

`ConsumerBridge.O5_beta_of_mass` (the Ward identity) turns a mass premise into a `β` premise; `MixedRecords.O5_mass_all`
supplies the mass premises. Nothing is evaluated here. -/

namespace FCP.BetaRight
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ConsumerBridge
open FCP.BFSSFixed52NativePotentialBridge FCP.BFSSFixed52KineticBridge FCP.BFSSFixed52CorrExpand FCP.BFSSFixed52ACorr FCP.BFSSFixed52NativeAOps

local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
local notation "MP" => pairedAlgebraData

/-- **O5 `β` premises with right degree one**, 32 ordered pairs, `N = 1`. -/
theorem O5_beta_right_one {l r : ℕ × ℕ} (hl : l ∈ secs) (hr : r ∈ DegreeOne.degOne) (x : Boson 2) :
    betaR Sn Un (originalTrialCore MP s₀) Btn l r x = 2 * 1 * rowsScal (betaRows l r) x :=
  O5_beta_of_mass hl hr (FCP.MixedRecords.O5_mass_all hl ((by decide : ∀ r ∈ DegreeOne.degOne, r ∈ secs) r hr) x)

/-- The pairs that were open: left degree 5 or 7. -/
def newPairs : List ((ℕ × ℕ) × (ℕ × ℕ)) := [((0, 5), (0, 1)), ((0, 5), (1, 1)), ((1, 5), (0, 1)), ((1, 5), (1, 1)), ((0, 7), (0, 1)), ((0, 7), (1, 1)), ((1, 7), (0, 1)), ((1, 7), (1, 1))]
theorem new_ok : ∀ p ∈ newPairs, p.1 ∈ secs ∧ p.2 ∈ DegreeOne.degOne := by decide
/-- The eight additional pairs. -/
theorem O5_beta_new {p : (ℕ × ℕ) × (ℕ × ℕ)} (h : p ∈ newPairs) (x : Boson 2) :
    betaR Sn Un (originalTrialCore MP s₀) Btn p.1 p.2 x = 2 * 1 * rowsScal (betaRows p.1 p.2) x :=
  O5_beta_right_one (new_ok p h).1 (new_ok p h).2 x

#print axioms O5_beta_right_one
#print axioms O5_beta_new
end FCP.BetaRight
