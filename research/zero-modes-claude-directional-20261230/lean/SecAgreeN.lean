import SecCompare
/-! LOCAL CANDIDATE, not qualified. Kernel comparison of the `ν` lists of the sections with the frozen rows, 256 ordered pairs. -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace FCP.DirTables
noncomputable section
open Finset OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ReducedTrial FCP.FieldPackage FCP.LiteralGenerators FCP.MatField FCP.LineRule FCP.WardDiag FCP.PairCov
open FCP.PureRecords FCP.MixedRecords FCP.HigherMoments FCP.InvariantPowers FCP.SeedMoments FCP.PotOp FCP.CoreShape FCP.QuarticForm FCP.DiagonalForm FCP.SectionParity FCP.BetaParity FCP.ConsumerBridge
open FCP.BFSSFixed52NativePotentialBridge FCP.BFSSFixed52MassBridge FCP.BFSSFixed52KineticExpand FCP.BFSSFixed52KineticBridge
open FCP.BFSSFixed52PotentialBridge FCP.BFSSFixed52CorrExpand FCP.BFSSFixed52ACorr FCP.BFSSFixed52NativeAOps
open FCP.TriangleGauge (sp)
local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
local notation "MP" => pairedAlgebraData
local notation "Tnn" => FCP.BFSSFixed52NativeClifford.Tn MP

theorem n01 : agN (0, 1) = true := by decide +kernel
theorem n02 : agN (0, 2) = true := by decide +kernel
theorem n03 : agN (0, 3) = true := by decide +kernel
theorem n04 : agN (0, 4) = true := by decide +kernel
theorem n05 : agN (0, 5) = true := by decide +kernel
theorem n06 : agN (0, 6) = true := by decide +kernel
theorem n07 : agN (0, 7) = true := by decide +kernel
theorem n08 : agN (0, 8) = true := by decide +kernel
theorem n11 : agN (1, 1) = true := by decide +kernel
theorem n12 : agN (1, 2) = true := by decide +kernel
theorem n13 : agN (1, 3) = true := by decide +kernel
theorem n14 : agN (1, 4) = true := by decide +kernel
theorem n15 : agN (1, 5) = true := by decide +kernel
theorem n16 : agN (1, 6) = true := by decide +kernel
theorem n17 : agN (1, 7) = true := by decide +kernel
theorem n18 : agN (1, 8) = true := by decide +kernel
theorem agN_all {l : ℕ × ℕ} (h : l ∈ secs) : agN l = true := by
  rcases sec_cases l h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exacts [n01, n02, n03, n04, n05, n06, n07, n08, n11, n12, n13, n14, n15, n16, n17, n18]
#print axioms agN_all
end
end FCP.DirTables
