import SecCompare
/-! LOCAL CANDIDATE, not qualified. Kernel comparison of the `v` lists of the sections with the frozen rows, 256 ordered pairs. -/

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

theorem v01 : agV (0, 1) = true := by decide +kernel
theorem v02 : agV (0, 2) = true := by decide +kernel
theorem v03 : agV (0, 3) = true := by decide +kernel
theorem v04 : agV (0, 4) = true := by decide +kernel
theorem v05 : agV (0, 5) = true := by decide +kernel
theorem v06 : agV (0, 6) = true := by decide +kernel
theorem v07 : agV (0, 7) = true := by decide +kernel
theorem v08 : agV (0, 8) = true := by decide +kernel
theorem v11 : agV (1, 1) = true := by decide +kernel
theorem v12 : agV (1, 2) = true := by decide +kernel
theorem v13 : agV (1, 3) = true := by decide +kernel
theorem v14 : agV (1, 4) = true := by decide +kernel
theorem v15 : agV (1, 5) = true := by decide +kernel
theorem v16 : agV (1, 6) = true := by decide +kernel
theorem v17 : agV (1, 7) = true := by decide +kernel
theorem v18 : agV (1, 8) = true := by decide +kernel
theorem agV_all {l : ℕ × ℕ} (h : l ∈ secs) : agV l = true := by
  rcases sec_cases l h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exacts [v01, v02, v03, v04, v05, v06, v07, v08, v11, v12, v13, v14, v15, v16, v17, v18]

#print axioms agV_all
end
end FCP.DirTables
