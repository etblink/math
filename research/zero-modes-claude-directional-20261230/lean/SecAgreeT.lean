import SecCompare
/-! LOCAL CANDIDATE, not qualified. Kernel comparison of the `t` lists of the sections with the frozen rows, 256 ordered pairs. -/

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

theorem t01 : agT (0, 1) = true := by decide +kernel
theorem t02 : agT (0, 2) = true := by decide +kernel
theorem t03 : agT (0, 3) = true := by decide +kernel
theorem t04 : agT (0, 4) = true := by decide +kernel
theorem t05 : agT (0, 5) = true := by decide +kernel
theorem t06 : agT (0, 6) = true := by decide +kernel
theorem t07 : agT (0, 7) = true := by decide +kernel
theorem t08 : agT (0, 8) = true := by decide +kernel
theorem t11 : agT (1, 1) = true := by decide +kernel
theorem t12 : agT (1, 2) = true := by decide +kernel
theorem t13 : agT (1, 3) = true := by decide +kernel
theorem t14 : agT (1, 4) = true := by decide +kernel
theorem t15 : agT (1, 5) = true := by decide +kernel
theorem t16 : agT (1, 6) = true := by decide +kernel
theorem t17 : agT (1, 7) = true := by decide +kernel
theorem t18 : agT (1, 8) = true := by decide +kernel
theorem agT_all {l : ℕ × ℕ} (h : l ∈ secs) : agT l = true := by
  rcases sec_cases l h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exacts [t01, t02, t03, t04, t05, t06, t07, t08, t11, t12, t13, t14, t15, t16, t17, t18]
#print axioms agT_all
end
end FCP.DirTables
