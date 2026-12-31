import CoreTB
import SecAgreeTB

/-! LOCAL CANDIDATE, not qualified. **The `τ` and `β` premises of the original O5 consumer** for all 256 ordered section pairs, with the original seed and
the common factor `N = 1`. `β` keeps the literal orientation `Re ⟪P_l, B_e ∂_e P_r⟫` and the literal factor two. -/

namespace FCP.O5Angular
open OAI.BFSSQuantum FCP.BFSSFixed52 FCP.BFSSSU2GaugeG1A FCP.ConsumerBridge
open FCP.BFSSFixed52NativePotentialBridge FCP.BFSSFixed52KineticBridge FCP.BFSSFixed52KineticExpand FCP.BFSSFixed52CorrExpand FCP.BFSSFixed52ACorr FCP.BFSSFixed52NativeAOps

local notation "s₀" => FCP.BFSSFixed52Independent.originalFixed52Seed
local notation "MP" => pairedAlgebraData

/-- **O5 `τ` premises**, all 256 ordered pairs, `N = 1`. -/
theorem O5_tau_all {l r : ℕ × ℕ} (hl : l ∈ secs) (hr : r ∈ secs) (x : Boson 2) :
    tauR Sn Un (originalTrialCore MP s₀) l r x = 1 * rowsScal (tauRows l r) x := FCP.SecTB.O5_tau_of FCP.SecTB.agTb_all FCP.CoreTB.T_every hl hr x
/-- **O5 `β` premises**, all 256 ordered pairs, `N = 1`. -/
theorem O5_beta_all {l r : ℕ × ℕ} (hl : l ∈ secs) (hr : r ∈ secs) (x : Boson 2) :
    betaR Sn Un (originalTrialCore MP s₀) Btn l r x = 2 * 1 * rowsScal (betaRows l r) x := FCP.SecTB.O5_beta_of FCP.SecTB.agTb_all FCP.CoreTB.B_every hl hr x

#print axioms O5_tau_all
#print axioms O5_beta_all
end FCP.O5Angular
