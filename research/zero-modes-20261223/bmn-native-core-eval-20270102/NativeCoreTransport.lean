import NativeMass
namespace FCP.BMNMassCov
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData
open scoped BigOperators
variable {N : ℕ}
theorem native_deformed_covariance (M : AlgebraData N) (S : GammaMatrix) (t : ℝ)
    (W : Module.End ℂ (SmoothCore N)) (U : Module.End ℂ (Fermion N)) (P : Boson N → Boson N)
    (hg : ∀ i, S.map Complex.ofReal * (M.gamma i).map Complex.ofReal =
      (∑ j, ((rotation t j i : ℝ) : ℂ) • (M.gamma j).map Complex.ofReal) * S.map Complex.ofReal)
    (hq : ∀ c b f, W (M.fermionAction b c f) =
      ∑ n, (S n b : ℂ) • M.fermionAction n c (W f))
    (hp : ∀ y i c, P y (i,c) = pullCoord (rotation t) (fun k => y (k,c)) i)
    (hw : ∀ y f, W f y = U (f (P y)))
    (hQ : ∀ a f, W (M.charge a f) =
      ∑ n, (S n a : ℂ) • M.charge n (W f))
    (r : ℝ) (a : SpinIndex) (f : SmoothCore N) :
    W (M.charge a f + (r : ℂ) • nativeOrdered M a f) =
      ∑ n, (S n a : ℂ) •
        (M.charge n (W f) + (r : ℂ) • nativeOrdered M n (W f)) := by
  have hqr : ∀ c b f, W (M.fermionAction b c f) =
      ∑ n, S n b • M.fermionAction n c (W f) := by
    simpa only [Complex.coe_smul] using hq
  have hQr : ∀ a f, W (M.charge a f) =
      ∑ n, S n a • M.charge n (W f) := by
    simpa only [Complex.coe_smul] using hQ
  have h := public_theta_transport M.gamma S t (U.restrictScalars ℝ)
    (fun c b f => M.fermionAction b c f)
    (fun y i c => y (i,c)) P (fun y => (evalC y).restrictScalars ℝ)
    (W.restrictScalars ℝ) (fun a f => nativeOrdered M a f) (fun a f => M.charge a f)
    (gamma_real M.gamma S t hg) hqr hp hw (native_mass_eval M)
    (fun f h he => DFunLike.ext _ _ he) hQr r a f
  simpa only [Complex.coe_smul, LinearMap.restrictScalars_apply] using h
#print axioms native_deformed_covariance
end
end FCP.BMNMassCov
