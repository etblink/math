import BMNAngularSquare
set_option autoImplicit false
namespace FCP.BMNMassCore
noncomputable section
open OAI.BFSSQuantum FCP.BMNR1 FCP.BFSSSU2PhysicalDomainL6G3
variable {N : ℕ}

def rSum (k : Fin 3) : ℝ := rCoeff k 0 1 + rCoeff k 3 4 + rCoeff k 5 6 + rCoeff k 7 8

theorem rSum_eq (k : Fin 3) : rSum k = ![-1,-5,3] k := by
  unfold rSum rCoeff
  fin_cases k <;> norm_num [planeCoeff]

theorem angular_common_action (M : AlgebraData N) (k : Fin 3) (f : SmoothCore N)
    (Jf : SmoothCore N)
    (h01 : paperJ M 0 1 f = Jf) (h34 : paperJ M 3 4 f = Jf)
    (h56 : paperJ M 5 6 f = Jf) (h78 : paperJ M 7 8 f = Jf) :
    angularTerm M k f = (rSum k : ℂ) • Jf := by
  simp only [angularTerm, LinearMap.add_apply, LinearMap.smul_apply, h01, h34, h56, h78,
    rSum, Complex.ofReal_add, add_smul]

/-- The literal common mass term is independent of k. The massless
square equality and agreement of angular actions are explicit premises.
No identification of gauge- or torus-fixed subspaces is asserted here. -/
theorem three_square_actions (M : AlgebraData N) (hG : ∀ i, M.gamma i = G i)
    (h m : ℝ) (f C Jf : SmoothCore N)
    (hQ : ∀ k, (masslessH M k h * masslessH M k h) f = C)
    (h01 : paperJ M 0 1 f = Jf) (h34 : paperJ M 3 4 f = Jf)
    (h56 : paperJ M 5 6 f = Jf) (h78 : paperJ M 7 8 f = Jf) :
    ∀ k, (massiveHM M k h m * massiveHM M k h m) f =
      C + commonMass M h m f + (m : ℂ) • ((![-1,-5,3] k : ℝ) : ℂ) • Jf := by
  intro k
  rw [massiveHM_square M hG]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, hQ,
    angular_common_action M k f Jf h01 h34 h56 h78, rSum_eq]

#print axioms rSum_eq
#print axioms angular_common_action
#print axioms three_square_actions
