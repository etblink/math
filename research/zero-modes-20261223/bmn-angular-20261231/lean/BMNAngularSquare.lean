import BMNAngular
set_option autoImplicit false
namespace FCP.BMNMassCore
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.CoreRotation FCP.BMNR1
open FCP.BFSSSU2PhysicalDomainL6G3 FCP.BMNMassAlgebra
variable {N : ℕ}

-- Paper convention: x_j p_i - x_i p_j plus the fermion term of opposite sign.
def paperJ (M : AlgebraData N) (i j : Axis) : SourceEnd N := -CoreRotation.rotation M i j

def angularTerm (M : AlgebraData N) (k : Fin 3) : SourceEnd N :=
    (rCoeff k 0 1 : ℂ) • paperJ M 0 1 +
    (rCoeff k 3 4 : ℂ) • paperJ M 3 4 +
    (rCoeff k 5 6 : ℂ) • paperJ M 5 6 +
    (rCoeff k 7 8 : ℂ) • paperJ M 7 8

theorem kinetic_angular (M : AlgebraData N) (hG : ∀ i, M.gamma i = G i) (k : Fin 3) :
    kineticOp M k * massOp M k + massOp M k * kineticOp M k =
      spinCommon M + angularTerm M k := by
  rw [kinetic_mass_core, orbital_plane, spin_plane]
  simp only [angularTerm, paperJ, rotation_eq M hG, smul_neg, smul_sub, smul_add, smul_smul]
  module

def masslessH (M : AlgebraData N) (k : Fin 3) (h : ℝ) : SourceEnd N :=
  kineticOp M k + (h : ℂ) • potentialOp M k

def massiveHM (M : AlgebraData N) (k : Fin 3) (h m : ℝ) : SourceEnd N :=
  masslessH M k h + (m : ℂ) • massOp M k

def commonMass (M : AlgebraData N) (h m : ℝ) : SourceEnd N :=
    (m : ℂ) • (spinCommon M + (-6 * (h : ℂ)) • volume M 0 1 2) +
      ((m : ℂ)^2/2) • massRadius N

theorem masslessH_one (M : AlgebraData N) (hG : ∀ i, M.gamma i = G i) (k : Fin 3) :
    masslessH M k 1 = sourceAllSpinorCharge M (unitV k) := by
  rw [charge_split M hG]
  simp [masslessH]

theorem massiveHM_one (M : AlgebraData N) (hG : ∀ i, M.gamma i = G i) (k : Fin 3) (m : ℝ) :
    massiveHM M k 1 m = massiveCharge M k m := by
  simp [massiveHM, massiveCharge, masslessH_one M hG]

theorem massless_mass_cross (M : AlgebraData N) (hG : ∀ i, M.gamma i = G i) (k : Fin 3) (h : ℝ) :
    masslessH M k h * massOp M k + massOp M k * masslessH M k h =
      spinCommon M + angularTerm M k + (-6 * (h : ℂ)) • volume M 0 1 2 := by
  unfold masslessH
  simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc]
  rw [add_add_add_comm, ← smul_add, kinetic_angular M hG, potential_evaluated M hG, smul_smul, mul_comm (h : ℂ)]

theorem massiveHM_square (M : AlgebraData N) (hG : ∀ i, M.gamma i = G i) (k : Fin 3) (h m : ℝ) :
    massiveHM M k h m * massiveHM M k h m =
      masslessH M k h * masslessH M k h + commonMass M h m + (m : ℂ) • angularTerm M k := by
  have hc := massless_mass_cross M hG k h
  unfold massiveHM commonMass
  simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, mass_square_core,
    smul_add, smul_smul]
  rw [show (m : ℂ) * ((m : ℂ) * (1/2 : ℂ)) = (m : ℂ)^2/2 by ring]
  calc
    _ = masslessH M k h * masslessH M k h + (m : ℂ) •
        (masslessH M k h * massOp M k + massOp M k * masslessH M k h) +
        ((m : ℂ)^2/2) • massRadius N := by module
    _ = _ := by rw [hc]; simp only [smul_add]; module

#print axioms kinetic_angular
#print axioms masslessH_one
#print axioms massiveHM_one
#print axioms massless_mass_cross
#print axioms massiveHM_square
