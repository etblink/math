import NamedSources
set_option autoImplicit false
namespace FCP.BMNDilation
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.BMNR1
variable {N : ℕ}
theorem named_mass (M : AlgebraData N) (hg : ∀ i, M.gamma i = G i) (k : Fin 3) :
    BMNMassCore.massOp M k = linearField M
      (fun i b => (bmnRow M.gamma (unitV k) i b : ℂ)) := by
  rw [← ordered_eq]
  have hh : bmnRow M.gamma (unitV k) = fun i => realMass i (unitV k) := by
    funext i b
    simp only [bmnRow, realMass, realT, hg, mu, weight]
    split <;> norm_num
  rw [hh]
  rfl

open FCP.BFSSSU2PhysicalDomainL6G3 FCP.CoreRotation FCP.BMNMassCore

theorem basis_kin (M : AlgebraData N) (a : SpinIndex) :
    basisK M a = ∑ r : FermionLabel N, majorana M r.1 r.2 *
      RotationAlgebra.kin M.gamma momentum a r := by
  simp only [basisK, RotationAlgebra.kin, Fintype.sum_prod_type, Finset.mul_sum,
    momentum, mul_smul_comm, smul_smul]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2
    ext c
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (f := fun c i => ∑ b : SpinIndex,
    ((M.gamma i a b : ℂ) * -Complex.I) •
      (majorana M b c * BFSSSU2PhysicalDomainL6G4A.sourceD (i,c)))]
  simp only [mul_comm _ (-Complex.I)]
  rfl

theorem named_kin (M : AlgebraData N) (hg : ∀ i, M.gamma i = G i) (k : Fin 3) :
    kineticOp M k = weightedK M (unitV k) := by
  unfold kineticOp BMNMassAlgebra.linearField BMNMassAlgebra.field weightedK
  simp only [← kinetic_coefficient_eq M hg k, basis_kin, Finset.smul_sum,
    Finset.mul_sum, mul_smul_comm]
  rw [Finset.sum_comm]

theorem named_potential (M : AlgebraData N) (hg : ∀ i, M.gamma i = G i) (k : Fin 3) :
    potentialOp M k = weightedV M (unitV k) := by
  have h := charge_split M hg k
  rw [weighted_split, named_kin M hg] at h
  exact (add_left_cancel h).symm

theorem named_transport (M : AlgebraData N) (hg : ∀ i, M.gamma i = G i)
    (k : Fin 3) (h m : ℝ) (hh : 0 < h) :
    ∃ (s : ℝ) (hs : 0 < s), s^3 = h ∧ ∀ f : SmoothCore N,
      (kineticOp M k + (h : ℂ) • potentialOp M k + (m : ℂ) • massOp M k)
        (dilate s hs f) = (s : ℂ) • dilate s hs (massiveCharge M k (m/s^2) f) := by
  unfold massiveCharge
  rw [named_kin M hg, named_potential M hg, named_mass M hg]
  exact all_positive_coupling_transport M h m hh (unitV k)
    (fun i b => (bmnRow M.gamma (unitV k) i b : ℂ))
#print axioms named_mass
#print axioms basis_kin
#print axioms named_kin
#print axioms named_potential
#print axioms named_transport
end FCP.BMNDilation
