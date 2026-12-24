import RotationAlgebra
import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.OperatorDependencies.SU2BFSSPhysicalDomainL6G4AOriginalCoreCalculusProbe

/-! LOCAL CANDIDATE, not qualified. The rotation identities for the original supercharges `AlgebraData.charge` on the
full smooth compactly supported core, for every `N`, every algebra datum and every pair `i ≠ j`.

`rotation i j = Σ_A (x_i p_j - x_j p_i) - (i/4) θ γ^iγ^j θ`, `p = -i∂`; `rotationMultiplier i j α` is the Hasler-Hoppe
operator. No gauge condition is imposed. Statements about the core only: nothing about closed operators, zero modes,
invariance or spectrum. -/
set_option autoImplicit false

namespace FCP.CoreRotation
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData OAI.BFSSGamma
open FCP.RotationMultiplier FCP.RotationAlgebra FCP.BFSSSU2PhysicalDomainL6G3 FCP.BFSSSU2PhysicalDomainL6G4A

variable {N : ℕ}

def momentum (k : SpaceIndex) (a : ColorIndex N) : SourceEnd N := (-Complex.I) • sourceD (k, a)
def coord (k : SpaceIndex) (a : ColorIndex N) : SourceEnd N := sourceP (k, a)
def majorana (M : AlgebraData N) (β : SpinIndex) (a : ColorIndex N) : SourceEnd N := M.fermionAction β a

theorem core_relations (M : AlgebraData N) :
    Relations (A := SourceEnd N) (C := ColorIndex N) M.gamma coord momentum (majorana M) where
  sym := M.gamma_symmetric
  cliff := M.gamma_clifford
  xx k a m b := sourceP_P_comm (k, a) (m, b)
  pp k a m b := by
    unfold momentum
    rw [smul_mul_smul_comm, smul_mul_smul_comm, sourceD_D_comm]
  px k a m b := by
    unfold momentum coord
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, sourceD_P_comm]
    simp only [Prod.mk.injEq]
    split_ifs
    · rfl
    · exact smul_zero _
  xt k a β b := (M.fermionAction_position_commute β b a k).symm
  pt k a β b := by
    unfold momentum majorana
    rw [smul_mul_assoc, mul_smul_comm]
    exact congrArg _ (M.fermionAction_derivative_commute β b a k).symm
  car α a β b := by
    have h := sourceFermionAction_CAR M (α, a) (β, b)
    simp only [Prod.mk.injEq] at h
    exact h

/-- The original charge is the abstract one. -/
theorem charge_eq (M : AlgebraData N) (α : SpinIndex) :
    (M.charge α : SourceEnd N) = Q M.gamma M.structureConstant coord momentum (majorana M) α := by
  have h1 : (∑ i : SpaceIndex, ∑ A : ColorIndex N, ∑ β : SpinIndex, (-Complex.I * (M.gamma i α β : ℂ)) •
      ((M.fermionAction β A).comp (coordinateDerivative i A)) : SourceEnd N) =
      ∑ s : SpinIndex × ColorIndex N, majorana M s.1 s.2 * kin M.gamma momentum α s := by
    simp only [Fintype.sum_prod_type, kin, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun β a => ∑ k, majorana M β a * _), Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun k _ => ?_
    unfold momentum majorana
    rw [smul_smul, mul_smul_comm, mul_comm (-Complex.I)]
    rfl
  have h2 : (∑ i : SpaceIndex, ∑ j : SpaceIndex, ∑ A : ColorIndex N, ∑ B : ColorIndex N, ∑ C : ColorIndex N,
      ∑ β : SpinIndex, (((1 / 2 : ℝ) * M.structureConstant A B C * M.gammaTwo i j α β : ℝ) : ℂ) •
        ((M.fermionAction β A).comp ((position i B).comp (position j C))) : SourceEnd N) =
      ∑ s : SpinIndex × ColorIndex N, majorana M s.1 s.2 * pot M.gamma M.structureConstant coord α s := by
    let F : SpaceIndex → SpaceIndex → ColorIndex N → ColorIndex N → ColorIndex N → SpinIndex → SourceEnd N :=
      fun i j a b c β => majorana M β a *
        ((((1 / 2 * M.structureConstant a b c * OAI.BFSSGamma.gammaTwo M.gamma i j α β : ℝ) : ℂ)) • (coord i b * coord j c))
    have e1 : ∀ i j a b c β, (((1 / 2 : ℝ) * M.structureConstant a b c * M.gammaTwo i j α β : ℝ) : ℂ) •
        ((M.fermionAction β a).comp ((position i b).comp (position j c))) = F i j a b c β := fun i j a b c β =>
      (mul_smul_comm _ (majorana M β a) (coord i b * coord j c)).symm
    simp only [e1, Fintype.sum_prod_type, pot, Finset.mul_sum]
    change ∑ i, ∑ j, ∑ a, ∑ b, ∑ c, ∑ β, F i j a b c β = ∑ β, ∑ a, ∑ b, ∑ c, ∑ i, ∑ j, F i j a b c β
    calc _ = ∑ q : SpaceIndex × SpaceIndex, ∑ r : ColorIndex N × ColorIndex N × ColorIndex N, ∑ β,
          F q.1 q.2 r.1 r.2.1 r.2.2 β := by simp only [Fintype.sum_prod_type]
      _ = ∑ β, ∑ r : ColorIndex N × ColorIndex N × ColorIndex N, ∑ q : SpaceIndex × SpaceIndex,
          F q.1 q.2 r.1 r.2.1 r.2.2 β := by
        rw [move]
        exact Finset.sum_congr rfl fun β _ => Finset.sum_comm
      _ = _ := by simp only [Fintype.sum_prod_type]
  unfold charge Q
  simp only [mul_add, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) h1 h2

/-- `J_ij` on the smooth core. -/
def rotation (M : AlgebraData N) (i j : SpaceIndex) : SourceEnd N := J M.gamma coord momentum (majorana M) i j
/-- `Λ_α` on the smooth core. -/
def rotationMultiplier (M : AlgebraData N) (i j : SpaceIndex) (α : SpinIndex) : SourceEnd N :=
  Lam M.gamma coord (majorana M) i j α

/-- **`J_ij f = Σ_α (Q_α Λ_α f + Λ_α Q_α f)`** on the original smooth core. -/
theorem rotation_eq_charge_anticommutators (M : AlgebraData N) {i j : SpaceIndex} (hij : i ≠ j) (f : SmoothCore N) :
    rotation M i j f = ∑ α, (M.charge α (rotationMultiplier M i j α f) + rotationMultiplier M i j α (M.charge α f)) :=
  (eval_sum (V := SmoothCore N) (q := fun α => M.charge α) (l := fun α => rotationMultiplier M i j α) (T := rotation M i j)
    (by simp only [charge_eq]
        exact @rotation_eq_anticommutators (SourceEnd N) (ColorIndex N) _ _ _ _ M.gamma M.structureConstant coord momentum
          (majorana M) (core_relations M) i j hij) f).symm

private theorem core_eval (T : SourceEnd N) (q : SpinIndex → SourceEnd N) (B : Mat) (α : SpinIndex) (f : SmoothCore N)
    (h : T * q α - q α * T = (Complex.I / 2) • ∑ β, ((B α β : ℝ) : ℂ) • q β) :
    T (q α f) = q α (T f) + spinorCombination B (fun β => q β f) α :=
  eval_commutator (V := SmoothCore N) h f

private theorem rotation_eq (M : AlgebraData N) (i j : SpaceIndex) :
    J (A := SourceEnd N) (C := ColorIndex N) M.gamma coord momentum (majorana M) i j = rotation M i j := rfl
private theorem multiplier_eq (M : AlgebraData N) (i j : SpaceIndex) (β : SpinIndex) :
    Lam (A := SourceEnd N) (C := ColorIndex N) M.gamma coord (majorana M) i j β = rotationMultiplier M i j β := rfl

-- The concrete operators are opaque below: unfolding them on the smooth core is what exhausts the elaborator.
attribute [local irreducible] rotation rotationMultiplier

/-- **`J_ij Q_α f = Q_α J_ij f + (i/2) Σ_β (γ^iγ^j)_{αβ} Q_β f`** on the original smooth core. -/
theorem rotation_charge_commutator (M : AlgebraData N) {i j : SpaceIndex} (hij : i ≠ j) (α : SpinIndex) (f : SmoothCore N) :
    rotation M i j (M.charge α f) = M.charge α (rotation M i j f) +
      spinorCombination (M.gamma i * M.gamma j) (fun β => M.charge β f) α := by
  have h := @rotation_charge (SourceEnd N) (ColorIndex N) _ _ _ _ M.gamma M.structureConstant coord momentum (majorana M)
    (core_relations M) i j hij α
  rw [rotation_eq] at h
  simp only [← charge_eq] at h
  exact core_eval (rotation M i j) (fun β => M.charge β) (M.gamma i * M.gamma j) α f h

/-- **`J_ij Λ_α f = Λ_α J_ij f + (i/2) Σ_β (γ^iγ^j)_{αβ} Λ_β f`**, the same coefficients. -/
theorem rotation_multiplier_commutator (M : AlgebraData N) {i j : SpaceIndex} (hij : i ≠ j) (α : SpinIndex)
    (f : SmoothCore N) :
    rotation M i j (rotationMultiplier M i j α f) = rotationMultiplier M i j α (rotation M i j f) +
      spinorCombination (M.gamma i * M.gamma j) (fun β => rotationMultiplier M i j β f) α := by
  have h := @rotation_multiplier (SourceEnd N) (ColorIndex N) _ _ _ _ M.gamma coord momentum (majorana M) (core_relations M) i j hij α
  rw [rotation_eq] at h
  simp only [multiplier_eq] at h
  exact core_eval (rotation M i j) (fun β => rotationMultiplier M i j β) (M.gamma i * M.gamma j) α f h

#print axioms core_relations
#print axioms charge_eq
#print axioms rotation_eq_charge_anticommutators
#print axioms rotation_charge_commutator
#print axioms rotation_multiplier_commutator
end
end FCP.CoreRotation
