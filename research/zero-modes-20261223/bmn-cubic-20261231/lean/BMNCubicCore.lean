import BMNCubicSum
import BMNMassKineticCore
set_option autoImplicit false
namespace FCP.BMNMassCore
noncomputable section
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.CoreRotation FCP.BMNR1
open FCP.BFSSSU2PhysicalDomainL6G3
variable {N : ℕ} (M : AlgebraData N)

theorem color_rot (a b c : ColorIndex N) :
    M.structureConstant a b c = M.structureConstant b c a := by
  simp only [structureConstant, AlgebraData.bracket, Matrix.mul_smul, Matrix.trace_smul,
    mul_sub, Matrix.trace_sub]
  rw [Matrix.trace_mul_cycle' (M.color b) (M.color c) (M.color a),
      Matrix.trace_mul_cycle' (M.color a) (M.color c) (M.color b)]

theorem color_swap (a b c : ColorIndex N) :
    M.structureConstant a b c = -M.structureConstant a c b := by
  unfold structureConstant AlgebraData.bracket
  rw [← Complex.neg_re, ← Matrix.trace_neg, ← Matrix.mul_neg, ← smul_neg, neg_sub]

def volume (i j k : Axis) : SourceEnd N :=
  ∑ a, ∑ b, ∑ c, (M.structureConstant a b c : ℂ) •
    (coord k a * (coord i b * coord j c))

theorem volume_rot (i j k : Axis) : volume M i j k = volume M j k i := by
  unfold volume
  rw [← rotate_sum (fun a b c => (M.structureConstant a b c : ℂ) •
    (coord i a * (coord j b * coord k c)))]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  rw [color_rot M a b c, ← mul_assoc, (core_relations M).xx k a i b,
    mul_assoc, (core_relations M).xx k a j c]

theorem volume_swap (i j k : Axis) : volume M i j k = -volume M j i k := by
  unfold volume
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [color_swap M a c b, Complex.ofReal_neg, neg_smul, (core_relations M).xx i c j b]

theorem cubic_core (hG : ∀ i, M.gamma i = G i) (s : Fin 3) :
    (1 / 2 : ℂ) • pairC (cubicRow s) (volume M) = (-6 : ℂ) • volume M 0 1 2 :=
  cubic_contraction M hG s _ (volume_rot M) (volume_swap M 1 0 2)

#print axioms color_rot
#print axioms color_swap
#print axioms volume_rot
#print axioms volume_swap
#print axioms cubic_core
