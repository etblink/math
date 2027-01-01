import BMNSquare
import BMNR1CovarianceBinding
set_option autoImplicit false
namespace FCP.BMNMassCore
noncomputable section
open scoped Matrix
open OAI.BFSSQuantum OAI.BFSSQuantum.AlgebraData FCP.CoreRotation FCP.BMNR1
open FCP.BFSSSU2PhysicalDomainL6G3 FCP.BMNMassAlgebra
variable {N : ℕ}

def orbit (i j : Axis) : SourceEnd N :=
  ∑ c : ColorIndex N, (coord i c * momentum j c - coord j c * momentum i c)

def spinPlane (M : AlgebraData N) (i j : Axis) : SourceEnd N :=
  spinBilinear (fun r => majorana M r.1 r.2) (fun p q => (G i * G j) p q)

def spinCommon (M : AlgebraData N) : SourceEnd N :=
  (3 * Complex.I / 4) • spinBilinear (fun r => majorana M r.1 r.2)
    (fun p q => (G 0 * (G 1 * G 2)) p q)

def rCoeff (k : Fin 3) (i j : Axis) : ℝ := (planeCoeff k i j : ℝ) / 4

theorem rotation_eq (M : AlgebraData N) (hG : ∀ i, M.gamma i = G i) (i j : Axis) :
    rotation M i j = orbit i j - (Complex.I / 4) • spinPlane M i j := by
  unfold CoreRotation.rotation RotationAlgebra.J orbit spinPlane spinBilinear
  simp only [hG]
  congr 1
  congr 1
  let f := fun (p q : Spin) (c : ColorIndex N) =>
    (((G i * G j) p q : ℝ) : ℂ) • (majorana M p c * majorana M q c)
  change (∑ p, ∑ q, ∑ c, f p q c) = ∑ c, ∑ p, ∑ q, f p q c
  conv_lhs => enter [2, p]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem orbital_plane (k : Fin 3) :
    (∑ c : ColorIndex N, ∑ j : Axis, ∑ i : Axis,
        (((rExpected k i j : ℝ) / 4 : ℝ) : ℂ) • (coord j c * momentum i c)) =
      -((rCoeff k 0 1 : ℂ) • orbit (N := N) 0 1 +
        (rCoeff k 3 4 : ℂ) • orbit 3 4 +
        (rCoeff k 5 6 : ℂ) • orbit 5 6 +
        (rCoeff k 7 8 : ℂ) • orbit 7 8) := by
  have hr (i j : Axis) : (rExpected k i j : ℝ) / 4 =
      rCoeff k i j - rCoeff k j i := by unfold rExpected rCoeff; push_cast; ring
  simp only [hr, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]
  rw [← Finset.sum_sub_distrib]
  have h (c : ColorIndex N) :
      (∑ j : Axis, ∑ i : Axis, (rCoeff k i j : ℂ) • (coord j c * momentum i c)) =
        (rCoeff k 0 1 : ℂ) • (coord 1 c * momentum 0 c) +
        (rCoeff k 3 4 : ℂ) • (coord 4 c * momentum 3 c) +
        (rCoeff k 5 6 : ℂ) • (coord 6 c * momentum 5 c) +
        (rCoeff k 7 8 : ℂ) • (coord 8 c * momentum 7 c) := by
    simp [rCoeff, planeCoeff, Fin.sum_univ_succ, add_assoc]
  have h' (c : ColorIndex N) :
      (∑ j : Axis, ∑ i : Axis, (rCoeff k j i : ℂ) • (coord j c * momentum i c)) =
        (rCoeff k 0 1 : ℂ) • (coord 0 c * momentum 1 c) +
        (rCoeff k 3 4 : ℂ) • (coord 3 c * momentum 4 c) +
        (rCoeff k 5 6 : ℂ) • (coord 5 c * momentum 6 c) +
        (rCoeff k 7 8 : ℂ) • (coord 7 c * momentum 8 c) := by
    simp [rCoeff, planeCoeff, Fin.sum_univ_succ, add_assoc]
  simp only [h, h', Finset.sum_sub_distrib, Finset.sum_add_distrib, orbit, Finset.smul_sum,
    smul_sub]
  abel

theorem spinBilinear_add' {A : Type*} [Ring A] [Algebra ℂ A] {C : Type*} [Fintype C]
    (t : Spin × C → A) (F H : Spin → Spin → ℝ) :
    spinBilinear t (fun p q => F p q + H p q) = spinBilinear t F + spinBilinear t H := by
  simp only [spinBilinear, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]

theorem spin_plane (M : AlgebraData N) (k : Fin 3) :
    (-Complex.I / 4) • spinBilinear (fun r => majorana M r.1 r.2) (kineticSpinTable k) =
      spinCommon M + (Complex.I / 4) •
        ((rCoeff k 0 1 : ℂ) • spinPlane M 0 1 +
         (rCoeff k 3 4 : ℂ) • spinPlane M 3 4 +
         (rCoeff k 5 6 : ℂ) • spinPlane M 5 6 +
         (rCoeff k 7 8 : ℂ) • spinPlane M 7 8) := by
  have h : kineticSpinTable k = fun p q =>
      -3 * (G 0 * (G 1 * G 2)) p q -
      (rCoeff k 0 1 * (G 0 * G 1) p q +
       rCoeff k 3 4 * (G 3 * G 4) p q +
       rCoeff k 5 6 * (G 5 * G 6) p q +
       rCoeff k 7 8 * (G 7 * G 8) p q) := by
    funext p q
    simp only [kineticSpinTable, rCoeff, realT, Matrix.mulVec_mulVec, matrix_basis_entry]
  rw [h, spinBilinear_sub]
  simp only [spinBilinear_add']
  rw [spinBilinear_smul _ (fun p q => (G 0 * (G 1 * G 2)) p q) (-3)]
  rw [spinBilinear_smul _ (fun p q => (G 0 * G 1) p q) (rCoeff k 0 1)]
  rw [spinBilinear_smul _ (fun p q => (G 3 * G 4) p q) (rCoeff k 3 4)]
  rw [spinBilinear_smul _ (fun p q => (G 5 * G 6) p q) (rCoeff k 5 6)]
  rw [spinBilinear_smul _ (fun p q => (G 7 * G 8) p q) (rCoeff k 7 8)]
  simp only [spinCommon, spinPlane, smul_sub, smul_add, smul_smul]
  push_cast
  module

#print axioms rotation_eq
#print axioms orbital_plane
#print axioms spin_plane
