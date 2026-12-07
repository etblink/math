import FPQCliffordSquareConsumer
import FPQMatrixCarrierConsumer
import FPQPolarExistenceConsumer

set_option autoImplicit false
set_option warningAsError true
open scoped InnerProductSpace InnerProduct

namespace FPQConcreteGap
open FPQMatrixCarrier FPQGammaFrame

/-- A symmetric coordinate matrix realizes a self-adjoint Euclidean operator. -/
theorem realization_selfadjoint (y : F) (hy : (matrixOf y).IsSymm) :
    (realization y).adjoint = realization y := by
  let e := EuclideanSpace.basisFun (Fin 16) ℝ
  let T := realization y
  have h : T.toLinearMap = T.toLinearMap.adjoint := by
    apply (LinearMap.eq_adjoint_iff_basis e.toBasis e.toBasis _ _).2
    intro i j
    change ⟪T (e i), e j⟫_ℝ = ⟪e i, T (e j)⟫_ℝ
    dsimp [e, T]
    rw [EuclideanSpace.inner_basisFun_real, EuclideanSpace.basisFun_inner,
      realization_column, realization_column]
    have hh := congrArg (fun M : Matrix (Fin 16) (Fin 16) ℝ => M i j) hy
    exact hh
  rw [ContinuousLinearMap.adjoint_toLinearMap] at h
  apply ContinuousLinearMap.ext
  intro v
  exact (congrArg (fun f : V →ₗ[ℝ] V => f v) h).symm

/-- Matrix involutions are operator involutions on the actual Euclidean carrier. -/
theorem realization_involution (y : F) (hy : matrixOf y * matrixOf y = 1) :
    (realization y).comp (realization y) = 1 := by
  have h := Matrix.toLpLin_mul_same 2 (matrixOf y) (matrixOf y)
  rw [hy, Matrix.toLpLin_one] at h
  apply ContinuousLinearMap.ext
  intro v
  exact (congrArg (fun f : V →ₗ[ℝ] V => f v) h).symm

theorem reference_isometry (u : E) (hu : ‖u‖ = 1) :
    Isometry (realization (frame u)) := by
  obtain ⟨hs, hsq⟩ := FPQCliffordSquareConsumer.unit_reference_matrix_involution u hu
  apply (realization (frame u)).isometry_iff_adjoint_comp_self.mpr
  rw [realization_selfadjoint (frame u) hs]
  exact realization_involution (frame u) hsq

/-- A full-column-rank positive polar factor cannot leave the symmetric matrix
carrier if the input was symmetric. No symmetry premise on Q is required. -/
theorem polar_symmetry (N Q : E →L[ℝ] F) (B : E →L[ℝ] E)
    (hN : Function.Injective N) (hEq : Q.comp B = N)
    (hs : ∀ u : E, (matrixOf (N u)).IsSymm) (u : E) :
    (matrixOf (Q u)).IsSymm := by
  have hfun (x : E) : Q (B x) = N x :=
    congrArg (fun T : E →L[ℝ] F => T x) hEq
  have hi : Function.Injective B := by
    intro x y hxy
    apply hN
    rw [← hfun x, ← hfun y, hxy]
  have hsurj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective (f := B.toLinearMap)).mp hi
  obtain ⟨x, rfl⟩ := hsurj u
  rw [hfun]
  exact hs x

theorem interpolation_selfadjoint (y z : F)
    (hy : (matrixOf y).IsSymm) (hz : (matrixOf z).IsSymm) (t : ℝ) :
    (realization y + t • (realization z - realization y)).adjoint =
      realization y + t • (realization z - realization y) := by
  have h : (matrixOf (y + t • (z - y))).IsSymm := by
    rw [map_add, map_smul, map_sub]
    exact hy.add ((hz.sub hy).smul t)
  have hh := realization_selfadjoint (y + t • (z - y)) h
  rw [map_add, map_smul, map_sub] at hh
  exact hh

#print axioms FPQConcreteGap.realization_selfadjoint
#print axioms FPQConcreteGap.realization_involution
#print axioms FPQConcreteGap.reference_isometry
#print axioms FPQConcreteGap.polar_symmetry
#print axioms FPQConcreteGap.interpolation_selfadjoint
end FPQConcreteGap
