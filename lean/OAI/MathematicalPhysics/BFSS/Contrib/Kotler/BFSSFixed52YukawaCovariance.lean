import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52SpatialScalars
import Batteries.Tactic.OpenPrivate

/-! Conjugation preserves the order of the Majorana contraction and transports the literal low cores. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096

namespace FCP.BFSSFixed52
noncomputable section
open OAI.BFSSQuantum
open scoped BigOperators Matrix

open private colorSquare phiNumerator in phiOperator

section Bilinear

variable {ι A : Type*} [Fintype ι] [Ring A] [Algebra ℂ A]

/-- Contract a coefficient matrix against two ordered operator families. -/
def orderedBilinear (P Q : ι → A) : Matrix ι ι ℂ →ₗ[ℂ] A where
  toFun G := ∑ ab : ι × ι, G ab.1 ab.2 • (P ab.1 * Q ab.2)
  map_add' G H := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' z G := by
    simp only [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem orderedBilinear_conjugation (W : A ≃ₐ[ℂ] A) (S G : Matrix ι ι ℂ) (P Q : ι → A)
    (hP : ∀ b, W (P b) = ∑ a, S a b • P a)
    (hQ : ∀ b, W (Q b) = ∑ a, S a b • Q a) :
    W (orderedBilinear P Q G) = orderedBilinear P Q (S * G * S.transpose) := by
  let term (bc ad : ι × ι) :=
    (S ad.1 bc.1 * G bc.1 bc.2 * S ad.2 bc.2) • (P ad.1 * Q ad.2)
  calc
    _ = ∑ bc : ι × ι, ∑ ad : ι × ι, term bc ad := by
      change W (∑ bc : ι × ι, G bc.1 bc.2 • (P bc.1 * Q bc.2)) = _
      simp only [map_sum, map_smul, map_mul, hP, hQ, Finset.sum_mul, Finset.mul_sum,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro bc _
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro d _
      dsimp only [term]
      congr 1
      ring
    _ = ∑ ad : ι × ι, ∑ bc : ι × ι, term bc ad := Finset.sum_comm
    _ = _ := by
      change _ = ∑ ad : ι × ι, (S * G * S.transpose) ad.1 ad.2 • (P ad.1 * Q ad.2)
      apply Finset.sum_congr rfl
      intro ad _
      rw [← Finset.sum_smul]
      congr 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
        Fintype.sum_prod_type]
      exact Finset.sum_comm

end Bilinear

section Spatial

private theorem spatial_contraction {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {O : Matrix SpaceIndex SpaceIndex ℝ} (hO : O * O.transpose = 1)
    (x y : SpaceIndex → ℝ) (K : SpaceIndex → E) (hy : y = x ᵥ* O) :
    (∑ j, y j • (∑ k, O k j • K k)) = ∑ k, x k • K k := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_smul]
  congr 1
  change (y ᵥ* O.transpose) k = x k
  rw [hy, Matrix.vecMul_vecMul, hO, Matrix.vecMul_one]

variable {A : Type*} [Ring A] [Algebra ℝ A]

theorem colorEntry_spatial_transport (C : A ≃ₐ[ℝ] A) (K : TrialColor → SpaceIndex → A)
    {O : Matrix SpaceIndex SpaceIndex ℝ} {x y : TrialCoordinates}
    (hO : O * O.transpose = 1) (hxy : SpatialCoordinates O x y)
    (hK : ∀ a j, C (K a j) = ∑ k, O k j • K a k) (d c : TrialColor) :
    C (colorEntry K y d c) = colorEntry K x d c := by
  unfold colorEntry
  simp only [map_sum, map_smul, hK]
  apply spatial_contraction hO (fun k => x k d) (fun k => y k d) (K c)
  funext j
  simpa only [Matrix.vecMul, dotProduct, mul_comm] using hxy j d

private theorem coreZ_spatial_transport (C : A ≃ₐ[ℝ] A) (K : TrialColor → SpaceIndex → A)
    {O : Matrix SpaceIndex SpaceIndex ℝ} {x y : TrialCoordinates}
    (hO : O * O.transpose = 1) (hxy : SpatialCoordinates O x y)
    (hK : ∀ a j, C (K a j) = ∑ k, O k j • K a k) :
    C (coreZ K y) = coreZ K x := by
  unfold coreZ
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact colorEntry_spatial_transport C K hO hxy hK a a

theorem coreY_spatial_transport (C : A ≃ₐ[ℝ] A) (K : TrialColor → SpaceIndex → A)
    {O : Matrix SpaceIndex SpaceIndex ℝ} {x y : TrialCoordinates}
    (hO : O * O.transpose = 1) (hxy : SpatialCoordinates O x y)
    (hK : ∀ a j, C (K a j) = ∑ k, O k j • K a k) :
    C (coreY K y) = coreY K x := by
  simp only [coreY, map_smul, coreZ_spatial_transport C K hO hxy hK]

theorem phi_spatial_transport (C : A ≃ₐ[ℝ] A) (K : TrialColor → SpaceIndex → A)
    {O : Matrix SpaceIndex SpaceIndex ℝ} {x y : TrialCoordinates}
    (hO : O * O.transpose = 1) (hxy : SpatialCoordinates O x y)
    (hK : ∀ a j, C (K a j) = ∑ k, O k j • K a k) :
    C (phiOperator K y) = phiOperator K x := by
  have hs := (spatial_invariants hO hxy).1
  unfold phiOperator phiNumerator colorSquare
  simp only [map_smul, map_mul, map_sub, map_pow, map_one, map_sum,
    coreZ_spatial_transport C K hO hxy hK, hs, colorEntry_spatial_transport C K hO hxy hK]

theorem lowFamilies_spatial_transport (C : A ≃ₐ[ℝ] A) (K : TrialColor → SpaceIndex → A)
    {O : Matrix SpaceIndex SpaceIndex ℝ} {x y : TrialCoordinates}
    (hO : O * O.transpose = 1) (hxy : SpatialCoordinates O x y)
    (hK : ∀ a j, C (K a j) = ∑ k, O k j • K a k) (p : ℕ) :
    C (familyOperator K .S p y) = familyOperator K .S p x ∧
      C (familyOperator K .Phi p y) = familyOperator K .Phi p x := by
  have hY := coreY_spatial_transport C K hO hxy hK
  have hPhi := phi_spatial_transport C K hO hxy hK
  constructor <;> simp only [familyOperator, map_mul, map_pow, map_one, hY, hPhi]

end Spatial

#print axioms orderedBilinear_conjugation
#print axioms colorEntry_spatial_transport
#print axioms coreY_spatial_transport
#print axioms phi_spatial_transport
#print axioms lowFamilies_spatial_transport

end
end FCP.BFSSFixed52
