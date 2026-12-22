import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-! LOCAL CANDIDATE (not staged, not qualified). Rank lifting from `ZMod p` to `ℂ` for Gaussian-integer
systems: the generic algebraic layer of the native seed-uniqueness argument.

The native FIXED52 equations have coefficients in `ℤ[i]` (`native_system_summary_all.json`). If a square
Gaussian-integer matrix has only the trivial kernel after reduction along a ring map `ℤ[i] → ZMod p` (p prime),
then its determinant maps to a nonzero element. So the determinant is nonzero in `ℤ[i]`, hence in `ℂ`, and
the complex kernel is trivial too.

The concrete instance uses `p = 2147483497` with `i ↦ 415680079`. This file proves the generic statement,
primality of `p`, and the square-root-of-minus-one fact. Instantiating it with the certificate's square
system (rows = records `j ≠ r0`, columns = unknowns `k ≠ r0`) remains to be done (see the memo). -/
set_option autoImplicit false
set_option maxRecDepth 100000

namespace FCP.SeedLift
open Matrix

theorem prime_P : Nat.Prime 2147483497 := by norm_num

instance : Fact (Nat.Prime 2147483497) := ⟨prime_P⟩

theorem ip_sq : ((415680079 : ZMod 2147483497) * 415680079) = -1 := by decide

/-- The reduction map `ℤ[i] → ZMod p`, `i ↦ 415680079`. -/
def reduce : GaussianInt →+* ZMod 2147483497 :=
  Zsqrtd.lift ⟨415680079, by rw [ip_sq]; norm_num⟩

theorem reduce_apply (z : GaussianInt) :
    reduce z = (z.re : ZMod 2147483497) + (z.im : ZMod 2147483497) * 415680079 := by
  simp [reduce, Zsqrtd.lift_apply_apply]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Generic rank lifting. -/
theorem complex_kernel_trivial_of_mod (p : ℕ) [Fact p.Prime] (f : GaussianInt →+* ZMod p)
    (M : Matrix ι ι GaussianInt) (hp : ∀ v : ι → ZMod p, (M.map f) *ᵥ v = 0 → v = 0) :
    ∀ v : ι → ℂ, (M.map GaussianInt.toComplex) *ᵥ v = 0 → v = 0 := by
  have h1 : (M.map f).det ≠ 0 := by
    intro h
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    exact hv0 (hp v hv)
  have h2 : M.det ≠ 0 := by
    intro h
    apply h1
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero]
  have h3 : (M.map GaussianInt.toComplex).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    intro h
    apply h2
    exact GaussianInt.toComplex_injective (by rw [h, map_zero])
  intro v hv
  by_contra hne
  exact h3 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hne, hv⟩)

#print axioms prime_P
#print axioms reduce_apply
#print axioms complex_kernel_trivial_of_mod

end FCP.SeedLift
