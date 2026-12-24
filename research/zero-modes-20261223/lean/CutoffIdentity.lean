import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! LOCAL CANDIDATE, not qualified. The algebraic step of the test-function estimate, at an abstract carrier.

`D` is a space of test functions embedded in `E` by `e`. `J`, `Q α`, `L α`, `X` are symmetric on `D`; `X` (a squared cut-off)
commutes with `J` and `L α`; `J = Σ {Q α, L α}`; `Q` and `L` rotate with the same coefficients `(i/2) B`, `B` real and
antisymmetric. Then the terms containing `B` cancel exactly. The factor `i` matters: the coefficients must be Hermitian.
No norm bound, limit or invariance statement. -/
set_option autoImplicit false

namespace FCP.CutoffIdentity
open Finset
variable {D E S : Type*} [AddCommGroup D] [Module ℂ D] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype S]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

theorem cutoff_identity (e : D →ₗ[ℂ] E) (J X : D →ₗ[ℂ] D) (Q L : S → D →ₗ[ℂ] D) (B : S → S → ℝ)
    (hB : ∀ α β, B β α = -B α β)
    (sJ : ∀ f g, ⟪e (J f), e g⟫ = ⟪e f, e (J g)⟫) (sX : ∀ f g, ⟪e (X f), e g⟫ = ⟪e f, e (X g)⟫)
    (sQ : ∀ α f g, ⟪e (Q α f), e g⟫ = ⟪e f, e (Q α g)⟫) (sL : ∀ α f g, ⟪e (L α f), e g⟫ = ⟪e f, e (L α g)⟫)
    (XJ : ∀ f, X (J f) = J (X f)) (XL : ∀ α f, X (L α f) = L α (X f))
    (hJ : ∀ f, J f = ∑ α, (Q α (L α f) + L α (Q α f)))
    (hQ : ∀ α f, J (Q α f) - Q α (J f) = (Complex.I / 2) • ∑ β, (B α β : ℂ) • Q β f)
    (hL : ∀ α f, J (L α f) - L α (J f) = (Complex.I / 2) • ∑ β, (B α β : ℂ) • L β f) (f : D) :
    ⟪e (X (J f)), e (J f)⟫ =
      ∑ α, ⟪e (Q α (X (J f)) - X (Q α (J f))), e (L α f)⟫ +
        ∑ α, (⟪e (Q α f), e (L α (X (J f)))⟫ + ⟪e (L α (X (J f))), e (Q α f)⟫) := by
  let a : S → S → ℂ := fun α β => ⟪e (Q α f), e (X (L β f))⟫
  -- the rotated terms
  have h1 : ∀ α, ⟪e (X (Q α (J f))), e (L α f)⟫ = ⟪e (Q α f), e (L α (X (J f)))⟫ +
      (Complex.I / 2) * ∑ β, ((B α β : ℂ) * a α β + (B α β : ℂ) * a β α) := fun α => by
    have e1 : Q α (J f) = J (Q α f) - (Complex.I / 2) • ∑ β, (B α β : ℂ) • Q β f := by rw [← hQ]; abel
    have e2 : J (L α f) = L α (J f) + (Complex.I / 2) • ∑ β, (B α β : ℂ) • L β f := by rw [← hL]; abel
    have e3 : ⟪e (J (Q α f)), e (X (L α f))⟫ = ⟪e (Q α f), e (L α (X (J f)))⟫ + (Complex.I / 2) * ∑ β, (B α β : ℂ) * a α β := by
      rw [sJ, ← XJ, e2, map_add, map_add, inner_add_right, XL]
      simp only [map_smul, map_sum, inner_smul_right, inner_sum, a]
    have e4 : ⟪e ((Complex.I / 2) • ∑ β, (B α β : ℂ) • Q β f), e (X (L α f))⟫ =
        -((Complex.I / 2) * ∑ β, (B α β : ℂ) * a β α) := by
      simp only [map_smul, map_sum, inner_smul_left, sum_inner, a, Complex.conj_ofReal, map_div₀, Complex.conj_I, map_ofNat]
      ring
    rw [sX, e1, map_sub, inner_sub_left, e3, e4, sum_add_distrib]
    ring
  have hc : ∑ α, (Complex.I / 2) * ∑ β, ((B α β : ℂ) * a α β + (B α β : ℂ) * a β α) = 0 := by
    rw [← mul_sum]
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun α β => (B α β : ℂ) * a β α), ← sum_add_distrib]
    simp only [← sum_add_distrib]
    rw [sum_eq_zero fun α _ => sum_eq_zero fun β _ => by rw [hB α β]; push_cast; ring, mul_zero]
  have h2 : ∀ α, ⟪e (X (J f)), e (Q α (L α f) + L α (Q α f))⟫ =
      ⟪e (Q α (X (J f)) - X (Q α (J f))), e (L α f)⟫ + ⟪e (X (Q α (J f))), e (L α f)⟫ + ⟪e (L α (X (J f))), e (Q α f)⟫ :=
    fun α => by
      rw [map_add, inner_add_right, ← sQ α (X (J f)) (L α f), ← sL α (X (J f)) (Q α f), map_sub, inner_sub_left]; ring
  calc ⟪e (X (J f)), e (J f)⟫ = ∑ α, ⟪e (X (J f)), e (Q α (L α f) + L α (Q α f))⟫ := by
        conv_lhs => arg 3; rw [hJ f]
        rw [map_sum, inner_sum]
    _ = _ := by
        have h3 : ∀ α, ⟪e (X (J f)), e (Q α (L α f) + L α (Q α f))⟫ = ⟪e (Q α (X (J f)) - X (Q α (J f))), e (L α f)⟫ +
            (⟪e (Q α f), e (L α (X (J f)))⟫ + ⟪e (L α (X (J f))), e (Q α f)⟫) +
            (Complex.I / 2) * ∑ β, ((B α β : ℂ) * a α β + (B α β : ℂ) * a β α) := fun α => by rw [h2, h1]; ring
        rw [sum_congr rfl fun α _ => h3 α, sum_add_distrib, sum_add_distrib, hc, add_zero]

#print axioms cutoff_identity
end FCP.CutoffIdentity
