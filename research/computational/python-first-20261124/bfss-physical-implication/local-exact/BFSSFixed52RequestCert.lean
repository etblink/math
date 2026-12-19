import BFSSFixed52RequestIntegral

/-! FIXED52 request certificates (owner option B).

A request `((a, b, c), p, (i, l, n), κ, v)` is certified by the Boolean `reqOK`: rational
widths with `0 < b ≤ a, c`, successful table lookups, scalar shape for the scalar kind,
`r ≤ 3 + L` for every orientation term, and `reqVal a b c p (i,l,n) κ = v`. `reqOK_sound`
turns a certified request into the closed-form double integral of `request_integral`. -/

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52RequestCert

open MeasureTheory
open FCP.BFSSFixed52SphereLaw FCP.BFSSFixed52ScalarMargin FCP.BFSSFixed52MomentChecker
open FCP.BFSSFixed52OrientationBridge FCP.BFSSFixed52RequestIntegral

/-- Widths, Gram power, invariant exponents, kind and claimed value. -/
abbrev Req := (ℚ × ℚ × ℚ) × ℕ × (ℕ × ℕ × ℕ) × Kind × ℚ

def reqOK (r : Req) : Bool :=
  decide (0 < r.1.2.1) && decide (r.1.2.1 ≤ r.1.1) && decide (r.1.2.1 ≤ r.1.2.2) &&
    lookOK r.2.1 r.2.2.1 &&
    (decide (r.2.2.2.1 ≠ .scalar) ||
      ((reqTriple r.2.1 r.2.2.1).2.1.isEmpty && (reqTriple r.2.1 r.2.2.1).2.2.isEmpty)) &&
    rfOK (kindRF r.1.1 r.1.2.1 r.1.2.2 r.2.2.2.1 (reqTriple r.2.1 r.2.2.1)) &&
    decide (reqVal r.1.1 r.1.2.1 r.1.2.2 r.2.1 r.2.2.1 r.2.2.2.1 = r.2.2.2.2)

theorem reqOK_sound (r : Req) (h : reqOK r = true) :
    (∫ z, conM r.2.2.2.1 z (gaussMat r.1.1 r.1.2.1 r.1.2.2 r.2.1 r.2.2.1 z) ∂law.prod law) =
      gaussianCommonScale (r.1.2.1 : ℝ) * (r.2.2.2.2 : ℝ) := by
  simp only [reqOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨hb, hba⟩, hbc⟩, hl⟩, hs⟩, hok⟩, hv⟩ := h
  rw [request_integral hb hba hbc _ _ _ hl (fun hk => hs.resolve_left (not_not.mpr hk)) hok, hv]

#print axioms reqOK_sound

end FCP.BFSSFixed52RequestCert
