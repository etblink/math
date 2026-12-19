import BFSSFixed52OrientationBridge
import BFSSFixed52MomentTable
import BFSSFixed52GramInvariants

/-! FIXED52 O8 + O9 request integrals (owner option B): every Gaussian–orientation integral
of the trial's form, as an exact rational multiple of the common scale.

For rational widths `0 < b ≤ a, c`, a Gram power `p`, invariant exponents `(i, l, n)` and a
contraction kind `κ`, let `K(z) = pairMatrix a b c z` and

`gaussMat z = ( ∫ₓ (Gᵖ)_ae · sⁱ uˡ vⁿ · exp(−quad K(z) x) )_(a,e)`.

`request_integral`: if the table lookups succeed (`lookOK`, decidable), the scalar kind is used
only for `p = 0`, and the orientation terms satisfy `r ≤ 3 + L` (`rfOK`), then

`∫_z conM κ z (gaussMat z) d(law × law) = gaussianCommonScale b · reqVal a b c p (i,l,n) κ`,

where `reqVal` is computable (table, `suvPW`, `kindRF`, `rfValue`). The contraction `conM` is
the (0,0) entry for `scalar`, the trace, `uᵀ M u`, `vᵀ M v`, or `(u·v) vᵀ M u`. -/

set_option autoImplicit false
set_option warningAsError true

namespace FCP.BFSSFixed52RequestIntegral

open MeasureTheory Matrix MvPolynomial
open scoped Matrix
open FCP.BFSSFixed52SphereLaw FCP.BFSSFixed52GaussianVolume FCP.BFSSFixed52WeightedMoments
open FCP.BFSSFixed52ScalarMargin FCP.BFSSFixed52MomentUniqueness FCP.BFSSFixed52GramRecursion
open FCP.BFSSFixed52HaffIdentity FCP.BFSSFixed52HaffPowerSum FCP.BFSSFixed52MomentChecker
open FCP.BFSSFixed52PairInverse FCP.BFSSFixed52OrientationSum FCP.BFSSFixed52OrientationBridge
open FCP.BFSSFixed52GramInvariants

/-! ### Computable part -/

/-- The table triple of `sⁱ uˡ vⁿ Gᵖ`, through `suvPW`. -/
def reqTriple (p : ℕ) (e : ℕ × ℕ × ℕ) : Tr :=
  trLin ((suvPW e.1 e.2.1 e.2.2).map fun x =>
    (x.1, (table.lookup (p, x.2.1, x.2.2.1, x.2.2.2)).getD trZero))

/-- All table lookups of a request succeed. -/
def lookOK (p : ℕ) (e : ℕ × ℕ × ℕ) : Bool :=
  (suvPW e.1 e.2.1 e.2.2).all fun x => (table.lookup (p, x.2.1, x.2.2.1, x.2.2.2)).isSome

/-- The exact request value (common scale removed). -/
def reqVal (a b c : ℚ) (p : ℕ) (e : ℕ × ℕ × ℕ) (κ : Kind) : ℚ :=
  rfValue a b c (kindRF a b c κ (reqTriple p e))

/-! ### Real side -/

noncomputable section

/-- Contraction of a real matrix by a kind. -/
def conM (κ : Kind) (z : Pair) (M : Mat) : ℝ :=
  match κ with
  | .scalar => M 0 0
  | .trace => M.trace
  | .uu => z.1.val.ofLp ⬝ᵥ (M *ᵥ z.1.val.ofLp)
  | .vv => z.2.val.ofLp ⬝ᵥ (M *ᵥ z.2.val.ofLp)
  | .uvt => (z.1.val.ofLp ⬝ᵥ z.2.val.ofLp) * (z.2.val.ofLp ⬝ᵥ (M *ᵥ z.1.val.ofLp))

theorem conM_smul (κ : Kind) (z : Pair) (r : ℝ) (M : Mat) : conM κ z (r • M) = r * conM κ z M := by
  cases κ <;> simp [conM, smul_mulVec, dotProduct_smul, Matrix.trace_smul]
  ring

theorem conM_evalTr (κ : Kind) (z : Pair) (A : Mat) (t : Tr)
    (hs : κ = .scalar → t.2.1 = [] ∧ t.2.2 = []) :
    conM κ z (evalTr A t) = contractVal κ z A t := by
  cases κ with
  | scalar =>
    obtain ⟨h1, h2⟩ := hs rfl
    obtain ⟨t1, t2, t3⟩ := t
    simp only at h1 h2
    subst h1 h2
    simp [conM, contractVal, evalTr, evalCP]
  | trace => rfl
  | uu => rfl
  | vv => rfl
  | uvt => rfl

/-- The Gaussian matrix of a request at `z`. -/
def gaussMat (a b c : ℚ) (p : ℕ) (e : ℕ × ℕ × ℕ) (z : Pair) : Mat :=
  Matrix.of fun i j => ∫ x : Boson, eval x.ofLp ((Gm ^ p) i j * (sP ^ e.1 * uP ^ e.2.1 * vP ^ e.2.2)) *
    Real.exp (-quad (pairMatrix a b c z) x.ofLp)

variable {K : Mat} {F : Poly → ℝ}

theorem moments_reqTriple (hF : IsMomentFunctional (block K⁻¹) F) (p : ℕ) (e : ℕ × ℕ × ℕ)
    (hl : lookOK p e = true) :
    (Matrix.of fun i j => F ((Gm ^ p) i j * (sP ^ e.1 * uP ^ e.2.1 * vP ^ e.2.2))) =
      evalTr K⁻¹ (reqTriple p e) := by
  unfold reqTriple
  rw [evalTr_trLin]
  ext i j
  simp only [Matrix.of_apply, mom_suv hF]
  unfold lookOK at hl
  generalize suvPW e.1 e.2.1 e.2.2 = L at hl ⊢
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hl
    obtain ⟨hx, hL⟩ := hl
    simp only [List.map_cons, List.sum_cons, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      ih hL]
    congr 1
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hx
    rw [ht, Option.getD_some]
    have := table_moments hF _ (mem_of_lookup ht)
    rw [← this]

theorem pair_posDef {a b c : ℚ} (hb : 0 < b) (hba : b ≤ a) (hbc : b ≤ c) (z : Pair) :
    (pairMatrix a b c z).PosDef := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have ha' : (b : ℝ) ≤ a := by exact_mod_cast hba
  have hc' : (b : ℝ) ≤ c := by exact_mod_cast hbc
  exact precision_pos (by linarith) (by linarith) (by linarith) z.1 z.2

theorem gaussMat_eq {a b c : ℚ} (hb : 0 < b) (hba : b ≤ a) (hbc : b ≤ c) (p : ℕ)
    (e : ℕ × ℕ × ℕ) (hl : lookOK p e = true) (z : Pair) :
    gaussMat a b c p e z = ((Real.sqrt Real.pi) ^ 27 / (Real.sqrt (pairMatrix a b c z).det) ^ 9) •
      evalTr (pairMatrix a b c z)⁻¹ (reqTriple p e) := by
  have hK := pair_posDef hb hba hbc z
  obtain ⟨F, hF⟩ := exists_moment hK
  rw [← moments_reqTriple hF p e hl]
  ext i j
  simp only [gaussMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [gaussian_polynomial_integral hK hF, mul_comm]

/-- Every request integral, as an exact multiple of the common scale. -/
theorem request_integral {a b c : ℚ} (hb : 0 < b) (hba : b ≤ a) (hbc : b ≤ c) (p : ℕ)
    (e : ℕ × ℕ × ℕ) (κ : Kind) (hl : lookOK p e = true)
    (hs : κ = .scalar → (reqTriple p e).2.1 = [] ∧ (reqTriple p e).2.2 = [])
    (hok : rfOK (kindRF a b c κ (reqTriple p e)) = true) :
    (∫ z, conM κ z (gaussMat a b c p e z) ∂law.prod law) =
      gaussianCommonScale (b : ℝ) * (reqVal a b c p e κ : ℝ) := by
  have h (z : Pair) : conM κ z (gaussMat a b c p e z) =
      contractVal κ z (pairMatrix a b c z)⁻¹ (reqTriple p e) *
        ((Real.sqrt Real.pi) ^ 27 / (Real.sqrt (pairMatrix a b c z).det) ^ 9) := by
    rw [gaussMat_eq hb hba hbc p e hl, conM_smul, conM_evalTr κ z _ _ hs, mul_comm]
  simp_rw [h]
  exact kind_integral hb hba hbc κ _ hok

#print axioms moments_reqTriple
#print axioms gaussMat_eq
#print axioms request_integral

end

end FCP.BFSSFixed52RequestIntegral
