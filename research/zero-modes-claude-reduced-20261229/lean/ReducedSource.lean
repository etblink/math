import ReducedTrial
import BFSSFixed52TrialRows

/-! The remaining source identities of the reduced trial, and what follows from them.

* `scope_*`: kernel checks of the selection against the literal row list and the frozen records:
  11 sections, 41 rows, 58 terms, 36 + 36 + 61 + 30 + 30 = 193 records, 1,035 coefficients.
* `Source M v N`: the 193 polynomial identities "native Gram function = `N` · frozen polynomial".
  **This is a hypothesis.** It is the part of the FIXED52 O5 problem that the reduced trial needs,
  with one common `N`. No `ν` or `t` record occurs.
* `reduced_energy_frozen`, `reduced_mass_frozen`: under `Source`, the literal energy is `N · Aloc`
  and the mass `N · Mloc`, with `Aloc`, `Mloc` explicit scalar integrals.

Not proved here: `Source` for the literal seed; the inequality `23 Aloc < 10 Mloc`; and that the
normalized trial is a Haar-fixed vector of the charge domain with the weighted graph identity, as
`AngularEndpoint.kernel_of_ratio` requires. -/

set_option linter.unusedSectionVars false

namespace FCP.ReducedTrial

open MeasureTheory SchwartzMap OAI.BFSSQuantum
open FCP.BFSSFixed52ChargeIBP FCP.BFSSFixed52NativeClifford
open FCP.BFSSFixed52TrialRows
open Data
open scoped InnerProductSpace LineDeriv

/-! ### Kernel checks of the selection -/

/-- The 11 sections. -/
def evenSec : List Sec := [(0, 2), (0, 6), (1, 4), (1, 6), (1, 8)]
def oddSec : List Sec := [(0, 1), (0, 3), (0, 5), (0, 7), (1, 5), (1, 7)]

/-- Stored rows of an ordered pair; `sym` records are stored once. -/
def look (recs : List ((Sec × Sec) × List BFSSFixed52TrialRows.Row)) (sym : Bool) (l r : Sec) :
    List BFSSFixed52TrialRows.Row :=
  match recs.lookup (l, r) with
  | some R => R
  | none => if sym then (recs.lookup (r, l)).getD [] else []

theorem scope_terms : evenTerms.length + oddTerms.length = 58 ∧
    (evenTerms.all fun t => decide (t.1 ∈ evenSec)) = true ∧
    (oddTerms.all fun t => decide (t.1 ∈ oddSec)) = true ∧
    (evenSec.all fun l => evenTerms.any fun t => decide (t.1 = l)) = true ∧
    (oddSec.all fun l => oddTerms.any fun t => decide (t.1 = l)) = true := by decide +kernel

theorem scope_rows : ((evenSec ++ oddSec).flatMap rowsAt).length = 41 ∧
    ((evenSec ++ oddSec).flatMap rowsAt).Nodup := by decide +kernel

/-- All pairs of one list, and of two lists. -/
def prs (A B : List Sec) : List (Sec × Sec) := A.flatMap fun l => B.map fun r => (l, r)

/-- Every pair that the trial uses is on the selected list, up to order for symmetric families. -/
def covers (P : List (Sec × Sec)) (sym : Bool) (Q : List (Sec × Sec)) : Bool :=
  Q.all fun p => decide (p ∈ P) || (sym && decide ((p.2, p.1) ∈ P))

theorem scope_pairs :
    covers massPairs true (prs evenSec evenSec ++ prs oddSec oddSec) = true ∧
    covers tauPairs true (prs evenSec evenSec ++ prs oddSec oddSec) = true ∧
    covers betaPairs false (prs evenSec evenSec ++ prs oddSec oddSec) = true ∧
    covers yPairs true (prs evenSec oddSec) = true ∧ covers vPairs true (prs evenSec oddSec) = true ∧
    massPairs.length + tauPairs.length + betaPairs.length + yPairs.length + vPairs.length = 193 := by
  decide +kernel

/-- Number of stored coefficients on a pair list. -/
def ncoef (recs : List ((Sec × Sec) × List BFSSFixed52TrialRows.Row)) (P : List (Sec × Sec)) : ℕ :=
  (P.map fun p => (look recs false p.1 p.2).length).sum

set_option maxRecDepth 100000 in
theorem scope_coefficients :
    ncoef rec_mass massPairs = 191 ∧ ncoef rec_tau tauPairs = 147 ∧ ncoef rec_beta betaPairs = 322 ∧
    ncoef rec_y yPairs = 180 ∧ ncoef rec_v vPairs = 195 ∧ 191 + 147 + 322 + 180 + 195 = 1035 := by
  decide +kernel

noncomputable section

/-! ### Frozen polynomials -/

/-- The third invariant `v = det(Xᵀ X)` of the `3 × 3` colour Gram matrix. -/
def detG (x : Boson 2) : ℝ :=
  Matrix.det (Matrix.of fun a b : FCP.BFSSFixed52.TrialColor => ∑ i : SpaceIndex, x (i, a) * x (i, b))

/-- `Σ c sⁱ uˡ vⁿ` over a frozen record. -/
def frz (recs : List ((Sec × Sec) × List BFSSFixed52TrialRows.Row)) (sym : Bool) (l r : Sec)
    (x : Boson 2) : ℝ :=
  ((look recs sym l r).map fun row => (row.2.2 : ℝ) * ((‖x‖ ^ 2) ^ row.1.1 *
    FCP.BFSSFixed52.invariantU (FCP.BFSSFixed52.trialCoordinates x) ^ row.1.2.1 *
      detG x ^ row.1.2.2)).sum

/-- **Hypothesis**: the selected source identities, with one common constant `N`. The factors are
those of `native_charge_A`: `2N` for `β`; `N` and `√2 N` for one-sided `y` and `v`, hence `2N` for
the two-sided contractions `yG`, `vG`. -/
structure Source (M : AlgebraData 2) (v : Fermion 2) (N : ℝ) : Prop where
  mass : ∀ S ∈ [evenSec, oddSec], ∀ l ∈ S, ∀ r ∈ S, ∀ x,
    gM (sec M v l) (sec M v r) x = N * frz rec_mass true l r x
  tau : ∀ S ∈ [evenSec, oddSec], ∀ l ∈ S, ∀ r ∈ S, ∀ x,
    gT (sec M v l) (sec M v r) x = N * frz rec_tau true l r x
  beta : ∀ S ∈ [evenSec, oddSec], ∀ l ∈ S, ∀ r ∈ S, ∀ x,
    bG M (sec M v l) (sec M v r) x = N * (2 * frz rec_beta false l r x)
  y : ∀ l ∈ evenSec, ∀ r ∈ oddSec, ∀ x,
    yG M (sec M v l) (sec M v r) x = N * (2 * frz rec_y true l r x)
  v : ∀ l ∈ evenSec, ∀ r ∈ oddSec, ∀ x,
    vG M (sec M v l) (sec M v r) x = N * (2 * frz rec_v true l r x)

/-- The scalar energy integral. -/
def Aloc (u : Boson 2 → ℝ) : ℝ :=
  (∫ x, blk u FE evenTerms (frz rec_mass true) (frz rec_tau true)
      (fun l r x => 2 * frz rec_beta false l r x) x) +
    (∫ x, blk u FO oddTerms (frz rec_mass true) (frz rec_tau true)
      (fun l r x => 2 * frz rec_beta false l r x) x) +
    ∫ x, crs (fun l r x => 2 * frz rec_y true l r x) (fun l r x => 2 * frz rec_v true l r x) x

/-- The scalar mass integral. -/
def Mloc : ℝ :=
  (∫ x, mas FE evenTerms (frz rec_mass true) x) + ∫ x, mas FO oddTerms (frz rec_mass true) x

theorem tl_mem {L : List Term} {S : List Sec} (h : (L.all fun t => decide (t.1 ∈ S)) = true)
    (i : Fin L.length) : tl L i ∈ S :=
  of_decide_eq_true (List.all_eq_true.mp h _ (List.get_mem L i))

/-- A common factor of the Gram functions comes out of a block. -/
theorem blk_scale (u : Boson 2 → ℝ) (F : 𝓢(Boson 2, ℝ)) {L : List Term} {S : List Sec}
    (hL : (L.all fun t => decide (t.1 ∈ S)) = true) (N : ℝ)
    {gm gt gb gm' gt' gb' : Sec → Sec → Boson 2 → ℝ}
    (hm : ∀ l ∈ S, ∀ r ∈ S, ∀ x, gm l r x = N * gm' l r x)
    (ht : ∀ l ∈ S, ∀ r ∈ S, ∀ x, gt l r x = N * gt' l r x)
    (hb : ∀ l ∈ S, ∀ r ∈ S, ∀ x, gb l r x = N * gb' l r x) (x : Boson 2) :
    blk u F L gm gt gb x = N * blk u F L gm' gt' gb' x := by
  have h (i : Fin L.length) := tl_mem hL i
  simp only [blk, blockD, hm _ (h _) _ (h _), ht _ (h _) _ (h _), hb _ (h _) _ (h _)]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem mas_scale (F : 𝓢(Boson 2, ℝ)) {L : List Term} {S : List Sec}
    (hL : (L.all fun t => decide (t.1 ∈ S)) = true) (N : ℝ) {gm gm' : Sec → Sec → Boson 2 → ℝ}
    (hm : ∀ l ∈ S, ∀ r ∈ S, ∀ x, gm l r x = N * gm' l r x) (x : Boson 2) :
    mas F L gm x = N * mas F L gm' x := by
  have h (i : Fin L.length) := tl_mem hL i
  simp only [mas, massD, hm _ (h _) _ (h _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem crs_scale (N : ℝ) {gy gv gy' gv' : Sec → Sec → Boson 2 → ℝ}
    (hy : ∀ l ∈ evenSec, ∀ r ∈ oddSec, ∀ x, gy l r x = N * gy' l r x)
    (hv : ∀ l ∈ evenSec, ∀ r ∈ oddSec, ∀ x, gv l r x = N * gv' l r x) (x : Boson 2) :
    crs gy gv x = N * crs gy' gv' x := by
  have h (i : Fin evenTerms.length) := tl_mem scope_terms.2.1 i
  have h' (i : Fin oddTerms.length) := tl_mem scope_terms.2.2.1 i
  simp only [crs, crossD, hy _ (h _) _ (h' _), hv _ (h _) _ (h' _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable {M : AlgebraData 2} {v : Fermion 2} {N : ℝ}

/-- **Conditional**: the literal energy from the 193 source identities. -/
theorem reduced_energy_frozen (h : Source M v N) :
    chargeEnergy M (reducedTrial M v) = N * Aloc (un M) := by
  have hE : evenSec ∈ [evenSec, oddSec] := List.mem_cons_self
  have hO : oddSec ∈ [evenSec, oddSec] := List.mem_cons_of_mem _ List.mem_cons_self
  rw [reduced_energy, Aloc, mul_add, mul_add, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  exact congrArg₂ _ (congrArg₂ _
    (integral_congr_ae (Filter.Eventually.of_forall
      (blk_scale _ _ scope_terms.2.1 N (h.mass _ hE) (h.tau _ hE) (h.beta _ hE))))
    (integral_congr_ae (Filter.Eventually.of_forall
      (blk_scale _ _ scope_terms.2.2.1 N (h.mass _ hO) (h.tau _ hO) (h.beta _ hO)))))
    (integral_congr_ae (Filter.Eventually.of_forall (crs_scale N h.y h.v)))

/-- **Conditional**: the mass from the 36 mass identities. -/
theorem reduced_mass_frozen (h : Source M v N) : ∫ x, ‖reducedTrial M v x‖ ^ 2 = N * Mloc := by
  have hE : evenSec ∈ [evenSec, oddSec] := List.mem_cons_self
  have hO : oddSec ∈ [evenSec, oddSec] := List.mem_cons_of_mem _ List.mem_cons_self
  rw [reduced_mass, Mloc, mul_add, ← integral_const_mul, ← integral_const_mul]
  exact congrArg₂ _
    (integral_congr_ae (Filter.Eventually.of_forall
      (mas_scale _ scope_terms.2.1 N (h.mass _ hE))))
    (integral_congr_ae (Filter.Eventually.of_forall
      (mas_scale _ scope_terms.2.2.1 N (h.mass _ hO))))

/-- **Conditional**: the ratio in the form used by the endpoint, `κ A < ‖ψ‖²` with `κ = 23/10`. -/
theorem reduced_ratio (h : Source M v N) (hN : 0 < N) (hloc : 23 * Aloc (un M) < 10 * Mloc) :
    23 / 10 * chargeEnergy M (reducedTrial M v) < ∫ x, ‖reducedTrial M v x‖ ^ 2 := by
  rw [reduced_energy_frozen h, reduced_mass_frozen h]
  have := mul_lt_mul_of_pos_left hloc hN
  linarith

end

#print axioms scope_rows
#print axioms scope_pairs
#print axioms scope_coefficients
#print axioms reduced_energy_frozen
#print axioms reduced_mass_frozen
#print axioms reduced_ratio

end FCP.ReducedTrial
