import LiteralSections
import NativeFive
import ReducedData

/-! The degree-14 reduced trial in the literal model, and its five-family energy identity.

* `reducedTrial M v` is a Schwartz function `Boson 2 → Fermion 2` for any `AlgebraData 2` and seed
  `v`; `reduced_apply` displays it. The common dilation is absorbed exactly: widths are divided by
  `dil²` and the coefficient of `s^k P_l` is multiplied by `dil^(14 − 2k − deg l)`, which is the
  dilated trial times the constant `dil^14`.
* `reduced_energy`, `reduced_mass` (unconditional): its weighted literal charge energy and its mass
  as integrals of the native `M, τ, β, y, v` Gram functions of the 11 selected sections.

Both identities hold for every seed. They evaluate nothing: see `ReducedSource.lean` for the source
identities that remain hypotheses. -/

set_option linter.unusedSectionVars false

namespace FCP.ReducedTrial

open MeasureTheory SchwartzMap OAI.BFSSQuantum
open FCP.BFSSFixed52ChargeIBP FCP.BFSSFixed52NativeClifford
open FCP.BFSSFixed52ProfileSchwartz
open Data
open scoped InnerProductSpace LineDeriv

noncomputable section

/-! ### The trial -/

def term (L : List Term) (i : Fin L.length) : Term := L.get i

/-- Section, radial power, degree and dilated coefficient of a term. -/
def tl (L : List Term) (i : Fin L.length) : ℕ × ℕ := (term L i).1
def tk (L : List Term) (i : Fin L.length) : ℕ := (term L i).2.1
def tn (L : List Term) (i : Fin L.length) : ℕ := (term L i).1.2
def tcQ (L : List Term) (i : Fin L.length) : ℚ :=
  (term L i).2.2 * dil ^ (14 - (2 * (term L i).2.1 + (term L i).1.2))
def tc (L : List Term) (i : Fin L.length) : ℝ := tcQ L i

/-- The exponent `14 − 2k − deg` never truncates, and parities are as listed. -/
theorem data_ok : (evenTerms.all fun t => decide (2 * t.2.1 + t.1.2 ≤ 14 ∧ t.1.2 % 2 = 0)) = true ∧
    (oddTerms.all fun t => decide (2 * t.2.1 + t.1.2 ≤ 14 ∧ t.1.2 % 2 = 1)) = true := by
  decide +kernel

theorem even_sign (i : Fin evenTerms.length) : (-1 : ℝ) ^ tn evenTerms i = 1 := by
  have h := of_decide_eq_true (List.all_eq_true.mp data_ok.1 _ (List.get_mem evenTerms i))
  exact Even.neg_one_pow (Nat.even_iff.mpr h.2)

theorem odd_sign (i : Fin oddTerms.length) : (-1 : ℝ) ^ tn oddTerms i = -1 := by
  have h := of_decide_eq_true (List.all_eq_true.mp data_ok.2 _ (List.get_mem oddTerms i))
  exact Odd.neg_one_pow (Nat.odd_iff.mpr h.2)

theorem width_ok : (0 : ℚ) < bLong / dil ^ 2 ∧ bLong / dil ^ 2 ≤ aEven / dil ^ 2 ∧
    bLong / dil ^ 2 ≤ aOdd / dil ^ 2 := by decide +kernel

/-- The two averaged Gaussian profiles. -/
def FE : 𝓢(Boson 2, ℝ) :=
  profileSchwartz (a := ((aEven / dil ^ 2 : ℚ) : ℝ)) (b := ((bLong / dil ^ 2 : ℚ) : ℝ))
    (by exact_mod_cast width_ok.1) (by exact_mod_cast width_ok.2.1)
def FO : 𝓢(Boson 2, ℝ) :=
  profileSchwartz (a := ((aOdd / dil ^ 2 : ℚ) : ℝ)) (b := ((bLong / dil ^ 2 : ℚ) : ℝ))
    (by exact_mod_cast width_ok.1) (by exact_mod_cast width_ok.2.2)

theorem FE_even (x : Boson 2) : FE (-x) = FE x := profile_even _ _ x
theorem FO_even (x : Boson 2) : FO (-x) = FO x := profile_even _ _ x

variable (M : AlgebraData 2) (v : Fermion 2)

/-- The section of a term. -/
def tp (L : List Term) (i : Fin L.length) : Boson 2 → Fermion 2 := sec M v (tl L i)

theorem tp_growth (L : List Term) (i : Fin L.length) : (tp M v L i).HasTemperateGrowth :=
  sec_growth M v _

theorem tp_hom (L : List Term) (i : Fin L.length) : Hom (tn L i) (tp M v L i) :=
  fun t X => sec_hom M v _ t X

/-- **The degree-14 reduced trial.** -/
def reducedTrial : 𝓢(Boson 2, Fermion 2) :=
  trial2 FE FO (tc evenTerms) (tk evenTerms) (tp_growth M v evenTerms)
    (tc oddTerms) (tk oddTerms) (tp_growth M v oddTerms)

theorem reduced_apply (X : Boson 2) : reducedTrial M v X =
    FE X • (∑ i, (tc evenTerms i * (‖X‖ ^ 2) ^ tk evenTerms i) • sec M v (tl evenTerms i) X) +
      FO X • ∑ i, (tc oddTerms i * (‖X‖ ^ 2) ^ tk oddTerms i) • sec M v (tl oddTerms i) X :=
  trial2_apply _ _ _ _ _ _ _ _ X

/-! ### The unconditional identities -/

/-- Block density of a term list for given Gram functions of sections. -/
def blk (u : Boson 2 → ℝ) (F : 𝓢(Boson 2, ℝ)) (L : List Term)
    (gm gt gb : ℕ × ℕ → ℕ × ℕ → Boson 2 → ℝ) (x : Boson 2) : ℝ :=
  blockD u F (tc L) (tk L) (tn L) (fun i j => gm (tl L i) (tl L j)) (fun i j => gt (tl L i) (tl L j))
    (fun i j => gb (tl L i) (tl L j)) x

def mas (F : 𝓢(Boson 2, ℝ)) (L : List Term) (gm : ℕ × ℕ → ℕ × ℕ → Boson 2 → ℝ) (x : Boson 2) : ℝ :=
  massD F (tc L) (tk L) (fun i j => gm (tl L i) (tl L j)) x

def crs (gy gv : ℕ × ℕ → ℕ × ℕ → Boson 2 → ℝ) (x : Boson 2) : ℝ :=
  crossD FE FO (tc evenTerms) (tk evenTerms) (tc oddTerms) (tk oddTerms)
    (fun i j => gy (tl evenTerms i) (tl oddTerms j)) (fun i j => gv (tl evenTerms i) (tl oddTerms j)) x

/-- **Energy of the reduced trial**: the literal charge, five families, 11 sections. -/
theorem reduced_energy :
    chargeEnergy M (reducedTrial M v) =
      (∫ x, blk (un M) FE evenTerms (fun l r => gM (sec M v l) (sec M v r))
          (fun l r => gT (sec M v l) (sec M v r)) (fun l r => bG M (sec M v l) (sec M v r)) x) +
        (∫ x, blk (un M) FO oddTerms (fun l r => gM (sec M v l) (sec M v r))
          (fun l r => gT (sec M v l) (sec M v r)) (fun l r => bG M (sec M v l) (sec M v r)) x) +
        ∫ x, crs (fun l r => yG M (sec M v l) (sec M v r)) (fun l r => vG M (sec M v l) (sec M v r)) x :=
  native_five_family M FE FO FE_even FO_even _ _ _ (tp_growth M v evenTerms) (tp_hom M v evenTerms)
    even_sign _ _ _ (tp_growth M v oddTerms) (tp_hom M v oddTerms) odd_sign

/-- **Mass of the reduced trial.** -/
theorem reduced_mass : ∫ x, ‖reducedTrial M v x‖ ^ 2 =
    (∫ x, mas FE evenTerms (fun l r => gM (sec M v l) (sec M v r)) x) +
      ∫ x, mas FO oddTerms (fun l r => gM (sec M v l) (sec M v r)) x :=
  five_family_mass FE FO FE_even FO_even _ _ _ (tp_growth M v evenTerms) (tp_hom M v evenTerms)
    even_sign _ _ _ (tp_growth M v oddTerms) (tp_hom M v oddTerms) odd_sign

end

#print axioms reduced_apply
#print axioms reduced_energy
#print axioms reduced_mass

end FCP.ReducedTrial
