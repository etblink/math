import NativeSupport
import NativeComplete

/-! LOCAL CANDIDATE (not staged, not qualified). Native seed characterization: assembly.

`Inv v` : `v` is annihilated by Lean's eight original star-plane generators `planeK pairedAlgebraData i`
(`i ≠ 8`) and by the colour generators `sourceFiberFermionColorGenerator pairedAlgebraData c`, `c = 1, 2`.

* `coord_line` : there are constants `κ s` (from the certificate) with `x(s) = κ s · x(sR)` for every invariant
  `v`, every state `s`, where `x = packedCarrier.symm v` and `sR` is the state of the certificate root.
* `invariant_line` : any two invariant vectors are proportional; a nonzero invariant `w` spans the invariant space.

The certificate checks enter as the hypothesis `hchk` here; `NativeUniquenessFinal` discharges it with the
kernel-checked segments. -/
set_option autoImplicit false
set_option maxRecDepth 100000

namespace FCP.NativeUniqueness
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSMSYPackedCarrier FCP.BFSSP3AuxHardyG18G
open FCP.BFSSSU2PhysicalDomainL6G6K
open FCP.NativePhase FCP.NativeCompute FCP.NativeGenerators FCP.NativeTermData FCP.NativeExact
open FCP.NativeTermLink FCP.NativeSupport FCP.NativeCertData FCP.NativeComplete

def Inv (v : Fermion 2) : Prop :=
  (∀ i : SpaceIndex, i ≠ 8 → planeK pairedAlgebraData i v = 0) ∧
  sourceFiberFermionColorGenerator pairedAlgebraData (1 : Fin 3) v = 0 ∧
  sourceFiberFermionColorGenerator pairedAlgebraData (2 : Fin 3) v = 0

/-! Rows of the certificate are sums of generator rows. -/
theorem xN_out (x : PackedCoordinates) (s : ℕ) (hs : ¬ s < 2 ^ 24) : xN x s = 0 := by
  unfold xN; exact dite_eq_right hs

theorem unitQ_pos (e : ℕ) : Pos (unitQ e) := by
  unfold unitQ Pos; split_ifs <;> simp

theorem genRow_pos (g m : ℕ) : ∀ t ∈ genRow g m, Pos t.2 := by
  intro t ht
  unfold genRow at ht
  split_ifs at ht
  · simp only [fastRow, List.mem_map] at ht
    obtain ⟨f, _, rfl⟩ := ht
    exact unitQ_pos _
  · simp at ht

theorem zipCheck_sound (x : PackedCoordinates) : ∀ (L : List (ℕ × GQ)) (cs : List ℕ) (row : Row),
    (∀ t ∈ L, Pos t.2) → zipCheck cert n L cs = some row →
      RowPos row ∧ dotC (fun k => xN x (recAt cert n k).st) row = (L.map fun t => toC t.2 * xN x t.1).sum
  | [], [], row, _, h => by
    simp only [zipCheck, Option.some.injEq] at h
    subst h
    exact ⟨fun e he => by simp at he, by simp [dotC]⟩
  | [], _ :: _, _, _, h => by simp [zipCheck] at h
  | _ :: _, [], _, _, h => by simp [zipCheck] at h
  | t :: ts, c :: cs, row, hp, h => by
    unfold zipCheck at h
    split_ifs at h with hc
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ihp, ih⟩ := zipCheck_sound x ts cs r (fun u hu => hp u (by simp [hu])) hr
      refine ⟨?_, ?_⟩
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · exact hp t (by simp)
        · exact ihp e he
      · simp only [dotC, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih, hc.1]

theorem filter_sum (x : PackedCoordinates) (hsup : ∀ s, s < 2 ^ 24 → xN x s ≠ 0 → inZ s = true) :
    ∀ L : List (ℕ × GQ), ((L.filter fun t => inZ t.1 && !qisZero t.2).map fun t => toC t.2 * xN x t.1).sum =
      (L.map fun t => toC t.2 * xN x t.1).sum
  | [] => rfl
  | t :: L => by
    have ih := filter_sum x hsup L
    by_cases hk : (inZ t.1 && !qisZero t.2) = true
    · rw [List.filter_cons, ite_eq_left hk]
      simp only [List.map_cons, List.sum_cons, ih]
    · rw [List.filter_cons, ite_eq_right hk]
      simp only [List.map_cons, List.sum_cons, ih]
      have h0 : toC t.2 * xN x t.1 = 0 := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_false] at hk
        by_cases hz : inZ t.1 = true
        · rw [qisZero_sound (by simpa using hk hz), zero_mul]
        · by_cases hs : t.1 < 2 ^ 24
          · have : xN x t.1 = 0 := by
              by_contra hne; exact hz (hsup t.1 hs hne)
            rw [this, mul_zero]
          · rw [xN_out x _ hs, mul_zero]
      rw [h0, zero_add]

/-- Every derived row of the certificate vanishes on the coordinates of an invariant vector. -/
theorem derived_rows (v : Fermion 2) (hv : Inv v) (e : Rec) (row : Row)
    (h : derive cert n genRow inZ e = some row) :
    RowPos row ∧ dotC (fun k => xN (packedCarrier.symm v) (recAt cert n k).st) row = 0 := by
  obtain ⟨hp, h1, h2⟩ := hv
  set x := packedCarrier.symm v
  have hrows : ∀ g < 38, ∀ m : Fin (2 ^ 24), rowN x m (tn g) = 0 :=
    fun g hg m => invariant_rows v hp h1 h2 g hg m
  have hsup : ∀ s, s < 2 ^ 24 → xN x s ≠ 0 → inZ s = true := fun s hs hx => support x hrows s hs hx
  unfold derive at h
  rw [keepM_eq_filter inZ _ none (by simp)] at h
  have hpos : ∀ t ∈ (genRow e.g e.m).filter (fun t => inZ t.1 && !qisZero t.2), Pos t.2 :=
    fun t ht => genRow_pos e.g e.m t (List.mem_of_mem_filter ht)
  obtain ⟨hrp, hsum⟩ := zipCheck_sound x _ _ row hpos h
  refine ⟨hrp, ?_⟩
  rw [hsum, filter_sum x hsup]
  by_cases hgm : e.g < 38 ∧ e.m < 2 ^ 24
  · rw [genRow_sum x e.g hgm.1 ⟨e.m, hgm.2⟩]
    exact hrows e.g hgm.1 ⟨e.m, hgm.2⟩
  · rw [genRow, ite_eq_right hgm]; simp

/-- The certificate's line through the root, deterministically. -/
theorem coord_cert (c : ℕ → ℂ)
    (hchk : ∀ j < n, checkEntry cert n genRow inZ j = true ∧ finalEntry cert n T r0 j = true)
    (hrows : ∀ j < n, (recAt cert n j).time ≠ 0 →
      ∀ row, derive cert n genRow inZ (recAt cert n j) = some row → RowPos row ∧ dotC c row = 0)
    (j : ℕ) (hj : j < n) :
    c j = (if (find_at cert n 40 T j).2.2 then 0 else toC (find_at cert n 40 T j).2.1) * c r0 := by
  have hg := all_valid c cert n genRow inZ (fun j hj => (hchk j hj).1) hrows T
  rcases hf : find_at cert n 40 T j with ⟨g, ρ, d⟩
  obtain ⟨_, e1, e2⟩ := find_at_sound c cert n 40 T j g ρ d hg hf
  have hfin := (hchk j hj).2
  unfold finalEntry at hfin
  rw [hf] at hfin
  simp only [Bool.or_eq_true, beq_iff_eq] at hfin
  cases d
  · simp only [Bool.false_eq_true, false_or] at hfin
    simp only [Bool.false_eq_true, ite_false]
    rw [e1, hfin]
  · simp only [ite_true, zero_mul]
    rw [e1, e2 rfl, mul_zero]

/-- The constant of state `s` on the certificate line (zero off the zero-weight states). -/
noncomputable def kappa (s : ℕ) : ℂ :=
  if h : ∃ j < n, (recAt cert n j).st = s then
    (if (find_at cert n 40 T h.choose).2.2 then 0 else toC (find_at cert n 40 T h.choose).2.1)
  else 0

def sR : ℕ := (recAt cert n r0).st

theorem coord_line
    (hchk : ∀ j < n, checkEntry cert n genRow inZ j = true ∧ finalEntry cert n T r0 j = true)
    (v : Fermion 2) (hv : Inv v) (s : ℕ) :
    xN (packedCarrier.symm v) s = kappa s * xN (packedCarrier.symm v) sR := by
  set x := packedCarrier.symm v
  set c : ℕ → ℂ := fun k => xN x (recAt cert n k).st
  have hrows : ∀ j < n, (recAt cert n j).time ≠ 0 →
      ∀ row, derive cert n genRow inZ (recAt cert n j) = some row → RowPos row ∧ dotC c row = 0 :=
    fun j _ _ row h => derived_rows v hv _ row h
  obtain ⟨hp, h1, h2⟩ := hv
  have hrowsN : ∀ g < 38, ∀ m : Fin (2 ^ 24), rowN x m (tn g) = 0 :=
    fun g hg m => invariant_rows v hp h1 h2 g hg m
  by_cases hex : ∃ j < n, (recAt cert n j).st = s
  · rw [kappa, dite_eq_left hex]
    have hj := hex.choose_spec
    have e := coord_cert c hchk hrows _ hj.1
    simp only [c, hj.2] at e
    rw [e]; rfl
  · rw [kappa, dite_eq_right hex, zero_mul]
    by_contra hne
    by_cases hs : s < 2 ^ 24
    · exact hex (complete s hs (support x hrowsN s hs hne))
    · exact hne (xN_out x s hs)

theorem xN_eval (x : PackedCoordinates) (m : Fin (2 ^ 24)) : xN x m.val = x m := by
  simp [xN]

/-- Any two invariant vectors are proportional (dimension at most one). -/
theorem invariant_pair
    (hchk : ∀ j < n, checkEntry cert n genRow inZ j = true ∧ finalEntry cert n T r0 j = true)
    (v w : Fermion 2) (hv : Inv v) (hw : Inv w) :
    xN (packedCarrier.symm v) sR • w = xN (packedCarrier.symm w) sR • v := by
  apply packedCarrier.symm.injective
  rw [map_smul, map_smul]
  ext m
  have ev := coord_line hchk v hv m.val
  have ew := coord_line hchk w hw m.val
  rw [xN_eval] at ev ew
  simp only [PiLp.smul_apply, smul_eq_mul]
  rw [ev, ew]
  ring

/-- A nonzero invariant vector spans the invariant space. -/
theorem invariant_line
    (hchk : ∀ j < n, checkEntry cert n genRow inZ j = true ∧ finalEntry cert n T r0 j = true)
    (w : Fermion 2) (hw : Inv w) (hw0 : w ≠ 0) (v : Fermion 2) (hv : Inv v) : ∃ l : ℂ, v = l • w := by
  have hR : xN (packedCarrier.symm w) sR ≠ 0 := by
    intro h0
    apply hw0
    apply packedCarrier.symm.injective
    rw [map_zero]
    ext m
    have ew := coord_line hchk w hw m.val
    rw [xN_eval, h0, mul_zero] at ew
    simp [ew]
  refine ⟨(xN (packedCarrier.symm w) sR)⁻¹ * xN (packedCarrier.symm v) sR, ?_⟩
  have hp := invariant_pair hchk v w hv hw
  calc v = ((xN (packedCarrier.symm w) sR)⁻¹ * xN (packedCarrier.symm w) sR) • v := by
        rw [inv_mul_cancel₀ hR, one_smul]
    _ = (xN (packedCarrier.symm w) sR)⁻¹ • (xN (packedCarrier.symm w) sR • v) := mul_smul _ _ _
    _ = (xN (packedCarrier.symm w) sR)⁻¹ • (xN (packedCarrier.symm v) sR • w) := by rw [hp]
    _ = _ := (mul_smul _ _ _).symm

#print axioms coord_line
#print axioms invariant_pair
#print axioms invariant_line

end FCP.NativeUniqueness
