import NativeTermLink
import NativeInZSpec

/-! LOCAL CANDIDATE (not staged, not qualified). Invariant vectors vanish off the zero-weight states.

The four torus planes `P07, P13, P25, P46` (generators `14, 16, 23, 31`) are commutators of star planes. Their
terms pair the two Majoranas of one mode, so their rows are diagonal: at every state `m` the row is
`2 i F_k(m) · x(m)`, with `F_k` the reference torus weight of `NativeCompute`. Hence `x(m) ≠ 0` forces
`F0 = F1 = F2 = F3 = 0` at `m`, which is `inZ m` (`NativeInZSpec.inZ_iff`). -/
set_option autoImplicit false
set_option maxRecDepth 100000

namespace FCP.NativeSupport
open OAI.BFSSQuantum FCP.BFSSS1V0 FCP.BFSSSU2GaugeG1A FCP.BFSSMSYPackedCarrier FCP.BFSSP3AuxHardyG18G
open FCP.BFSSSU2PhysicalDomainL6G6K
open FCP.NativePhase FCP.NativeCompute FCP.NativeGenerators FCP.NativeTermData FCP.NativeExact
open FCP.NativeTermLink FCP.NativeInZSpec

theorem prefPar_succ (m i : ℕ) : prefPar m (i + 1) = (prefPar m i ^^ m.testBit i) := rfl


theorem torus_val (m i : ℕ) (s : ℕ) (hs : s < 2) (hi : i < 24) (c : ℤ) :
    toC (termVal (prefMask m) (i, s, i, 1 - s, c)) =
      ((c * (if s = 0 then 1 else -1) * (1 - 2 * (b2n (m.testBit i) : ℤ)) : ℤ) : ℂ) * Complex.I := by
  rw [toC_termVal]
  have h1 : (prefMask m).testBit (i + 1) = (prefPar m i ^^ m.testBit i) := by
    rw [prefMask_spec m (i + 1) (by omega), prefPar_succ]
  have h0 : (prefMask m).testBit i = prefPar m i := prefMask_spec m i (by omega)
  rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
  · simp only [phaseExp, Nat.add_zero, h0, h1, show (1 : ℕ) - 0 = 1 from rfl]
    have d1 : decide (i < i + 1) = true := by simp
    have d0 : decide (i < i) = false := by simp
    rw [d1, d0]
    cases prefPar m i <;> cases m.testBit i <;> simp [b2n, iPow, pow_succ]
  · simp only [phaseExp, Nat.add_zero, h0, h1, show (1 : ℕ) - 1 = 0 from rfl]
    have d1 : decide (i < i + 1) = true := by simp
    have d0 : decide (i < i) = false := by simp
    rw [d1, d0]
    cases prefPar m i <;> cases m.testBit i <;> simp [b2n, iPow, pow_succ]


/-- Shape of a same-mode pair term. -/
def Diag (u : Term) : Prop := u.2.2.1 = u.1 ∧ u.2.2.2.1 = 1 - u.2.1 ∧ u.2.1 < 2 ∧ u.1 < 24

instance (u : Term) : Decidable (Diag u) := by unfold Diag; infer_instance

def dcoef (m : ℕ) (u : Term) : ℤ := u.2.2.2.2 * (if u.2.1 = 0 then 1 else -1) * (1 - 2 * (b2n (m.testBit u.1) : ℤ))

theorem diag_sum (m : ℕ) : ∀ L : List Term, (∀ u ∈ L, Diag u) →
    (L.map fun u => toC (termVal (prefMask m) u)).sum = (((L.map (dcoef m)).sum : ℤ) : ℂ) * Complex.I
  | [], _ => by simp
  | u :: L, hL => by
    obtain ⟨ip, sp, iq, sq, c⟩ := u
    have hu : Diag (ip, sp, iq, sq, c) := hL _ List.mem_cons_self
    dsimp only [Diag] at hu
    obtain ⟨h1, h2, h3, h4⟩ := hu
    subst h1 h2
    rw [List.map_cons, List.sum_cons, torus_val m iq sp h3 h4 c, diag_sum m L (fun v hv => hL v (by simp [hv])),
      List.map_cons, List.sum_cons]
    simp only [dcoef]
    push_cast; ring

/-- Diagonal rows: every state is `m` itself. -/
theorem rowN_diag (x : PackedCoordinates) (m : Fin (2 ^ 24)) : ∀ L : List Term, (∀ u ∈ L, Diag u) →
    rowN x m L = (L.map fun u => toC (termVal (prefMask m.val) u)).sum * xN x m.val
  | [], _ => by simp [rowN]
  | u :: L, hL => by
    have hu := hL u (by simp)
    have ih := rowN_diag x m L (fun v hv => hL v (by simp [hv]))
    simp only [rowN] at ih ⊢
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, toC_termVal, add_mul]
    congr 2
    rw [hu.1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem pc3T_bits (d : ℕ) (hd : d < 8) :
    pc3T d = b2n (d.testBit 0) + b2n (d.testBit 1) + b2n (d.testBit 2) := by
  interval_cases d <;> decide

theorem digit_bit (m a c : ℕ) (hc : c < 3) : ((m >>> (3 * a)) % 8).testBit c = m.testBit (3 * a + c) := by
  rw [show (8 : ℕ) = 2 ^ 3 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hc, Nat.add_comm]

theorem digitPc_bits (m a : ℕ) : digitPc m a =
    b2n (m.testBit (3 * a)) + b2n (m.testBit (3 * a + 1)) + b2n (m.testBit (3 * a + 2)) := by
  unfold digitPc
  rw [pc3T_bits _ (Nat.mod_lt _ (by norm_num)), digit_bit m a 0 (by norm_num), digit_bit m a 1 (by norm_num),
    digit_bit m a 2 (by norm_num), Nat.add_zero]

theorem diag_14 : ∀ u ∈ tn 14, Diag u := by decide

theorem torus_14 (m : ℕ) : ((tn 14).map (dcoef m)).sum = 2 * F0 m := by
  simp only [tn, tn14, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dcoef, F0, tw,
    digitPc_bits]
  norm_num
  ring

theorem diag_16 : ∀ u ∈ tn 16, Diag u := by decide

theorem torus_16 (m : ℕ) : ((tn 16).map (dcoef m)).sum = 2 * F1 m := by
  simp only [tn, tn16, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dcoef, F1, tw,
    digitPc_bits]
  norm_num
  ring

theorem diag_23 : ∀ u ∈ tn 23, Diag u := by decide

theorem torus_23 (m : ℕ) : ((tn 23).map (dcoef m)).sum = 2 * F2 m := by
  simp only [tn, tn23, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dcoef, F2, tw,
    digitPc_bits]
  norm_num
  ring

theorem diag_31 : ∀ u ∈ tn 31, Diag u := by decide

theorem torus_31 (m : ℕ) : ((tn 31).map (dcoef m)).sum = 2 * F3 m := by
  simp only [tn, tn31, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dcoef, F3, tw,
    digitPc_bits]
  norm_num
  ring


/-- Support: an invariant vector's coordinates vanish off the zero-weight states. -/
theorem support (x : PackedCoordinates) (hrows : ∀ g < 38, ∀ m : Fin (2 ^ 24), rowN x m (tn g) = 0)
    (s : ℕ) (hs : s < 2 ^ 24) (hx : xN x s ≠ 0) : inZ s = true := by
  rw [inZ_iff s hs]
  have key : ∀ g, (∀ u ∈ tn g, Diag u) → g < 38 → ((tn g).map (dcoef s)).sum = 0 := by
    intro g hd hg
    have h := hrows g hg ⟨s, hs⟩
    rw [rowN_diag x ⟨s, hs⟩ _ hd, diag_sum s _ hd] at h
    have h0 : ((((tn g).map (dcoef s)).sum : ℤ) : ℂ) = 0 := by
      rcases mul_eq_zero.mp h with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · exact h2
        · exact absurd h2 Complex.I_ne_zero
      · exact absurd h1 hx
    exact_mod_cast h0
  have k0 := key 14 diag_14 (by norm_num)
  have k1 := key 16 diag_16 (by norm_num)
  have k2 := key 23 diag_23 (by norm_num)
  have k3 := key 31 diag_31 (by norm_num)
  rw [torus_14] at k0; rw [torus_16] at k1; rw [torus_23] at k2; rw [torus_31] at k3
  omega

#print axioms support

end FCP.NativeSupport
