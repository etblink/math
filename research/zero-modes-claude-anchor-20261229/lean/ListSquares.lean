import OAI.MathematicalPhysics.BFSS.Contrib.Kotler.BFSSFixed52SeedRecords

/-! Sums of squares of sparse record lists, without enumerating the index range.

A list `L : List (ℕ × ℤ)` stands for the function `i ↦ recordSum i L` (records with equal index add).
`nsq d L` splits the list by the bits of the index and stops at empty and one-element lists.
`nsq_eq`: it is the sum of squares over all `2^d` indices, for every list with indices below `2^d`. -/

namespace FCP.ListSquares
open FCP.BFSSFixed52

theorem rs_nil (i : ℕ) : recordSum i [] = 0 := rfl
theorem rs_cons (i : ℕ) (r : ℕ × ℤ) (L : List (ℕ × ℤ)) :
    recordSum i (r :: L) = (if i = r.1 then r.2 else 0) + recordSum i L := rfl

theorem rs_append (i : ℕ) (L L' : List (ℕ × ℤ)) :
    recordSum i (L ++ L') = recordSum i L + recordSum i L' := by
  induction L with
  | nil => rw [List.nil_append, rs_nil, zero_add]
  | cons r L ih => rw [List.cons_append, rs_cons, rs_cons, ih, add_assoc]

/-- Bit `k` of `n` is zero, by accelerated natural arithmetic. -/
def low0 (n k : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight n k) 2) 0

theorem low0_iff (n k : ℕ) : low0 n k = true ↔ n / 2 ^ k % 2 = 0 := by
  unfold low0
  rw [Nat.beq_eq]
  change (n >>> k) % 2 = 0 ↔ _
  rw [Nat.shiftRight_eq_div_pow]

/-- Records whose index has bit `k` equal to zero, or to one. -/
def z0 (k : ℕ) : List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => []
  | r :: L => match low0 r.1 k with
    | true => r :: z0 k L
    | false => z0 k L
def z1 (k : ℕ) : List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => []
  | r :: L => match low0 r.1 k with
    | true => z1 k L
    | false => r :: z1 k L

theorem z0_spec (k : ℕ) (L : List (ℕ × ℤ)) : (∀ r ∈ z0 k L, r ∈ L ∧ low0 r.1 k = true) ∧
    ∀ n, low0 n k = true → recordSum n (z0 k L) = recordSum n L := by
  induction L with
  | nil => exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩
  | cons r L ih =>
    rw [z0]
    cases h : low0 r.1 k with
    | true =>
      refine ⟨fun s hs => ?_, fun n hn => by rw [rs_cons, rs_cons, ih.2 n hn]⟩
      rcases List.mem_cons.mp hs with e | e
      · rw [e]; exact ⟨List.mem_cons_self, h⟩
      · exact ⟨List.mem_cons_of_mem _ (ih.1 s e).1, (ih.1 s e).2⟩
    | false =>
      refine ⟨fun s hs => ⟨List.mem_cons_of_mem _ (ih.1 s hs).1, (ih.1 s hs).2⟩, fun n hn => ?_⟩
      have : n ≠ r.1 := fun e => by rw [e, h] at hn; exact Bool.false_ne_true hn
      rw [rs_cons, ite_eq_right this, zero_add]
      exact ih.2 n hn

theorem z1_spec (k : ℕ) (L : List (ℕ × ℤ)) : (∀ r ∈ z1 k L, r ∈ L ∧ low0 r.1 k = false) ∧
    ∀ n, low0 n k = false → recordSum n (z1 k L) = recordSum n L := by
  induction L with
  | nil => exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩
  | cons r L ih =>
    rw [z1]
    cases h : low0 r.1 k with
    | false =>
      refine ⟨fun s hs => ?_, fun n hn => by rw [rs_cons, rs_cons, ih.2 n hn]⟩
      rcases List.mem_cons.mp hs with e | e
      · rw [e]; exact ⟨List.mem_cons_self, h⟩
      · exact ⟨List.mem_cons_of_mem _ (ih.1 s e).1, (ih.1 s e).2⟩
    | true =>
      refine ⟨fun s hs => ⟨List.mem_cons_of_mem _ (ih.1 s hs).1, (ih.1 s hs).2⟩, fun n hn => ?_⟩
      have : n ≠ r.1 := fun e => by rw [e, h] at hn; exact Bool.false_ne_true hn.symm
      rw [rs_cons, ite_eq_right this, zero_add]
      exact ih.2 n hn

/-- Sum of the values. -/
def tot : List (ℕ × ℤ) → ℤ
  | [] => 0
  | r :: L => Int.add r.2 (tot L)

def sq (z : ℤ) : ℕ := Nat.mul (Int.natAbs z) (Int.natAbs z)

theorem sq_cast (z : ℤ) : (sq z : ℤ) = z * z := Int.natAbs_mul_self

theorem tot_eq {n : ℕ} (L : List (ℕ × ℤ)) (h : ∀ r ∈ L, r.1 = n) : recordSum n L = tot L := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    rw [rs_cons, ite_eq_left (h r List.mem_cons_self).symm, ih fun s hs => h s (List.mem_cons_of_mem _ hs)]
    rfl

/-- Sum of squares by splitting on bits `d − 1, …, 0`. -/
def nsq : ℕ → List (ℕ × ℤ) → ℕ
  | 0, L => sq (tot L)
  | _ + 1, [] => 0
  | _ + 1, [r] => sq r.2
  | d + 1, r :: r' :: L => Nat.add (nsq d (z0 d (r :: r' :: L))) (nsq d (z1 d (r :: r' :: L)))

theorem nsq_from (d : ℕ) : ∀ (L : List (ℕ × ℤ)) (p : ℕ), (∀ r ∈ L, r.1 / 2 ^ d = p) →
    ∑ i ∈ Finset.range (2 ^ d), recordSum (2 ^ d * p + i) L * recordSum (2 ^ d * p + i) L = (nsq d L : ℤ) := by
  induction d with
  | zero =>
    intro L p h
    rw [pow_zero, Finset.sum_range_one, one_mul, add_zero, nsq, sq_cast,
      tot_eq L fun r hr => by simpa using h r hr]
  | succ d ih =>
    intro L p h
    match L, h with
    | [], _ => simp only [rs_nil, mul_zero, Finset.sum_const_zero, nsq, Nat.cast_zero]
    | [r], h =>
      have hr := h r List.mem_cons_self
      have hd := Nat.div_add_mod r.1 (2 ^ (d + 1))
      rw [hr] at hd
      have he (i : ℕ) : (2 ^ (d + 1) * p + i = r.1) ↔ i = r.1 % 2 ^ (d + 1) := by omega
      simp only [rs_cons, rs_nil, add_zero, nsq, he, ite_mul, zero_mul, mul_ite, mul_zero, sq_cast,
        Finset.sum_ite_eq', Finset.mem_range, Nat.mod_lt _ (Nat.two_pow_pos (d + 1)), ite_true]
    | r :: r' :: L, h =>
      have hp : 0 < 2 ^ d := Nat.two_pow_pos d
      have hdiv (n : ℕ) (hn : n / 2 ^ (d + 1) = p) : n / 2 ^ d / 2 = p := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hn
      have q (e i : ℕ) (hi : i < 2 ^ d) : (2 ^ d * (2 * p + e) + i) / 2 ^ d = 2 * p + e := by
        rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hi, add_zero]
      obtain ⟨a0, b0⟩ := z0_spec d (r :: r' :: L)
      obtain ⟨a1, b1⟩ := z1_spec d (r :: r' :: L)
      have h0 := ih (z0 d (r :: r' :: L)) (2 * p) fun s hs => by
        have h1 := hdiv _ (h s (a0 s hs).1)
        have h2 := (low0_iff _ _).mp (a0 s hs).2
        omega
      have h1 := ih (z1 d (r :: r' :: L)) (2 * p + 1) fun s hs => by
        have h1 := hdiv _ (h s (a1 s hs).1)
        have h2 : ¬ s.1 / 2 ^ d % 2 = 0 := fun e => by
          have := (low0_iff _ _).mpr e
          rw [(a1 s hs).2] at this; exact Bool.false_ne_true this
        omega
      rw [pow_succ, mul_two, Finset.sum_range_add, nsq]
      change _ = ((nsq d _ + nsq d _ : ℕ) : ℤ)
      rw [Nat.cast_add, ← h0, ← h1]
      refine congrArg₂ _ (Finset.sum_congr rfl fun i hi => ?_) (Finset.sum_congr rfl fun i hi => ?_)
      · have hi' := Finset.mem_range.mp hi
        have e : (2 ^ d + 2 ^ d) * p + i = 2 ^ d * (2 * p) + i := by ring
        have := q 0 i hi'
        rw [add_zero] at this
        rw [e, b0 _ ((low0_iff _ _).mpr (by rw [this]; omega))]
      · have hi' := Finset.mem_range.mp hi
        have e : (2 ^ d + 2 ^ d) * p + (2 ^ d + i) = 2 ^ d * (2 * p + 1) + i := by ring
        have hf : low0 (2 ^ d * (2 * p + 1) + i) d = false := by
          rw [Bool.eq_false_iff]; intro h
          have := (low0_iff _ _).mp h
          rw [q 1 i hi'] at this; omega
        rw [e, b1 _ hf]

/-- **Sum of squares over all `2^d` indices**, for a list whose indices are below `2^d`. -/
theorem nsq_eq {d : ℕ} {L : List (ℕ × ℤ)} (h : ∀ r ∈ L, r.1 < 2 ^ d) :
    ∑ i ∈ Finset.range (2 ^ d), recordSum i L * recordSum i L = (nsq d L : ℤ) := by
  have := nsq_from d L 0 fun r hr => Nat.div_eq_of_lt (h r hr)
  simpa only [mul_zero, zero_add] using this

/-- A range split into blocks. -/
theorem sum_blocks (f : ℕ → ℤ) (n k : ℕ) :
    ∑ m ∈ Finset.range (k * n), f m = ∑ b ∈ Finset.range k, ∑ i ∈ Finset.range n, f (n * b + i) := by
  induction k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, Nat.mul_comm k n]

#print axioms nsq_eq
#print axioms sum_blocks

end FCP.ListSquares
