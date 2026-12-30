import SeedSquares

/-! LOCAL CANDIDATE, not qualified. The contraction applied to an arbitrary block table.

`SwapRecords` applies the literal eight-pair contraction `B` to the stored seed. Here the source is any
family `R : ℕ → List (ℕ × ℤ)` of block records representing a function `f` below `2²⁴` (`Rep R f`), so the
same block certificate can be applied again. Nothing is evaluated here. -/

set_option maxRecDepth 4096

namespace FCP.SwapTwice
open FCP.BFSSFixed52 FCP.AnchorSwap FCP.SwapRecords FCP.ListSquares FCP.SeedSquares
open scoped BigOperators

/-- `R b` holds the values of `f` on block `b`. -/
def Rep (R : ℕ → List (ℕ × ℤ)) (f : ℕ → ℤ) : Prop :=
  ∀ m < 256 * 65536, f m = recordSum (m % 65536) (R (m / 65536))

/-- A pair acting on the block number, with source `R`. -/
def highR (R : ℕ → List (ℕ × ℤ)) (a b : ℕ) (g : ℤ) (blk : ℕ) : List (ℕ × ℤ) :=
  if blk.testBit a = blk.testBit b then []
  else (R (flip2 a b blk)).map fun r => (r.1, if blk.testBit a then 2 * g * r.2 else -(2 * g * r.2))

/-- The contraction on block `b`, with source `R`. -/
def outR (R : ℕ → List (ℕ × ℤ)) (b : ℕ) : List (ℕ × ℤ) :=
  lowPair 1 2 1 (R b) ++ (lowPair 4 5 1 (R b) ++ (lowPair 7 8 1 (R b) ++
    (lowPair 10 11 1 (R b) ++ (lowPair 13 14 (-1) (R b) ++
      (highR R 0 1 (-1) b ++ (highR R 3 4 (-1) b ++ highR R 6 7 (-1) b))))))

/-- The contraction of an integer field. -/
def swapF (f : ℕ → ℤ) (m : ℕ) : ℤ := ∑ j : Fin 8, 2 * gs j.val * (bt m (3 * j.val + 1) - bt m (3 * j.val + 2)) *
  f (flip2 (3 * j.val + 1) (3 * j.val + 2) m)

theorem rs_highR (R : ℕ → List (ℕ × ℤ)) (a b : ℕ) (g : ℤ) (i blk : ℕ) :
    recordSum i (highR R a b g blk) = 2 * g * (bt blk a - bt blk b) * recordSum i (R (flip2 a b blk)) := by
  unfold highR bt
  cases ha : blk.testBit a <;> cases hb : blk.testBit b
  · simp [rs_nil]
  · have h := rs_scale i (-(2 * g)) (R (flip2 a b blk))
    simp only [neg_mul] at h
    simp [h]
  · have h := rs_scale i (2 * g) (R (flip2 a b blk))
    simp [h]
  · simp [rs_nil]

/-- **The certificate for one application.** -/
theorem swap_rep {R : ℕ → List (ℕ × ℤ)} {f : ℕ → ℤ} (h : Rep R f) : Rep (outR R) (swapF f) := fun m hm => by
  have hb : m / 65536 < 256 := by omega
  have hf {a b k : ℕ} (ha : a < 8) (hb' : b < 8) (hk : k < 256) : flip2 a b k < 256 :=
    flip2_lt (d := 8) hk ha hb'
  have hs (n : ℕ) (hn : n / 65536 < 256) : f n = recordSum (n % 65536) (R (n / 65536)) := h n (by omega)
  have lo {a b : ℕ} (ha : a < 16) (hb' : b < 16) (hab : a ≠ b) (g : ℤ) :
      2 * g * (bt m a - bt m b) * f (flip2 a b m) =
        recordSum (m % 65536) (lowPair a b g (R (m / 65536))) := by
    obtain ⟨h1, h2⟩ := low_mask ha hb' m
    rw [rs_low hab, bt_low ha, bt_low hb', hs _ (by rw [h2]; exact hb), h1, h2]
  have hi {a b : ℕ} (ha : a < 8) (hb' : b < 8) (g : ℤ) :
      2 * g * (bt m (a + 16) - bt m (b + 16)) * f (flip2 (a + 16) (b + 16) m) =
        recordSum (m % 65536) (highR R a b g (m / 65536)) := by
    obtain ⟨h1, h2⟩ := high_mask a b m
    rw [rs_highR, bt_high, bt_high, hs _ (by rw [h2]; exact hf ha hb' hb), h1, h2]
  unfold swapF outR
  simp only [rs_append]
  rw [← lo (by norm_num) (by norm_num) (by norm_num), ← lo (by norm_num) (by norm_num) (by norm_num),
    ← lo (by norm_num) (by norm_num) (by norm_num), ← lo (by norm_num) (by norm_num) (by norm_num),
    ← lo (by norm_num) (by norm_num) (by norm_num), ← hi (by norm_num) (by norm_num),
    ← hi (by norm_num) (by norm_num), ← hi (by norm_num) (by norm_num), Fin.sum_univ_eight]
  simp only [add_assoc]
  rfl

theorem highR_small {R : ℕ → List (ℕ × ℤ)} (hR : ∀ b < 256, ∀ r ∈ R b, r.1 < 2 ^ 16) {a b : ℕ} (ha : a < 8)
    (hb : b < 8) (g : ℤ) {blk : ℕ} (h : blk < 256) : ∀ r ∈ highR R a b g blk, r.1 < 2 ^ 16 := fun r hr => by
  unfold highR at hr
  split_ifs at hr
  · exact absurd hr List.not_mem_nil
  all_goals
    obtain ⟨s, hs, e⟩ := List.mem_map.mp hr
    rw [← e]; exact hR _ (show flip2 a b blk < 256 from flip2_lt (d := 8) h ha hb) s hs

theorem outR_small {R : ℕ → List (ℕ × ℤ)} (hR : ∀ b < 256, ∀ r ∈ R b, r.1 < 2 ^ 16) {b : ℕ} (h : b < 256) :
    ∀ r ∈ outR R b, r.1 < 2 ^ 16 := fun r hr => by
  unfold outR at hr
  simp only [List.mem_append] at hr
  rcases hr with e | e | e | e | e | e | e | e
  · exact low_small (by norm_num) (by norm_num) _ (hR b h) r e
  · exact low_small (by norm_num) (by norm_num) _ (hR b h) r e
  · exact low_small (by norm_num) (by norm_num) _ (hR b h) r e
  · exact low_small (by norm_num) (by norm_num) _ (hR b h) r e
  · exact low_small (by norm_num) (by norm_num) _ (hR b h) r e
  · exact highR_small hR (by norm_num) (by norm_num) _ h r e
  · exact highR_small hR (by norm_num) (by norm_num) _ h r e
  · exact highR_small hR (by norm_num) (by norm_num) _ h r e

/-- The sum of squares over all masks, block by block. -/
theorem squares {R : ℕ → List (ℕ × ℤ)} {f : ℕ → ℤ} (h : Rep R f) (hR : ∀ b < 256, ∀ r ∈ R b, r.1 < 2 ^ 16) :
    ∑ m ∈ Finset.range (256 * 65536), f m * f m = ((∑ b ∈ Finset.range 256, nsq 16 (R b) : ℕ) : ℤ) := by
  refine range_split _ (fun b => nsq 16 (R b)) fun b hb => ?_
  rw [← nsq_eq (hR b hb)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [h _ (show 65536 * b + i < 256 * 65536 by omega), (mask_split b hi').1, (mask_split b hi').2]

/-- Records with the opposite sign. -/
def opp (L : List (ℕ × ℤ)) : List (ℕ × ℤ) := L.map fun r => (r.1, -1 * r.2)

/-- Two lists represent the same function if the sum of squares of the difference vanishes. -/
theorem same_of_nsq {L L' : List (ℕ × ℤ)} (h : ∀ r ∈ L, r.1 < 2 ^ 16) (h' : ∀ r ∈ L', r.1 < 2 ^ 16)
    (z : nsq 16 (L ++ opp L') = 0) {i : ℕ} (hi : i < 65536) : recordSum i L = recordSum i L' := by
  have e := nsq_eq (d := 16) (L := L ++ opp L') fun r hr => by
    rcases List.mem_append.mp hr with a | a
    · exact h r a
    · obtain ⟨s, hs, e⟩ := List.mem_map.mp a
      rw [← e]; exact h' s hs
  rw [z] at e
  have k := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg _).mp e i (Finset.mem_range.mpr hi)
  have k' := mul_self_eq_zero.mp k
  rw [rs_append, opp, rs_scale] at k'
  linarith

#print axioms swap_rep
#print axioms squares
#print axioms same_of_nsq

end FCP.SwapTwice
