import SeedTensor

/-! LOCAL CANDIDATE, not qualified. The sector tensors equal the literal seed.

Both vectors have squared length 8072064 (`seed_squares`; `family_norm` at power zero) and their inner product is
8072064 (`inner_value`: every sector record is looked up in the stored block that contains it). So the difference is
zero. An earlier version compared the two record lists by bit splitting; it needed more than 11 GB. -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false

namespace FCP.SeedCompare
open FCP.SeedTensor FCP.TensorTree FCP.TriangleGauge FCP.TreeRecords FCP.TriangleData FCP.ListSquares FCP.BFSSFixed52
open FCP.SeedTable FCP.SwapRecords FCP.SeedSquares FCP.AnchorMoment
open Finset

/-- First record at position `k`. -/
def look : List (ℕ × ℤ) → ℕ → ℤ
  | [], _ => 0
  | r :: L, k => match Nat.beq r.1 k with
    | true => r.2
    | false => look L k

theorem rs_zero (k : ℕ) : ∀ L : List (ℕ × ℤ), (∀ r ∈ L, k < r.1) → recordSum k L = 0
  | [], _ => rfl
  | r :: L, h => by
    rw [rs_cons, rs_zero k L fun r hr => h r (List.mem_cons_of_mem _ hr), ite_eq_right (h r List.mem_cons_self).ne]; rfl

theorem look_eq (k : ℕ) : ∀ L : List (ℕ × ℤ), (L.map Prod.fst).Pairwise (· < ·) → look L k = recordSum k L
  | [], _ => rfl
  | r :: L, h => by
    rw [List.map_cons, List.pairwise_cons] at h
    have ih := look_eq k L h.2
    unfold look
    rw [rs_cons]
    cases e : Nat.beq r.1 k
    · have : ¬ k = r.1 := fun e' => by rw [e', Nat.beq_refl] at e; exact Bool.false_ne_true e.symm
      rw [ite_eq_right this, zero_add]; exact ih
    · have e' := (Nat.eq_of_beq_eq_true e).symm
      rw [ite_eq_left e', rs_zero k L fun s hs => by rw [e']; exact h.1 _ (List.mem_map_of_mem hs), add_zero]

/-- The stored seed at a mask, by lookup. -/
noncomputable def at' (m : ℕ) : ℤ := look (tab.getD (Nat.div m 65536) []) (Nat.mod m 65536)
theorem at_eq {m : ℕ} (h : m < 256 * 65536) : at' m = seedCoefficient m := by
  have hb : m / 65536 < 256 := by omega
  have o := List.isChain_iff_pairwise.mp (table_ordered _ (mem_tab hb))
  have e := look_eq (m % 65536) _ o
  rw [← recs_eq hb] at e
  exact (congrArg (fun L => look L (m % 65536)) (recs_eq hb).symm).trans (e.trans (seedCoefficient_eq_recordSeed ⟨m, by change m < 16777216; omega⟩ (ordered _ hb)).symm)

noncomputable def ipL : List (ℕ × ℤ) → ℤ
  | [] => 0
  | r :: L => Int.add (Int.mul r.2 (at' r.1)) (ipL L)

theorem ipL_eq : ∀ L : List (ℕ × ℤ), (∀ r ∈ L, r.1 < 256 * 65536) → ∑ m ∈ range (256 * 65536), recordSum m L * seedCoefficient m = ipL L
  | [], _ => sum_eq_zero fun m _ => zero_mul _
  | r :: L, h => by
    have hr := h r List.mem_cons_self
    have e : ipL (r :: L) = r.2 * at' r.1 + ipL L := rfl
    rw [e, ← ipL_eq L fun r hr => h r (List.mem_cons_of_mem _ hr), at_eq hr]
    simp only [rs_cons, add_mul, sum_add_distrib, ite_mul, zero_mul]
    rw [sum_ite_eq' (range (256 * 65536)) r.1 (fun m => r.2 * seedCoefficient m), ite_eq_left (mem_range.mpr hr)]
theorem ipL_append : ∀ L L' : List (ℕ × ℤ), ipL (L ++ L') = ipL L + ipL L'
  | [], L' => (zero_add _).symm
  | r :: L, L' => by
    change _ * _ + ipL (L ++ L') = _ * _ + ipL L + ipL L'; rw [ipL_append, add_assoc]
noncomputable def ipT : List (List (ℕ × ℤ)) → ℤ
  | [] => 0
  | R :: T => Int.add (ipL R) (ipT T)
theorem ipT_eq : ∀ T, ipL T.flatten = ipT T
  | [] => rfl
  | R :: T => by rw [List.flatten_cons, ipL_append, ipT_eq T]; rfl

/-- **The inner product**, 19,136 lookups. -/
theorem inner_value : ipT secT = 8072064 := by decide +kernel
/-- The squared length of the family. -/
theorem family_value : (sectors.map fun S => S.g * S.g * nrm S.t).sum = 8072064 := by decide +kernel

theorem size' : 2 ^ 24 = 256 * 65536 := by norm_num

theorem records_sq : ∑ m ∈ range (256 * 65536), recordSum m secT.flatten * recordSum m secT.flatten = 8072064 := by
  have a := int_norm size' (emL secT.flatten) (fun m => recordSum m secT.flatten) (fun _ => rfl) rfl
  have b := vec_norm (fam sectors)
  rw [sectors_vec, b, fam_norm sectors sectors_ok sectors_apart, family_value] at a
  exact (Int.cast_injective (α := ℝ) a).symm

theorem same_records {m : ℕ} (hm : m < 256 * 65536) : recordSum m secT.flatten = seedCoefficient m := by
  have h := ipL_eq secT.flatten fun r hr => by have := secT_small r hr; norm_num at this ⊢; exact this
  rw [ipT_eq, inner_value] at h
  have z : ∑ m ∈ range (256 * 65536), (recordSum m secT.flatten - seedCoefficient m) * (recordSum m secT.flatten - seedCoefficient m) = 0 := by
    have : ∀ a b : ℤ, (a - b) * (a - b) = a * a + b * b - 2 * (a * b) := fun a b => by ring
    simp only [this, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    rw [records_sq, seed_squares, h]; norm_num
  have k := (sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg _).mp z m (mem_range.mpr hm)
  linarith [mul_self_eq_zero.mp k]

/-- **The 226 sector tensors are the literal seed**, as packed vectors. -/
theorem seed_binding : FCP.BFSSFixed52Independent.literalPackedSeed = vec (fam sectors) := by
  rw [← sectors_vec]
  ext m
  have h : m.val < 256 * 65536 := by have := m.isLt; norm_num at this ⊢; exact this
  change ((seedCoefficient m.val : ℤ) : ℂ) = ((recordSum m.val secT.flatten : ℤ) : ℂ)
  rw [same_records h]

#print axioms inner_value
#print axioms seed_binding

end FCP.SeedCompare
