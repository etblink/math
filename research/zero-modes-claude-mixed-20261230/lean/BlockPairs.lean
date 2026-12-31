import BlockColumns

/-! LOCAL CANDIDATE, not qualified. The four literal terms of a block come in two pairs.

`pair_flips`: terms `2h, 2h+1` flip the same modes, the same in all four blocks. `pair_terms`: the sum of their gauged phases,
the same in all four blocks, is stored in base five (`ctL`). -/

set_option maxRecDepth 8000

namespace FCP.BlockArrays
open FCP.BlockColumns

/-- Powers of `i` as pairs of integers. -/
def ipZ (z : ZMod 4) : ℤ × ℤ := match z.val with | 0 => (1, 0) | 1 => (0, 1) | 2 => (-1, 0) | _ => (0, -1)

/-- Sums of the two literal terms with the same flips, as base-5 digits; two flips per matrix; then the flips. -/
def ctL : List ℕ := [9922643684555169041268953682083132675788400, 1776354565669316783547363281250000, 7828508984266709507590191106826910537234900, 509316729431936080800395190771926025607500, 19094477188781557153786544535224963584250200, 600909519101838261121897161073056885115000, 307234238055477006128083699607849207572500, 46944563891890348591898225892566010845869260, 44589446375490570810625382070675671730500880, 693887614036157180089473724403381250000, 89886661741068293538879738459933496980533520, 1040831421059920103289127349967956250000, 13896995909641567062354200933044437505406600, 87678538124466879098445330689057071732659640, 1387777892596204765141054987945556250000, 82559171020166014862250357279318260543028240, 693889390386175364255920052528381250000, 52083470976413355820814521914486708996131280]
def msL : List (ℕ × ℕ) := [(0, 6), (6, 0), (4, 2), (2, 4), (4, 2), (2, 4), (1, 4), (4, 1), (0, 5), (5, 0), (0, 5), (5, 0), (1, 2), (2, 1), (3, 0), (0, 3), (3, 0), (0, 3)]

def dc : ℕ → ℤ × ℤ | 0 => (0, 0) | 1 => (2, 0) | 2 => (-2, 0) | 3 => (0, 2) | _ => (0, -2)
def ct (a x h : ℕ) (t : Fin 8 × Fin 8) : ℤ × ℤ := dc ((ctL.getD (6 * a + 2 * x + h) 0 / 5 ^ (8 * t.1.val + t.2.val)) % 5)
def mt (a x h : ℕ) (t : Fin 8 × Fin 8) : Fin 8 × Fin 8 :=
  let q := msL.getD (6 * a + 2 * x + h) (0, 0)
  (⟨(t.1.val ^^^ q.1) % 8, Nat.mod_lt _ (by norm_num)⟩, ⟨(t.2.val ^^^ q.2) % 8, Nat.mod_lt _ (by norm_num)⟩)
def pp (h r : Fin 2) : Fin 4 := ⟨2 * h.val + r.val, by omega⟩

/-- The two terms with the same flips, in every block. -/
theorem pair_terms : ∀ (a x : Fin 3) (b : Fin 4) (h : Fin 2) (t t' : Fin 8),
    ipZ (loc a x b (pp h 0) t t') + ipZ (loc a x b (pp h 1) t t') = ct a.val x.val h.val (t, t') := by decide +kernel
theorem pair_flips : ∀ (a x : Fin 3) (b : Fin 4) (h r : Fin 2) (t t' : Fin 8),
    (tgt a x b (pp h r) 0 t, tgt a x b (pp h r) 1 t') = mt a.val x.val h.val (t, t') := by decide +kernel

#print axioms pair_terms
#print axioms pair_flips
end FCP.BlockArrays
