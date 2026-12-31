import ItemNum
import Dir123

/-! LOCAL CANDIDATE, not qualified. The rectangular calculation with the spare row at `(1, 2, 3)`: core `S₆`, colour 0, occupations `k = 2` and `k = 3`.

The output with `k + 1` particles in the blocks 0, 1 and `k` in the blocks 2, 3 has two contributions, `x` from the arrays with `k` and `y` from those with
`k + 1`. `s = x + y`. `ok2`, `ok3`: the checks behind `TwoCol.sp_out`, with both contributions and the phases. `tau2`, `tau3`, `int2`, `int3`: squared length
and twice the mixed pairing, equal to the values of the pilot `pair_pilot.json`; `beta2`, `beta3`, `bint2`, `bint3`: the same with the correction operator, up to the
factor `-2` between the two normalizations (`BL` is minus the leading operator, and the pilot does not halve it).
Controls, all `false` in the kernel: `x` alone, `y` alone, the difference, a wrong relative phase. `alone2`, `alone3`: the squared length without the mixed
pairing is another number. -/

set_option maxRecDepth 100000

namespace FCP.Bench123
open FCP.PackOps FCP.DigitArrays FCP.BlockArrays FCP.TwoTab FCP.TwoCol FCP.GenAct FCP.ItemNum

noncomputable abbrev cS := FCP.BlockArrays.D123.cS6
def ky (c : Fin 3) : ℕ → Bool := κL (SL c)
store s2 := cO 0 2 (SL 0) (ky 0 2) (ky 0 3) (cS 2) (cS 3)
store s3 := cO 0 3 (SL 0) (ky 0 3) (ky 0 4) (cS 3) (cS 4)
store x2 := cX 0 2 (SL 0) (ky 0 2) (cS 2)
store y2 := cY (1 - 0) 2 (SL 0) (ky 0 3) (cS 3)
store x3 := cX 0 3 (SL 0) (ky 0 3) (cS 3)
store y3 := cY (1 - 0) 3 (SL 0) (ky 0 4) (cS 4)
store d2 := lcX W (DD (np 2)) (2 ^ B) [(1, x2), (-1, y2)]
store b2 := cO 0 2 (BL ![1, 2, 3] 0) (ky 0 2) (ky 0 3) (cS 2) (cS 3)
store b3 := cO 0 3 (BL ![1, 2, 3] 0) (ky 0 3) (ky 0 4) (cS 3) (cS 4)
store bx2 := cX 0 2 (BL ![1, 2, 3] 0) (ky 0 2) (cS 2)
store by2 := cY (1 - 0) 2 (BL ![1, 2, 3] 0) (ky 0 3) (cS 3)
store bx3 := cX 0 3 (BL ![1, 2, 3] 0) (ky 0 3) (cS 3)
store by3 := cY (1 - 0) 3 (BL ![1, 2, 3] 0) (ky 0 4) (cS 4)
def dr (X Y : ℕ) : ℤ := dw 3 X (rvv 3 Y)

theorem ok2 : spB 0 2 (SL 0) (ky 0 2) (ky 0 3) (cS 2) (cS 3) s2 = true := by decide +kernel
theorem ok3 : spB 0 3 (SL 0) (ky 0 3) (ky 0 4) (cS 3) (cS 4) s3 = true := by decide +kernel
theorem okb2 : spB 0 2 (BL ![1, 2, 3] 0) (ky 0 2) (ky 0 3) (cS 2) (cS 3) b2 = true := by decide +kernel
theorem okb3 : spB 0 3 (BL ![1, 2, 3] 0) (ky 0 3) (ky 0 4) (cS 3) (cS 4) b3 = true := by decide +kernel
theorem tau2 : dr s2 s2 = 437970313186773462454272 := by decide +kernel
theorem tau3 : dr s3 s3 = 437970313186773462454272 := by decide +kernel
theorem int2 : 2 * dr x2 y2 = -990376756113989960171520 := by decide +kernel
theorem int3 : 2 * dr x3 y3 = -990376756113989960171520 := by decide +kernel
theorem beta2 : 2 * dr b2 s2 = -390326901154982593781760 := by decide +kernel
theorem beta3 : 2 * dr b3 s3 = -390326901154982593781760 := by decide +kernel
theorem bint2 : 2 * (dr bx2 y2 + dr by2 x2) = 161600083033008331554816 := by decide +kernel
theorem bint3 : 2 * (dr bx3 y3 + dr by3 x3) = 161600083033008331554816 := by decide +kernel
/-! Controls. -/
theorem no_y2 : spB 0 2 (SL 0) (ky 0 2) (ky 0 3) (cS 2) (cS 3) x2 = false := by decide +kernel
theorem no_x2 : spB 0 2 (SL 0) (ky 0 2) (ky 0 3) (cS 2) (cS 3) y2 = false := by decide +kernel
theorem no_y3 : spB 0 3 (SL 0) (ky 0 3) (ky 0 4) (cS 3) (cS 4) x3 = false := by decide +kernel
theorem no_x3 : spB 0 3 (SL 0) (ky 0 3) (ky 0 4) (cS 3) (cS 4) y3 = false := by decide +kernel
theorem no_diff : spB 0 2 (SL 0) (ky 0 2) (ky 0 3) (cS 2) (cS 3) d2 = false := by decide +kernel
theorem no_phase : spB 0 2 (SL 0) (ky 0 2) (!ky 0 3) (cS 2) (cS 3) s2 = false := by decide +kernel
theorem alone2 : dr x2 x2 + dr y2 y2 = 437970313186773462454272 + 990376756113989960171520 ∧ dr x2 x2 ≠ 437970313186773462454272 ∧ dr y2 y2 ≠ 437970313186773462454272 := by decide +kernel
theorem alone3 : dr x3 x3 + dr y3 y3 = 437970313186773462454272 + 990376756113989960171520 ∧ dr x3 x3 ≠ 437970313186773462454272 ∧ dr y3 y3 ≠ 437970313186773462454272 := by decide +kernel

#print axioms ok2
#print axioms tau2
#print axioms no_y2
end FCP.Bench123
