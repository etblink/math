import SwapTwice

/-! LOCAL CANDIDATE, not qualified. The table of `B seed`, merged and sorted, as explicit record lists `b0 … b255` and `btab`.

`swap_table` evaluates the contraction on the stored seed with compiled code and writes the result as
terms. The command proves nothing: `SecondSquares` checks in the kernel that the table represents
the contraction of the seed. -/

set_option maxRecDepth 100000

namespace FCP.SwapTable
open FCP.BFSSFixed52 FCP.SwapRecords FCP.ListSquares

/-- Merge a list with nondecreasing indices, dropping zeros (compiled helper of the command only). -/
def merge : List (ℕ × ℤ) → List (ℕ × ℤ) := fun L =>
  (L.foldr (fun r acc => match acc with
    | [] => [r]
    | s :: t => if s.1 = r.1 then (s.1, s.2 + r.2) :: t else r :: acc) []).filter fun r => r.2 ≠ 0

open Lean Elab Command Meta in
elab "swap_table" : command => liftTermElabM do
  let ty := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Nat) (mkConst ``Int)
  let lty := mkApp (mkConst ``List [.zero]) ty
  let int (z : Int) : Expr := match z with
    | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
    | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)
  let list (t : Expr) (xs : List Expr) : Expr :=
    xs.foldr (mkApp3 (mkConst ``List.cons [.zero]) t) (mkApp (mkConst ``List.nil [.zero]) t)
  let ns := `FCP.SwapTable
  let mut names : List Expr := []
  for i in [0:256] do
    let b := 255 - i
    let R := merge ((outB b).mergeSort fun r s => r.1 ≤ s.1)
    let e := list ty (R.map fun r =>
      mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Nat) (mkConst ``Int) (mkRawNatLit r.1) (int r.2))
    let bn := ns ++ Name.mkSimple s!"b{b}"
    addDecl <| .defnDecl { name := bn, levelParams := [], type := lty, value := e, hints := ReducibilityHints.abbrev, safety := .safe }
    names := mkConst bn :: names
  addDecl <| .defnDecl { name := ns ++ `btab, levelParams := [], type := mkApp (mkConst ``List [.zero]) lty, value := list lty names, hints := ReducibilityHints.abbrev, safety := .safe }

swap_table

theorem btab_length : btab.length = 256 := by decide +kernel
theorem btab_records : (btab.map List.length).sum = 17856 := by decide +kernel
theorem btab_small : ∀ R ∈ btab, ∀ r ∈ R, r.1 < 65536 := by decide +kernel

theorem mem_btab {b : ℕ} (h : b < 256) : btab.getD b [] ∈ btab := by
  rw [← btab_length] at h
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

theorem small {b : ℕ} (h : b < 256) : ∀ r ∈ btab.getD b [], r.1 < 2 ^ 16 := btab_small _ (mem_btab h)

end FCP.SwapTable
