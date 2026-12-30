import SwapRecords

/-! The 256 stored seed blocks as explicit record lists.

Reading a stored string in the kernel through `String.toList` is expensive: the order check of block
41 (130 records) took 67 s and 10.3 GB. The kernel does accept `"…" = String.ofList ['…', …]` cheaply. The command
`seed_table` therefore writes, for each block, the character list and the record list as terms, and
adds the theorem `recs b = r_b` with a proof term by reflexivity. Every declaration is checked by the
kernel against the original `seedBlocks`; the command itself is not trusted. -/

set_option maxRecDepth 100000

namespace FCP.SeedTable
open FCP.BFSSFixed52 FCP.SwapRecords FCP.ListSquares

theorem recs_of (b : ℕ) (L : List Char) (R : List (ℕ × ℤ))
    (h : seedBlocks[b]?.getD "" = String.ofList L) (h' : blockRecords L = R) : recs b = R := by
  unfold recs
  rw [h, String.toList_ofList, h']

/-- `T` lists the records of the blocks `k, k+1, …`. -/
def From (k : ℕ) (T : List (List (ℕ × ℤ))) : Prop := ∀ i < T.length, recs (k + i) = T.getD i []

theorem from_nil (k : ℕ) : From k [] := fun _ h => absurd h (Nat.not_lt_zero _)

theorem from_cons (k : ℕ) (R : List (ℕ × ℤ)) (T : List (List (ℕ × ℤ))) (h : recs k = R)
    (t : From (k + 1) T) : From k (R :: T) := fun i hi => by
  cases i with
  | zero => exact h
  | succ i =>
    rw [show k + (i + 1) = k + 1 + i by omega]
    exact t i (Nat.lt_of_succ_lt_succ hi)

open Lean Elab Command Meta in
elab "seed_table" : command => liftTermElabM do
  let ty := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Nat) (mkConst ``Int)
  let lty := mkApp (mkConst ``List [.zero]) ty
  let int (z : Int) : Expr := match z with
    | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
    | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)
  let list (t : Expr) (xs : List Expr) : Expr :=
    xs.foldr (mkApp3 (mkConst ``List.cons [.zero]) t) (mkApp (mkConst ``List.nil [.zero]) t)
  let ns := `FCP.SeedTable
  let mut acc : List Name := []
  for b in [0:256] do
    let cs := (seedBlocks[b]!).toList
    let R := list ty ((blockRecords cs).map fun r =>
      mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Nat) (mkConst ``Int) (mkRawNatLit r.1) (int r.2))
    let L := list (mkConst ``Char) (cs.map fun c => mkApp (mkConst ``Char.ofNat) (mkRawNatLit c.toNat))
    let rn := ns ++ Name.mkSimple s!"r{b}"
    let ln := ns ++ Name.mkSimple s!"c{b}"
    let hn := ns ++ Name.mkSimple s!"h{b}"
    let lc := mkApp (mkConst ``List [.zero]) (mkConst ``Char)
    addDecl <| .defnDecl { name := rn, levelParams := [], type := lty, value := R, hints := ReducibilityHints.abbrev, safety := .safe }
    addDecl <| .defnDecl { name := ln, levelParams := [], type := lc, value := L, hints := ReducibilityHints.abbrev, safety := .safe }
    let bE := mkRawNatLit b
    let str := mkConst ``String
    let e1 := mkApp2 (mkConst ``Eq.refl [.succ .zero]) str (mkApp (mkConst ``String.ofList) (mkConst ln))
    let e2 := mkApp2 (mkConst ``Eq.refl [.succ .zero]) lty (mkConst rn)
    let ht := mkApp3 (mkConst ``Eq [.succ .zero]) lty (mkApp (mkConst ``recs) bE) (mkConst rn)
    let hv := mkApp5 (mkConst ``recs_of) bE (mkConst ln) (mkConst rn) e1 e2
    addDecl <| .thmDecl { name := hn, levelParams := [], type := ht, value := hv }
    acc := rn :: acc
  let names := acc.reverse
  let tab := list lty (names.map mkConst)
  let llty := mkApp (mkConst ``List [.zero]) lty
  addDecl <| .defnDecl { name := ns ++ `tab, levelParams := [], type := llty, value := tab, hints := ReducibilityHints.abbrev, safety := .safe }
  let mut T := list lty []
  let mut p := mkApp (mkConst ``from_nil) (mkRawNatLit 256)
  for i in [0:256] do
    let b := 255 - i
    let r := mkConst (ns ++ Name.mkSimple s!"r{b}")
    p := mkAppN (mkConst ``from_cons) #[mkRawNatLit b, r, T, mkConst (ns ++ Name.mkSimple s!"h{b}"), p]
    T := mkApp3 (mkConst ``List.cons [.zero]) lty r T
  let tt := mkApp2 (mkConst ``From) (mkRawNatLit 0) (mkConst (ns ++ `tab))
  addDecl <| .thmDecl { name := ns ++ `tab_from, levelParams := [], type := tt, value := p }

seed_table

theorem tab_length : tab.length = 256 := by decide +kernel

/-- The table is the stored seed. -/
theorem recs_eq {b : ℕ} (hb : b < 256) : recs b = tab.getD b [] := by
  have h := tab_from b (by rw [tab_length]; exact hb)
  rwa [Nat.zero_add] at h

#print axioms recs_eq

end FCP.SeedTable
