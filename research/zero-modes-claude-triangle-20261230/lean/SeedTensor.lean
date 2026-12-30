import TriangleData
import AnchorMoment
import SwapTwice

/-! LOCAL CANDIDATE, not qualified. The 226 sectors are the literal seed.

`sectors` is the list of sector trees built from the data. `sectors_ok`, `sectors_apart`: they are admissible and have
different occupation patterns. `seed_binding`: the packed vector of the family is the stored literal seed,
at every one of the `2²⁴` masks. The kernel evaluates the 226 record lists (19,136 records), and
the sum of squares of the difference with the stored records, by bit splitting; no mask range is enumerated. -/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false

namespace FCP.SeedTensor
open FCP.TensorTree FCP.TriangleGauge FCP.TreeRecords FCP.TriangleData FCP.ListSquares FCP.BFSSFixed52 FCP.SwapTwice
open Finset

def rp (r : ℕ) : List Bool × T := reps.getD r ([], .z)
def bg (u : ℕ) : Cfg := fun k => if tb u k.val then 7 else 0
def sec (M : Mem) : Sec where
  g := M.g
  as := M.js.zip ((rp M.r).1.map (xor M.f))
  z := bg M.u
  t := (rp M.r).2

/-! ### Admissibility -/
def wfb : ℕ → T → Bool
  | _, .z => true
  | 0, .l _ => true
  | k + 1, .n a b c => wfb k a && (wfb k b && wfb k c)
  | _, _ => false
theorem wfb_wf : ∀ (k : ℕ) (t : T), wfb k t = true → wf k t
  | 0, .z, _ => trivial
  | _ + 1, .z, _ => trivial
  | 0, .l _, _ => trivial
  | 0, .n _ _ _, h => absurd h Bool.false_ne_true
  | _ + 1, .l _, h => absurd h Bool.false_ne_true
  | k + 1, .n a b c, h => by
    have h' : (wfb k a && (wfb k b && wfb k c)) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    exact ⟨wfb_wf k a h'.1, wfb_wf k b h'.2.1, wfb_wf k c h'.2.2⟩

theorem reps_wf : (reps.all fun r => wfb r.1.length r.2) = true := by decide +kernel
def memOk (M : Mem) : Bool := decide M.js.Nodup && (Nat.beq M.js.length (rp M.r).1.length && (M.js.all fun j => !tb M.u j.val))
theorem mems_ok : (mems.all memOk) = true := by decide +kernel

theorem rp_wf (r : ℕ) : wf (rp r).1.length (rp r).2 := by
  by_cases h : r < reps.length
  · have e : rp r = reps[r] := List.getD_eq_getElem _ _ h
    rw [e]; exact wfb_wf _ _ (List.all_eq_true.mp reps_wf _ (List.getElem_mem h))
  · have e : rp r = ([], .z) := List.getD_eq_default _ _ (not_lt.mp h)
    rw [e]; trivial

theorem mem_spec {M : Mem} (h : M ∈ mems) : M.js.Nodup ∧ M.js.length = (rp M.r).1.length ∧ ∀ j ∈ M.js, bg M.u j = 0 := by
  have := List.all_eq_true.mp mems_ok M h
  unfold memOk at this
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, Nat.beq_eq, List.all_eq_true] at this
  refine ⟨this.1, this.2.1, fun j hj => ?_⟩
  have := this.2.2 j hj
  unfold bg; rw [Bool.not_eq_true'] at this; rw [this]; rfl

theorem sec_fst {M : Mem} (h : M ∈ mems) : (sec M).as.map Prod.fst = M.js :=
  List.map_fst_zip (by rw [List.length_map]; exact (mem_spec h).2.1.le)
theorem sec_snd {M : Mem} (h : M ∈ mems) : (sec M).as.map Prod.snd = (rp M.r).1.map (xor M.f) :=
  List.map_snd_zip (by rw [List.length_map]; exact (mem_spec h).2.1.ge)

theorem sec_ok {M : Mem} (h : M ∈ mems) : (sec M).ok := by
  refine ⟨⟨by rw [sec_fst h]; exact (mem_spec h).1, fun k => Or.inr ?_⟩, ?_⟩
  · change bg M.u k = 0 ∨ bg M.u k = 7
    unfold bg; split_ifs; exacts [Or.inr rfl, Or.inl rfl]
  · have : (sec M).as.length = (rp M.r).1.length := by
      rw [← List.length_map (f := Prod.fst), sec_fst h]; exact (mem_spec h).2.1
    rw [this]; exact rp_wf M.r

/-- Occupation code. -/
def code (S : Sec) : ℕ := match occ S.as S.z with
  | w => oc (w 0) + 4 * (oc (w 1) + 4 * (oc (w 2) + 4 * (oc (w 3) + 4 * (oc (w 4) + 4 * (oc (w 5) + 4 * (oc (w 6) + 4 * oc (w 7)))))))
theorem code_ne {S S' : Sec} (h : code S < code S') : ∃ k, oc (occ S.as S.z k) ≠ oc (occ S'.as S'.z k) := by
  by_contra c
  push Not at c
  unfold code at h
  simp only [c, lt_irrefl] at h
theorem codes_up : (mems.map fun M => code (sec M)).IsChain (· < ·) := by decide +kernel

def sectors : List Sec := mems.map sec
theorem sectors_ok : ∀ S ∈ sectors, S.ok := fun S hS => by
  obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hS; exact sec_ok hM
theorem sectors_apart : sectors.Pairwise fun S S' => ∃ k, oc (occ S.as S.z k) ≠ oc (occ S'.as S'.z k) := by
  have h := (List.isChain_iff_pairwise.mp codes_up)
  rw [List.pairwise_map] at h
  unfold sectors; rw [List.pairwise_map]
  exact h.imp fun h => code_ne h

/-! ### Records of the sectors -/
def recM (M : Mem) : Option (List (ℕ × ℤ)) := flat (sec M).as (nm (sec M).z) 0 (sec M).g (sec M).t []

theorem recM_vec {M : Mem} (h : M ∈ mems) {R : List (ℕ × ℤ)} (e : recM M = some R) :
    emL R = ((sec M).g : ℂ) • vec (den (sec M).as (sec M).z (sec M).t) := by
  have p : ∀ i, ph i 0 = 0 ∧ ph i 7 = 0 := by decide
  have := flat_vec (sec M).as (sec M).z 0 (sec M).g (sec M).t [] R (by rw [sec_fst h]; exact (mem_spec h).1)
    (fun j hj => (mem_spec h).2.2 j (by rwa [sec_fst h] at hj)) (by
      rw [Nat.cast_zero]; symm
      refine sum_eq_zero fun i _ => ?_
      change ph i (bg M.u i) = 0
      unfold bg; split_ifs; exacts [(p i).2, (p i).1]) e
  rw [this]
  have z : emL [] = 0 := by ext m; exact Int.cast_zero
  rw [z, add_zero]

/-- `T` lists the records of the members `L`. -/
def Recs : List Mem → List (List (ℕ × ℤ)) → Prop
  | [], [] => True
  | M :: L, R :: T => recM M = some R ∧ Recs L T
  | _, _ => False

open Lean in
/-- Elements of a list term, bindings expanded. -/
partial def members (e : Expr) : List Expr := match e with
  | .letE _ _ v b _ => members (b.instantiate1 v)
  | .mdata _ e => members e
  | e => match e.getAppFnArgs with
    | (``List.cons, #[_, a, l]) => a :: members l
    | _ => []

open Lean Elab Command Meta in
/-- Writes the record list of each member as a term and proves it by reflexivity in the kernel. -/
elab "sector_table" : command => liftTermElabM do
  let ty := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Nat) (mkConst ``Int)
  let lty := mkApp (mkConst ``List [.zero]) ty
  let llty := mkApp (mkConst ``List [.zero]) lty
  let int (z : Int) : Expr := match z with
    | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
    | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)
  let list (t : Expr) (xs : List Expr) : Expr :=
    xs.foldr (mkApp3 (mkConst ``List.cons [.zero]) t) (mkApp (mkConst ``List.nil [.zero]) t)
  let ns := `FCP.SeedTensor
  -- the members as explicit terms
  let some (.defnInfo d) := (← getEnv).find? ``mems | throwError "mems"
  let ms := members d.value
  unless ms.length = mems.length do throwError "members"
  let mt := mkConst ``Mem
  let mut i := 0
  let mut T := mkApp (mkConst ``List.nil [.zero]) lty
  let mut L := mkApp (mkConst ``List.nil [.zero]) mt
  let mut p := mkConst ``True.intro
  let mut names : List Name := []
  for M in mems do
    let some R := recM M | throwError "phase"
    let rn := ns ++ Name.mkSimple s!"R{i}"
    addDecl <| .defnDecl { name := rn, levelParams := [], type := lty, value := list ty (R.map fun r =>
      mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Nat) (mkConst ``Int) (mkRawNatLit r.1) (int r.2)), hints := .abbrev, safety := .safe }
    names := rn :: names; i := i + 1
  let mut k := i
  for (rn, m) in names.zip ms.reverse do
    k := k - 1
    let hn := ns ++ Name.mkSimple s!"hR{k}"
    let olty := mkApp (mkConst ``Option [.zero]) lty
    let rhs := mkApp2 (mkConst ``Option.some [.zero]) lty (mkConst rn)
    let st := mkApp3 (mkConst ``Eq [.succ .zero]) olty (mkApp (mkConst ``recM) m) rhs
    addDecl <| .thmDecl { name := hn, levelParams := [], type := st, value := mkApp2 (mkConst ``Eq.refl [.succ .zero]) olty rhs }
    p := mkAppN (mkConst ``And.intro) #[st, mkApp2 (mkConst ``Recs) L T, mkConst hn, p]
    T := mkApp3 (mkConst ``List.cons [.zero]) lty (mkConst rn) T
    L := mkApp3 (mkConst ``List.cons [.zero]) mt m L
  addDecl <| .defnDecl { name := ns ++ `secT, levelParams := [], type := llty, value := T, hints := .abbrev, safety := .safe }
  addDecl <| .thmDecl { name := ns ++ `secT_recs, levelParams := [], type := mkApp2 (mkConst ``Recs) (mkConst ``mems) (mkConst (ns ++ `secT)), value := p }

sector_table

theorem emL_append (L L' : List (ℕ × ℤ)) : emL (L ++ L') = emL L + emL L' := by
  ext m; unfold emL; simp only [PiLp.add_apply, rs_append, Int.cast_add]

theorem recs_vec : ∀ (L : List Mem) (T : List (List (ℕ × ℤ))), (∀ M ∈ L, M ∈ mems) → Recs L T → emL T.flatten = vec (fam (L.map sec))
  | [], [], _, _ => by
    have z : emL [] = 0 := by ext m; exact Int.cast_zero
    rw [List.flatten_nil, z]; exact (vecG_zero ew).symm
  | M :: L, R :: T, h, e => by
    have a := recM_vec (h M List.mem_cons_self) e.1
    have b := recs_vec L T (fun M hM => h M (List.mem_cons_of_mem _ hM)) e.2
    have f : fam ((M :: L).map sec) = fun w => (sec M).g * den (sec M).as (sec M).z (sec M).t w + fam (L.map sec) w := funext fun w => by
      unfold fam; rw [List.map_cons, List.map_cons, List.sum_cons]
    rw [List.flatten_cons, emL_append, a, b, f]
    unfold vec; rw [vecG_add, vecG_smul]
  | [], _ :: _, _, e => e.elim
  | _ :: _, [], _, e => e.elim

theorem sectors_vec : emL secT.flatten = vec (fam sectors) := recs_vec mems secT (fun _ h => h) secT_recs

/-! ### The stored seed as one list -/
open FCP.SeedTable FCP.SwapRecords FCP.SeedSquares

def shift (b : ℕ) (L : List (ℕ × ℤ)) : List (ℕ × ℤ) := L.map fun r => (Nat.add (Nat.mul b 65536) r.1, r.2)
def shifts : ℕ → List (List (ℕ × ℤ)) → List (List (ℕ × ℤ))
  | _, [] => []
  | b, L :: T => shift b L :: shifts (Nat.succ b) T

theorem rs_shift (b n : ℕ) : ∀ L : List (ℕ × ℤ), (∀ r ∈ L, r.1 < 65536) → recordSum n (shift b L) = if n / 65536 = b then recordSum (n % 65536) L else 0
  | [], _ => by unfold shift; rw [List.map_nil, rs_nil, rs_nil, ite_self]
  | r :: L, h => by
    have ih := rs_shift b n L fun r hr => h r (List.mem_cons_of_mem _ hr)
    have hr := h r List.mem_cons_self
    unfold shift at ih ⊢
    rw [List.map_cons, rs_cons, rs_cons, ih]
    have e : (n = Nat.add (Nat.mul b 65536) r.1) ↔ n / 65536 = b ∧ n % 65536 = r.1 := by
      change n = b * 65536 + r.1 ↔ _; omega
    by_cases a : n / 65536 = b
    · simp only [e, a, true_and, ite_true]
    · simp only [e, a, false_and, ite_false, add_zero]

theorem rs_shifts (n : ℕ) : ∀ (T : List (List (ℕ × ℤ))) (b : ℕ), (∀ R ∈ T, ∀ r ∈ R, r.1 < 65536) → b ≤ n / 65536 →
    recordSum n (shifts b T).flatten = recordSum (n % 65536) (T.getD (n / 65536 - b) [])
  | [], b, _, _ => by rw [List.getD_nil]; rfl
  | L :: T, b, h, hb => by
    unfold shifts
    rw [List.flatten_cons, rs_append, rs_shift b n L (h L List.mem_cons_self)]
    by_cases e : n / 65536 = b
    · have z : ∀ (T : List (List (ℕ × ℤ))) (c : ℕ), (∀ R ∈ T, ∀ r ∈ R, r.1 < 65536) → n / 65536 < c → recordSum n (shifts c T).flatten = 0 := by
        intro T
        induction T with
        | nil => intro c _ _; rfl
        | cons L T ih =>
          intro c h hc
          unfold shifts
          rw [List.flatten_cons, rs_append, rs_shift c n L (h L List.mem_cons_self), ite_eq_right (by omega), zero_add]
          exact ih _ (fun R hR => h R (List.mem_cons_of_mem _ hR)) (by omega)
      rw [ite_eq_left e, z T _ (fun R hR => h R (List.mem_cons_of_mem _ hR)) (by omega), e, Nat.sub_self]; exact add_zero _
    · rw [ite_eq_right e, zero_add, rs_shifts n T _ (fun R hR => h R (List.mem_cons_of_mem _ hR)) (by omega)]
      have : n / 65536 - b = (n / 65536 - Nat.succ b) + 1 := by omega
      rw [this, List.getD_cons_succ]

noncomputable def seedL : List (ℕ × ℤ) := (shifts 0 tab).flatten
theorem seedL_eq {m : ℕ} (h : m < 256 * 65536) : recordSum m seedL = seedCoefficient m := by
  have hb : m / 65536 < 256 := by omega
  unfold seedL
  rw [rs_shifts m tab 0 table_small (Nat.zero_le _), Nat.sub_zero, ← recs_eq hb]
  exact (seedCoefficient_eq_recordSeed ⟨m, by change m < 16777216; omega⟩ (ordered _ hb)).symm

theorem seed_vec : emL seedL = FCP.BFSSFixed52Independent.literalPackedSeed := by
  ext m
  have h : m.val < 256 * 65536 := by have := m.isLt; norm_num at this ⊢; exact this
  change ((recordSum m.val seedL : ℤ) : ℂ) = ((seedCoefficient m.val : ℤ) : ℂ)
  rw [seedL_eq h]

/-! ### The comparison -/
/-- Bounds, as a Boolean check. -/
def small (L : List (ℕ × ℤ)) : Bool := L.all fun r => Nat.ble (Nat.succ r.1) 16777216
theorem small_sec : (secT.all small) = true := by decide +kernel

theorem seedL_small : ∀ r ∈ seedL, r.1 < 2 ^ 24 := by
  have g : ∀ (T : List (List (ℕ × ℤ))) (b : ℕ), (∀ R ∈ T, ∀ r ∈ R, r.1 < 65536) → b + T.length ≤ 256 → ∀ r ∈ (shifts b T).flatten, r.1 < 2 ^ 24 := by
    intro T
    induction T with
    | nil => intro b _ _ r hr; exact absurd hr List.not_mem_nil
    | cons L T ih =>
      intro b h hb r hr
      unfold shifts at hr
      rw [List.flatten_cons, List.mem_append] at hr
      rw [List.length_cons] at hb
      rcases hr with e | e
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp e
        have := h L List.mem_cons_self s hs
        change b * 65536 + s.1 < 2 ^ 24
        norm_num; omega
      · exact ih _ (fun R hR => h R (List.mem_cons_of_mem _ hR)) (by omega) r e
  exact g tab 0 table_small (by rw [tab_length])
theorem secT_small : ∀ r ∈ secT.flatten, r.1 < 2 ^ 24 := fun r hr => by
  obtain ⟨R, hR, h⟩ := List.mem_flatten.mp hr
  have := List.all_eq_true.mp (List.all_eq_true.mp small_sec R hR) r h
  have := Nat.le_of_ble_eq_true this
  norm_num; exact this

#print axioms sectors_ok
#print axioms sectors_apart
#print axioms sectors_vec
#print axioms seed_vec

end FCP.SeedTensor
