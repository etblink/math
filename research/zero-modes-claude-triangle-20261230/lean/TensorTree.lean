import TriangleGauge

/-! LOCAL CANDIDATE, not qualified. Sparse tensors on the triangle configurations.

`T` is a sparse ternary tree. With a list `as` of active triangles (each marked `true` for one particle, `false`
for two) and a background configuration `z`, `den as z t` is an integer function on all configurations.
`opL X` is the literal field in the gauged basis (`TriangleGauge.field_column`), without its factor two.

* `opL_den`: `opL X (den as z t) = den as z (hop X (as.map snd) t)`, if the inactive triangles are empty or full;
* `den_norm`: the sum of squares of `den as z t` is `nrm t`;
* `family_norm`: for a list of sectors with different occupation patterns, the sum of squares after `p`
  applications is `Σ g² · nrm (hop^p R)`.

All sums over configurations are symbolic; only the trees are ever evaluated. -/

set_option maxRecDepth 8000
set_option linter.unusedSectionVars false

namespace FCP.TensorTree
open Finset FCP.TriangleGauge

/-! ### Trees -/
inductive T
  | z : T
  | l (v : ℤ) : T
  | n (a b c : T) : T

/-- `u + p x`. -/
def ax (p : ℤ) : T → T → T
  | .z, u => u
  | .l v, .z => .l (Int.mul p v)
  | .l v, .l w => .l (Int.add w (Int.mul p v))
  | .l _, .n a b c => .n a b c
  | .n a b c, .z => .n (ax p a .z) (ax p b .z) (ax p c .z)
  | .n _ _ _, .l w => .l w
  | .n a b c, .n a' b' c' => .n (ax p a a') (ax p b b') (ax p c c')

/-- Skip a zero factor. -/
def ay (p : ℤ) (x u : T) : T := match p with
  | .ofNat 0 => u
  | p => ax p x u

def sgn : Bool → ℤ → ℤ
  | true, p => p
  | false, p => Int.neg p

/-- `Σ_i ± H_i`, `H = [[0,X₂,X₁],[X₂,0,X₀],[X₁,X₀,0]]`. -/
def hop (X₀ X₁ X₂ : ℤ) : List Bool → T → T
  | s :: ss, .n a b c =>
    .n (ay (sgn s X₂) b (ay (sgn s X₁) c (hop X₀ X₁ X₂ ss a)))
      (ay (sgn s X₂) a (ay (sgn s X₀) c (hop X₀ X₁ X₂ ss b)))
      (ay (sgn s X₁) a (ay (sgn s X₀) b (hop X₀ X₁ X₂ ss c)))
  | _, _ => .z

def nrm : T → ℤ
  | .z => 0
  | .l v => Int.mul v v
  | .n a b c => Int.add (nrm a) (Int.add (nrm b) (nrm c))

/-- Depth `k`. -/
def wf : ℕ → T → Prop
  | _, .z => True
  | 0, .l _ => True
  | k + 1, .n a b c => wf k a ∧ wf k b ∧ wf k c
  | _, _ => False

theorem wf_ax (p : ℤ) : ∀ (k : ℕ) (x u : T), wf k x → wf k u → wf k (ax p x u)
  | _, .z, u, _, h => by cases u <;> exact h
  | 0, .l _, .z, _, _ => trivial
  | 0, .l _, .l _, _, _ => trivial
  | 0, .l _, .n _ _ _, _, h => h
  | 0, .n _ _ _, _, h, _ => h.elim
  | k + 1, .l _, _, h, _ => h.elim
  | k + 1, .n a b c, .z, h, _ => ⟨wf_ax p k a .z h.1 (by cases k <;> trivial), wf_ax p k b .z h.2.1 (by cases k <;> trivial), wf_ax p k c .z h.2.2 (by cases k <;> trivial)⟩
  | k + 1, .n _ _ _, .l _, _, h => h.elim
  | k + 1, .n a b c, .n a' b' c', h, h' => ⟨wf_ax p k a a' h.1 h'.1, wf_ax p k b b' h.2.1 h'.2.1, wf_ax p k c c' h.2.2 h'.2.2⟩

theorem wf_z (k : ℕ) : wf k .z := by cases k <;> trivial
theorem wf_ay (p : ℤ) (k : ℕ) (x u : T) (h : wf k x) (h' : wf k u) : wf k (ay p x u) := by
  unfold ay; split
  · exact h'
  · exact wf_ax _ k x u h h'
theorem wf_hop (X₀ X₁ X₂ : ℤ) : ∀ (ss : List Bool) (t : T), wf ss.length t → wf ss.length (hop X₀ X₁ X₂ ss t)
  | [], t, _ => by cases t <;> exact wf_z _
  | s :: ss, .z, _ => wf_z _
  | s :: ss, .l _, h => h.elim
  | s :: ss, .n a b c, h => by
    obtain ⟨ha, hb, hc⟩ := h
    have ia := wf_hop X₀ X₁ X₂ ss a ha
    have ib := wf_hop X₀ X₁ X₂ ss b hb
    have ic := wf_hop X₀ X₁ X₂ ss c hc
    exact ⟨wf_ay _ _ _ _ hb (wf_ay _ _ _ _ hc ia), wf_ay _ _ _ _ ha (wf_ay _ _ _ _ hc ib), wf_ay _ _ _ _ ha (wf_ay _ _ _ _ hb ic)⟩

/-! ### Reversing all signs -/
def neg : T → T
  | .z => .z
  | .l v => .l (-v)
  | .n a b c => .n (neg a) (neg b) (neg c)
theorem nrm_neg : ∀ t, nrm (neg t) = nrm t
  | .z => rfl
  | .l v => neg_mul_neg v v
  | .n a b c => congrArg₂ Int.add (nrm_neg a) (congrArg₂ Int.add (nrm_neg b) (nrm_neg c))

theorem ay_eq (p : ℤ) (x u : T) : ay p x u = if p = 0 then u else ax p x u := by
  unfold ay; split
  · simp
  · rename_i h; rw [ite_eq_right (show ¬p = 0 from h)]

theorem ax_neg_u (p : ℤ) : ∀ x u, ax (-p) x (neg u) = neg (ax p x u)
  | .z, u => by cases u <;> rfl
  | .l v, .z => congrArg T.l (neg_mul p v)
  | .l v, .l w => congrArg T.l (by change -w + -p * v = -(w + p * v); ring)
  | .l _, .n _ _ _ => rfl
  | .n a b c, .z => by
    change T.n (ax (-p) a .z) (ax (-p) b .z) (ax (-p) c .z) = T.n (neg (ax p a .z)) (neg (ax p b .z)) (neg (ax p c .z))
    rw [← ax_neg_u p a .z, ← ax_neg_u p b .z, ← ax_neg_u p c .z]; rfl
  | .n _ _ _, .l _ => rfl
  | .n a b c, .n a' b' c' => by
    change T.n (ax (-p) a (neg a')) (ax (-p) b (neg b')) (ax (-p) c (neg c')) = T.n (neg (ax p a a')) (neg (ax p b b')) (neg (ax p c c'))
    rw [ax_neg_u p a a', ax_neg_u p b b', ax_neg_u p c c']
theorem ax_neg_x (p : ℤ) : ∀ x u, ax p (neg x) (neg u) = neg (ax p x u)
  | .z, u => by cases u <;> rfl
  | .l v, .z => congrArg T.l (mul_neg p v)
  | .l v, .l w => congrArg T.l (by change -w + p * -v = -(w + p * v); ring)
  | .l _, .n _ _ _ => rfl
  | .n a b c, .z => by
    change T.n (ax p (neg a) .z) (ax p (neg b) .z) (ax p (neg c) .z) = T.n (neg (ax p a .z)) (neg (ax p b .z)) (neg (ax p c .z))
    rw [← ax_neg_x p a .z, ← ax_neg_x p b .z, ← ax_neg_x p c .z]; rfl
  | .n _ _ _, .l _ => rfl
  | .n a b c, .n a' b' c' => by
    change T.n (ax p (neg a) (neg a')) (ax p (neg b) (neg b')) (ax p (neg c) (neg c')) = T.n (neg (ax p a a')) (neg (ax p b b')) (neg (ax p c c'))
    rw [ax_neg_x p a a', ax_neg_x p b b', ax_neg_x p c c']

theorem ay_neg_u (p : ℤ) (x u : T) : ay (-p) x (neg u) = neg (ay p x u) := by
  rw [ay_eq, ay_eq]; by_cases h : p = 0
  · rw [ite_eq_left h, ite_eq_left (by rw [h, neg_zero])]
  · rw [ite_eq_right h, ite_eq_right (neg_ne_zero.mpr h), ax_neg_u]
theorem ay_neg_x (p : ℤ) (x u : T) : ay p (neg x) (neg u) = neg (ay p x u) := by
  rw [ay_eq, ay_eq]; split_ifs
  · rfl
  · rw [ax_neg_x]
theorem sgn_not (s : Bool) (p : ℤ) : sgn (!s) p = -sgn s p := by cases s; exacts [(neg_neg p).symm, rfl]

theorem hop_not (X₀ X₁ X₂ : ℤ) : ∀ (ss : List Bool) (t : T), hop X₀ X₁ X₂ (ss.map (!·)) t = neg (hop X₀ X₁ X₂ ss t)
  | [], t => by cases t <;> rfl
  | s :: ss, .z => rfl
  | s :: ss, .l _ => rfl
  | s :: ss, .n a b c => by
    rw [List.map_cons]
    unfold hop
    rw [hop_not X₀ X₁ X₂ ss a, hop_not X₀ X₁ X₂ ss b, hop_not X₀ X₁ X₂ ss c]
    simp only [sgn_not, ay_neg_u]; rfl
theorem hop_neg (X₀ X₁ X₂ : ℤ) : ∀ (ss : List Bool) (t : T), hop X₀ X₁ X₂ ss (neg t) = neg (hop X₀ X₁ X₂ ss t)
  | [], t => by cases t <;> rfl
  | s :: ss, .z => rfl
  | s :: ss, .l _ => rfl
  | s :: ss, .n a b c => by
    change hop X₀ X₁ X₂ (s :: ss) (.n (neg a) (neg b) (neg c)) = _
    unfold hop
    rw [hop_neg X₀ X₁ X₂ ss a, hop_neg X₀ X₁ X₂ ss b, hop_neg X₀ X₁ X₂ ss c]
    simp only [ay_neg_x]; rfl

theorem neg_neg' : ∀ t, neg (neg t) = t
  | .z => rfl
  | .l v => congrArg T.l (neg_neg v)
  | .n a b c => by
    change T.n (neg (neg a)) (neg (neg b)) (neg (neg c)) = _
    rw [neg_neg' a, neg_neg' b, neg_neg' c]

/-- Norms of powers do not see the overall sign of the operator. -/
theorem nrm_not (X₀ X₁ X₂ : ℤ) (ss : List Bool) (t : T) (p : ℕ) :
    nrm ((hop X₀ X₁ X₂ (ss.map (!·)))^[p] t) = nrm ((hop X₀ X₁ X₂ ss)^[p] t) := by
  have h : (hop X₀ X₁ X₂ (ss.map (!·)))^[p] t = (hop X₀ X₁ X₂ ss)^[p] t ∨ (hop X₀ X₁ X₂ (ss.map (!·)))^[p] t = neg ((hop X₀ X₁ X₂ ss)^[p] t) := by
    induction p with
    | zero => exact Or.inl rfl
    | succ p ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hop_not]
      rcases ih with e | e
      · right; rw [e]
      · left; rw [e, hop_neg, neg_neg']
  rcases h with e | e
  · rw [e]
  · rw [e, nrm_neg]

/-! ### Trees as functions on configurations -/

/-- Local state with label `q`: one particle at `q`, or one hole at `q`. -/
def st : Bool → Fin 3 → Fin 8
  | true => ![1, 2, 4]
  | false => ![6, 5, 3]

abbrev Act := List (Fin 8 × Bool)

def den : Act → Cfg → T → Cfg → ℤ
  | [], z, .l v, w => if w = z then v else 0
  | (j, s) :: as, z, .n a b c, w => den as (Function.update z j (st s 0)) a w + den as (Function.update z j (st s 1)) b w + den as (Function.update z j (st s 2)) c w
  | _, _, _, _ => 0

theorem den_z (as : Act) (z w : Cfg) : den as z .z w = 0 := by cases as <;> rfl

theorem den_ax (p : ℤ) : ∀ (as : Act) (z : Cfg) (x u : T) (w : Cfg), wf as.length x → wf as.length u →
    den as z (ax p x u) w = den as z u w + p * den as z x w
  | as, z, .z, u, w, _, _ => by rw [den_z, mul_zero, add_zero]; cases u <;> rfl
  | [], z, .l v, .z, w, _, _ => by
    change (if w = z then p * v else 0) = 0 + p * if w = z then v else 0
    split_ifs <;> ring
  | [], z, .l v, .l v', w, _, _ => by
    change (if w = z then v' + p * v else 0) = (if w = z then v' else 0) + p * if w = z then v else 0
    split_ifs <;> ring
  | [], z, .l _, .n _ _ _, w, _, h => h.elim
  | [], z, .n _ _ _, _, w, h, _ => h.elim
  | _ :: _, z, .l _, _, w, h, _ => h.elim
  | (j, s) :: as, z, .n a b c, .z, w, h, _ => by
    change den as _ (ax p a .z) w + den as _ (ax p b .z) w + den as _ (ax p c .z) w = 0 + p * (den as _ a w + den as _ b w + den as _ c w)
    rw [den_ax p as _ a .z w h.1 (wf_z _), den_ax p as _ b .z w h.2.1 (wf_z _), den_ax p as _ c .z w h.2.2 (wf_z _), den_z, den_z, den_z]; ring
  | (_, _) :: _, _, .n _ _ _, .l _, _, _, h => h.elim
  | (j, s) :: as, z, .n a b c, .n a' b' c', w, h, h' => by
    change den as _ (ax p a a') w + den as _ (ax p b b') w + den as _ (ax p c c') w = (den as _ a' w + den as _ b' w + den as _ c' w) + p * (den as _ a w + den as _ b w + den as _ c w)
    rw [den_ax p as _ a a' w h.1 h'.1, den_ax p as _ b b' w h.2.1 h'.2.1, den_ax p as _ c c' w h.2.2 h'.2.2]; ring

theorem den_ay (p : ℤ) (as : Act) (z : Cfg) (x u : T) (w : Cfg) (h : wf as.length x) (h' : wf as.length u) :
    den as z (ay p x u) w = den as z u w + p * den as z x w := by
  rw [ay_eq]; split_ifs with e
  · rw [e]; ring
  · exact den_ax p as z x u w h h'

/-- Coordinates outside `as` are those of the background. -/
theorem den_supp : ∀ (as : Act) (z : Cfg) (t : T) (w : Cfg) (k : Fin 8), k ∉ as.map Prod.fst → den as z t w ≠ 0 → w k = z k
  | [], z, .z, w, k, _, h => absurd rfl h
  | [], z, .l v, w, k, _, h => by
    by_contra e; exact h (ite_eq_right fun e' => e (by rw [e']))
  | [], z, .n _ _ _, w, k, _, h => absurd rfl h
  | _ :: _, z, .z, w, k, _, h => absurd rfl h
  | _ :: _, z, .l _, w, k, _, h => absurd rfl h
  | (j, s) :: as, z, .n a b c, w, k, hk, h => by
    rw [List.map_cons, List.mem_cons, not_or] at hk
    have u (q) : Function.update z j (st s q) k = z k := Function.update_of_ne hk.1 _ _
    have h' : den as (Function.update z j (st s 0)) a w + den as (Function.update z j (st s 1)) b w + den as (Function.update z j (st s 2)) c w ≠ 0 := h
    by_contra e
    have d (q) (t) : den as (Function.update z j (st s q)) t w = 0 := by
      by_contra e'; exact e ((den_supp as _ t w k hk.2 e').trans (u q))
    exact h' (by rw [d, d, d]; rfl)

theorem fl_fl : ∀ x t, fl x (fl x t) = t := by decide
theorem ell_fl : ∀ x t, ell x (fl x t) = ell x t := by decide +kernel
theorem mv_mv (x : Fin 3) (j : Fin 8) (z : Cfg) : mv x j (mv x j z) = z := by
  unfold mv; rw [Function.update_self, Function.update_idem, fl_fl, Function.update_eq_self]
theorem mv_other (x : Fin 3) {j k : Fin 8} (h : k ≠ j) (z : Cfg) (t : Fin 8) : mv x k (Function.update z j t) = Function.update (mv x k z) j t := by
  unfold mv; rw [Function.update_of_ne h, Function.update_comm h]

theorem den_mv : ∀ (as : Act) (z : Cfg) (t : T) (w : Cfg) (x : Fin 3) (k : Fin 8), k ∉ as.map Prod.fst → den as z t (mv x k w) = den as (mv x k z) t w
  | [], z, .z, _, _, _, _ => rfl
  | [], z, .l v, w, x, k, _ => by
    have : (mv x k w = z) ↔ (w = mv x k z) := ⟨fun h => by rw [← h, mv_mv], fun h => by rw [h, mv_mv]⟩
    change (if mv x k w = z then v else 0) = if w = mv x k z then v else 0
    simp only [this]
  | [], z, .n _ _ _, _, _, _, _ => rfl
  | _ :: _, z, .z, _, _, _, _ => rfl
  | _ :: _, z, .l _, _, _, _, _ => rfl
  | (j, s) :: as, z, .n a b c, w, x, k, hk => by
    rw [List.map_cons, List.mem_cons, not_or] at hk
    change den as _ a (mv x k w) + den as _ b (mv x k w) + den as _ c (mv x k w) = den as _ a w + den as _ b w + den as _ c w
    rw [den_mv as _ a w x k hk.2, den_mv as _ b w x k hk.2, den_mv as _ c w x k hk.2, mv_other x hk.1, mv_other x hk.1, mv_other x hk.1]

/-! ### The operator -/
section Op
variable (X : Fin 3 → ℤ)

/-- One triangle. -/
def tr (k : Fin 8) (F : Cfg → ℤ) (w : Cfg) : ℤ := ∑ x, X x * ell x (w k) * F (mv x k w)
/-- All triangles. -/
def opL (F : Cfg → ℤ) (w : Cfg) : ℤ := ∑ k, tr X k F w

theorem tr_out (as : Act) (z : Cfg) (t : T) (w : Cfg) (k : Fin 8) (h : k ∉ as.map Prod.fst) :
    tr X k (den as z t) w = ∑ x, X x * ell x (z k) * den as (mv x k z) t w := by
  unfold tr
  refine sum_congr rfl fun x _ => ?_
  rw [den_mv as z t w x k h]
  by_cases e : den as (mv x k z) t w = 0
  · rw [e, mul_zero, mul_zero]
  · have := den_supp as _ t w k h e
    unfold mv at this; rw [Function.update_self] at this
    rw [this, ell_fl]

theorem tr_inactive (as : Act) (z : Cfg) (t : T) (w : Cfg) (k : Fin 8) (h : k ∉ as.map Prod.fst) (hz : z k = 0 ∨ z k = 7) :
    tr X k (den as z t) w = 0 := by
  have e : ∀ x, ell x 0 = 0 ∧ ell x 7 = 0 := by decide +kernel
  rw [tr_out X as z t w k h]
  exact sum_eq_zero fun x _ => by rcases hz with a | a <;> rw [a] <;> simp [e]

theorem tr_add (k : Fin 8) (F G : Cfg → ℤ) (w : Cfg) : tr X k (fun w => F w + G w) w = tr X k F w + tr X k G w := by
  unfold tr; rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
theorem tr_smul (k : Fin 8) (g : ℤ) (F : Cfg → ℤ) (w : Cfg) : tr X k (fun w => g * F w) w = g * tr X k F w := by
  unfold tr; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring

theorem ell_st : ∀ s q, ell q (st s q) = 0 ∧ ∀ x, x ≠ q → ell x (st s q) = sgn s 1 := by decide +kernel
theorem fl_st : ∀ s, fl 1 (st s 0) = st s 2 ∧ fl 2 (st s 0) = st s 1 ∧ fl 0 (st s 1) = st s 2 ∧ fl 2 (st s 1) = st s 0 ∧ fl 0 (st s 2) = st s 1 ∧ fl 1 (st s 2) = st s 0 := by decide +kernel

/-- The sum over the active triangles. -/
theorem tr_active : ∀ (as : Act) (z : Cfg) (t : T) (w : Cfg), (as.map Prod.fst).Nodup → wf as.length t →
    ((as.map Prod.fst).map fun k => tr X k (den as z t) w).sum = den as z (hop (X 0) (X 1) (X 2) (as.map Prod.snd) t) w
  | [], z, t, w, _, _ => by cases t <;> rfl
  | (j, s) :: as, z, .z, w, _, _ => by
    have : ∀ L : List (Fin 8), (L.map fun k => tr X k (den ((j, s) :: as) z .z) w).sum = 0 := fun L => by
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
      exact sum_eq_zero fun x _ => mul_zero _
    exact this _
  | (_, _) :: _, _, .l _, _, _, h => h.elim
  | (j, s) :: as, z, .n a b c, w, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨ha, hb, hc⟩ := h
    have hl : (as.map Prod.snd).length = as.length := List.length_map _
    have wh (t) (ht : wf as.length t) : wf as.length (hop (X 0) (X 1) (X 2) (as.map Prod.snd) t) := by
      have := wf_hop (X 0) (X 1) (X 2) (as.map Prod.snd) t (by rwa [hl]); rwa [hl] at this
    have F : den ((j, s) :: as) z (.n a b c) = fun w => (den as (Function.update z j (st s 0)) a w + den as (Function.update z j (st s 1)) b w) + den as (Function.update z j (st s 2)) c w := rfl
    have rest : ((as.map Prod.fst).map fun k => tr X k (den ((j, s) :: as) z (.n a b c)) w).sum =
        den as (Function.update z j (st s 0)) (hop (X 0) (X 1) (X 2) (as.map Prod.snd) a) w + den as (Function.update z j (st s 1)) (hop (X 0) (X 1) (X 2) (as.map Prod.snd) b) w +
          den as (Function.update z j (st s 2)) (hop (X 0) (X 1) (X 2) (as.map Prod.snd) c) w := by
      rw [← tr_active as _ a w hn.2 ha, ← tr_active as _ b w hn.2 hb, ← tr_active as _ c w hn.2 hc, ← List.sum_map_add, ← List.sum_map_add]
      refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
      rw [F, tr_add X k (fun w => _ + _), tr_add]
    have head : tr X j (den ((j, s) :: as) z (.n a b c)) w =
        (sgn s (X 1) * den as (Function.update z j (st s 2)) a w + sgn s (X 2) * den as (Function.update z j (st s 1)) a w) +
        (sgn s (X 0) * den as (Function.update z j (st s 2)) b w + sgn s (X 2) * den as (Function.update z j (st s 0)) b w) +
        (sgn s (X 0) * den as (Function.update z j (st s 1)) c w + sgn s (X 1) * den as (Function.update z j (st s 0)) c w) := by
      have sg (p : ℤ) : p * sgn s 1 = sgn s p := by cases s; exacts [mul_neg_one p, mul_one p]
      have m (x q) (t : T) : den as (mv x j (Function.update z j (st s q))) t w = den as (Function.update z j (fl x (st s q))) t w := by
        unfold mv; rw [Function.update_self, Function.update_idem]
      obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fl_st s
      rw [F, tr_add X j (fun w => _ + _), tr_add, tr_out X as _ a w j hn.1, tr_out X as _ b w j hn.1, tr_out X as _ c w j hn.1]
      simp only [Fin.sum_univ_three, m, Function.update_self]
      rw [(ell_st s 0).1, (ell_st s 1).1, (ell_st s 2).1, (ell_st s 0).2 1 (by decide), (ell_st s 0).2 2 (by decide), (ell_st s 1).2 0 (by decide), (ell_st s 1).2 2 (by decide),
        (ell_st s 2).2 0 (by decide), (ell_st s 2).2 1 (by decide), f1, f2, f3, f4, f5, f6]
      simp only [sg]; ring
    rw [List.map_cons, List.map_cons, List.sum_cons, rest, head]
    change _ = den as (Function.update z j (st s 0)) (ay (sgn s (X 2)) b (ay (sgn s (X 1)) c (hop (X 0) (X 1) (X 2) (as.map Prod.snd) a))) w +
      den as (Function.update z j (st s 1)) (ay (sgn s (X 2)) a (ay (sgn s (X 0)) c (hop (X 0) (X 1) (X 2) (as.map Prod.snd) b))) w +
      den as (Function.update z j (st s 2)) (ay (sgn s (X 1)) a (ay (sgn s (X 0)) b (hop (X 0) (X 1) (X 2) (as.map Prod.snd) c))) w
    rw [den_ay _ _ _ _ _ _ hb (wf_ay _ _ _ _ hc (wh a ha)), den_ay _ _ _ _ _ _ hc (wh a ha), den_ay _ _ _ _ _ _ ha (wf_ay _ _ _ _ hc (wh b hb)), den_ay _ _ _ _ _ _ hc (wh b hb),
      den_ay _ _ _ _ _ _ ha (wf_ay _ _ _ _ hb (wh c hc)), den_ay _ _ _ _ _ _ hb (wh c hc)]
    ring

/-- A sector is admissible: different active triangles, all others empty or full. -/
def adm (as : Act) (z : Cfg) : Prop := (as.map Prod.fst).Nodup ∧ ∀ k, k ∈ as.map Prod.fst ∨ z k = 0 ∨ z k = 7

/-- **The field on a sector is the tree operator.** -/
theorem opL_den {as : Act} {z : Cfg} {t : T} (h : adm as z) (ht : wf as.length t) (w : Cfg) :
    opL X (den as z t) w = den as z (hop (X 0) (X 1) (X 2) (as.map Prod.snd) t) w := by
  rw [← tr_active X as z t w h.1 ht]
  unfold opL
  rw [← sum_subset (subset_univ (as.map Prod.fst).toFinset) fun k _ hk => ?_]
  · exact List.sum_toFinset _ h.1
  · have hk' : k ∉ as.map Prod.fst := fun e => hk (List.mem_toFinset.mpr e)
    exact tr_inactive X as z t w k hk' ((h.2 k).resolve_left hk')
end Op

/-! ### Norms -/
theorem st_inj : ∀ s q r, st s q = st s r → q = r := by decide

theorem den_norm : ∀ (as : Act) (z : Cfg) (t : T), (as.map Prod.fst).Nodup → wf as.length t → ∑ w, den as z t w * den as z t w = nrm t
  | [], z, .z, _, _ => sum_eq_zero fun _ _ => rfl
  | _ :: _, z, .z, _, _ => sum_eq_zero fun _ _ => rfl
  | [], z, .l v, _, _ => by
    change ∑ w, (if w = z then v else 0) * (if w = z then v else 0) = v * v
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  | [], _, .n _ _ _, _, h => h.elim
  | _ :: _, _, .l _, _, h => h.elim
  | (j, s) :: as, z, .n a b c, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨ha, hb, hc⟩ := h
    have cr (q r) (hq : q ≠ r) (t u w) : den as (Function.update z j (st s q)) t w * den as (Function.update z j (st s r)) u w = 0 := by
      by_contra e
      have e1 := den_supp as _ t w j hn.1 (left_ne_zero_of_mul e)
      have e2 := den_supp as _ u w j hn.1 (right_ne_zero_of_mul e)
      rw [Function.update_self] at e1 e2
      exact hq (st_inj s q r (e1.symm.trans e2))
    change _ = nrm a + (nrm b + nrm c)
    rw [← den_norm as (Function.update z j (st s 0)) a hn.2 ha, ← den_norm as (Function.update z j (st s 1)) b hn.2 hb, ← den_norm as (Function.update z j (st s 2)) c hn.2 hc,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    change (den as _ a w + den as _ b w + den as _ c w) * (den as _ a w + den as _ b w + den as _ c w) = _
    linear_combination 2 * cr 0 1 (by decide) a b w + 2 * cr 0 2 (by decide) a c w + 2 * cr 1 2 (by decide) b c w

/-- Occupation number of a local state. -/
def oc (t : Fin 8) : ℕ := (![0, 1, 1, 2, 1, 2, 2, 3] : Fin 8 → ℕ) t
def occ : Act → Cfg → Cfg
  | [], z => z
  | (j, s) :: as, z => occ as (Function.update z j (st s 0))
theorem occ_congr : ∀ (as : Act) (z z' : Cfg), (∀ k, oc (z k) = oc (z' k)) → ∀ k, oc (occ as z k) = oc (occ as z' k)
  | [], _, _, h => h
  | (j, s) :: as, z, z', h => occ_congr as _ _ fun k => by
    by_cases e : k = j
    · subst e; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne e, Function.update_of_ne e, h k]
theorem oc_st : ∀ s q, oc (st s q) = oc (st s 0) := by decide

theorem den_occ : ∀ (as : Act) (z : Cfg) (t : T) (w : Cfg), den as z t w ≠ 0 → ∀ k, oc (w k) = oc (occ as z k)
  | [], z, .z, w, h => absurd rfl h
  | [], z, .l v, w, h => fun k => by
    have e : w = z := by by_contra e; exact h (ite_eq_right e)
    rw [e]; rfl
  | [], z, .n _ _ _, w, h => absurd rfl h
  | _ :: _, z, .z, w, h => absurd rfl h
  | _ :: _, z, .l _, w, h => absurd rfl h
  | (j, s) :: as, z, .n a b c, w, h => by
    have g (q) (t) (e : den as (Function.update z j (st s q)) t w ≠ 0) : ∀ k, oc (w k) = oc (occ ((j, s) :: as) z k) := fun k => by
      rw [den_occ as _ t w e k]
      refine occ_congr as _ _ (fun k => ?_) k
      by_cases e : k = j
      · subst e; rw [Function.update_self, Function.update_self, oc_st]
      · rw [Function.update_of_ne e, Function.update_of_ne e]
    by_cases e0 : den as (Function.update z j (st s 0)) a w = 0
    · by_cases e1 : den as (Function.update z j (st s 1)) b w = 0
      · refine g 2 c fun e2 => h ?_
        change den as _ a w + den as _ b w + den as _ c w = 0
        rw [e0, e1, e2]; rfl
      · exact g 1 b e1
    · exact g 0 a e0

/-! ### Families of sectors -/
/-- Scale, active triangles, background, tree. -/
structure Sec where
  g : ℤ
  as : Act
  z : Cfg
  t : T

def Sec.ok (S : Sec) : Prop := adm S.as S.z ∧ wf S.as.length S.t
/-- The function of a list of sectors. -/
def fam (L : List Sec) (w : Cfg) : ℤ := (L.map fun S => S.g * den S.as S.z S.t w).sum
/-- One application. -/
def stp (X : Fin 3 → ℤ) (S : Sec) : Sec := { S with t := hop (X 0) (X 1) (X 2) (S.as.map Prod.snd) S.t }

theorem stp_ok (X) {S : Sec} (h : S.ok) : (stp X S).ok := ⟨h.1, by
  have hl : (S.as.map Prod.snd).length = S.as.length := List.length_map _
  have := wf_hop (X 0) (X 1) (X 2) (S.as.map Prod.snd) S.t (by rw [hl]; exact h.2)
  rwa [hl] at this⟩

theorem opL_add (X) (F G : Cfg → ℤ) (w) : opL X (fun w => F w + G w) w = opL X F w + opL X G w := by
  unfold opL; rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => tr_add X k F G w
theorem opL_smul (X) (g : ℤ) (F : Cfg → ℤ) (w) : opL X (fun w => g * F w) w = g * opL X F w := by
  unfold opL; rw [mul_sum]; exact sum_congr rfl fun k _ => tr_smul X k g F w

theorem opL_fam (X) : ∀ (L : List Sec), (∀ S ∈ L, S.ok) → opL X (fam L) = fam (L.map (stp X))
  | [], _ => funext fun w => sum_eq_zero fun k _ => sum_eq_zero fun x _ => mul_zero _
  | S :: L, h => by
    funext w
    have e : fam (S :: L) = fun w => S.g * den S.as S.z S.t w + fam L w := funext fun w => List.sum_cons
    have ih := congrFun (opL_fam X L fun S hS => h S (List.mem_cons_of_mem _ hS)) w
    obtain ⟨h1, h2⟩ := h S List.mem_cons_self
    rw [e, opL_add, opL_smul, opL_den X h1 h2, ih]; rfl

theorem iter_fam (X) (p : ℕ) (L : List Sec) (h : ∀ S ∈ L, S.ok) : (opL X)^[p] (fam L) = fam (L.map (stp X)^[p]) ∧ ∀ S ∈ L.map (stp X)^[p], S.ok := by
  induction p with
  | zero => simpa using h
  | succ p ih =>
    have e : L.map (stp X)^[p + 1] = (L.map (stp X)^[p]).map (stp X) := by
      rw [List.map_map]; exact List.map_congr_left fun S _ => Function.iterate_succ_apply' _ _ _
    refine ⟨by rw [Function.iterate_succ_apply', ih.1, opL_fam X _ ih.2, e], fun S hS => ?_⟩
    rw [e] at hS
    obtain ⟨S', h1, rfl⟩ := List.mem_map.mp hS
    exact stp_ok X (ih.2 S' h1)

theorem fam_norm : ∀ (L : List Sec), (∀ S ∈ L, S.ok) → (L.Pairwise fun S S' => ∃ k, oc (occ S.as S.z k) ≠ oc (occ S'.as S'.z k)) →
    ∑ w, fam L w * fam L w = (L.map fun S => S.g * S.g * nrm S.t).sum
  | [], _, _ => sum_eq_zero fun _ _ => rfl
  | S :: L, h, hp => by
    rw [List.pairwise_cons] at hp
    have cr (w) : S.g * den S.as S.z S.t w * fam L w = 0 := by
      unfold fam; rw [← List.sum_map_mul_left]
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨S', hS', rfl⟩ := List.mem_map.mp hy
      by_contra e
      obtain ⟨k, hk⟩ := hp.1 S' hS'
      have e1 := den_occ S.as S.z S.t w (right_ne_zero_of_mul (left_ne_zero_of_mul e)) k
      have e2 := den_occ S'.as S'.z S'.t w (right_ne_zero_of_mul (right_ne_zero_of_mul e)) k
      exact hk (e1.symm.trans e2)
    obtain ⟨h1, h2⟩ := h S List.mem_cons_self
    rw [List.map_cons, List.sum_cons, ← fam_norm L (fun S hS => h S (List.mem_cons_of_mem _ hS)) hp.2, ← den_norm S.as S.z S.t h1.1 h2, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    have e : fam (S :: L) w = S.g * den S.as S.z S.t w + fam L w := List.sum_cons
    rw [e]; linear_combination 2 * cr w

theorem stp_iter (X) (p : ℕ) (S : Sec) : (stp X)^[p] S = { S with t := (hop (X 0) (X 1) (X 2) (S.as.map Prod.snd))^[p] S.t } := by
  induction p with
  | zero => rfl
  | succ p ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl

/-- **Norms of powers of the field on a family of sectors.** -/
theorem family_norm (X : Fin 3 → ℤ) (p : ℕ) (L : List Sec) (h : ∀ S ∈ L, S.ok)
    (hp : L.Pairwise fun S S' => ∃ k, oc (occ S.as S.z k) ≠ oc (occ S'.as S'.z k)) :
    ∑ w, (opL X)^[p] (fam L) w * (opL X)^[p] (fam L) w =
      (L.map fun S => S.g * S.g * nrm ((hop (X 0) (X 1) (X 2) (S.as.map Prod.snd))^[p] S.t)).sum := by
  obtain ⟨e, h'⟩ := iter_fam X p L h
  rw [e, fam_norm _ h' (List.pairwise_map.mpr (hp.imp fun {S S'} => by rw [stp_iter, stp_iter]; exact id)), List.map_map]
  refine congrArg List.sum (List.map_congr_left fun S _ => ?_)
  rw [Function.comp_apply, stp_iter]

#print axioms opL_den
#print axioms den_norm
#print axioms nrm_not
#print axioms family_norm

end FCP.TensorTree
