import RotCore
namespace FCP.BMNFinite
variable {A ι : Type*} [Ring A] [LinearOrder ι]

def signed (b : Bool) (a : A) : A := if b then -a else a

@[simp] theorem signed_false (a : A) : signed false a = a := rfl
@[simp] theorem signed_true (a : A) : signed true a = -a := rfl
theorem signed_mul_left (b : Bool) (a c : A) :
    signed b a * c = signed b (a*c) := by cases b <;> simp [signed]
theorem signed_mul_right (b : Bool) (a c : A) :
    a * signed b c = signed b (a*c) := by cases b <;> simp [signed]
theorem signed_signed (b c : Bool) (a : A) :
    signed b (signed c a) = signed (b ^^ c) a := by cases b <;> cases c <;> simp [signed]

def word (d : ι → A) (L : List ι) : A := (L.map d).prod
omit [LinearOrder ι] in
@[simp] theorem word_nil (d : ι → A) : word d [] = 1 := rfl
omit [LinearOrder ι] in
@[simp] theorem word_cons (d : ι → A) (x : ι) (L : List ι) :
    word d (x::L) = d x * word d L := rfl

def ins (x : ι) : List ι → Bool × List ι
  | [] => (false,[x])
  | y::ys => if x ≤ y then (false,x::y::ys)
      else let (b,zs) := ins x ys; (!b,y::zs)

theorem ins_perm (x : ι) (L : List ι) : (ins x L).2.Perm (x::L) := by
  induction L with
  | nil => simp [ins]
  | cons y ys ih =>
    by_cases h : x ≤ y
    · simp [ins,h]
    · simp only [ins,h,ite_false]
      exact (ih.cons y).trans (List.Perm.swap x y ys)

theorem ins_eval (d : ι → A) (ha : ∀ x y, x ≠ y → d x*d y = -(d y*d x))
    (x : ι) (L : List ι) (h : x ∉ L) :
    word d (x::L) = signed (ins x L).1 (word d (ins x L).2) := by
  induction L with
  | nil => simp [ins]
  | cons y ys ih =>
    by_cases hy : x ≤ y
    · simp [ins,hy]
    · have hn : x ≠ y := by
        intro hxy
        subst y
        exact hy le_rfl
      have ht : x ∉ ys := fun hx => h (by simp [hx])
      simp only [ins,hy,ite_false,word_cons]
      calc
        d x * (d y * word d ys) = -(d y * (d x * word d ys)) := by
          rw [← mul_assoc,ha x y hn,neg_mul, mul_assoc]
        _ = -(d y * signed (ins x ys).1 (word d (ins x ys).2)) := by
          rw [← word_cons d x ys, ih ht]
        _ = _ := by
          cases hb : (ins x ys).1 <;> simp [signed]

def normalize : List ι → Bool × List ι
  | [] => (false,[])
  | x::xs => let (b,zs) := normalize xs
             let (c,ys) := ins x zs
             (b ^^ c, ys)

theorem norm_perm (L : List ι) : (normalize L).2.Perm L := by
  induction L with
  | nil => simp [normalize]
  | cons x xs ih =>
    exact (ins_perm x (normalize xs).2).trans (ih.cons x)

theorem norm_eval (d : ι → A) (ha : ∀ x y, x ≠ y → d x*d y = -(d y*d x))
    (L : List ι) (h : L.Nodup) :
    word d L = signed (normalize L).1 (word d (normalize L).2) := by
  induction L with
  | nil => simp [normalize]
  | cons x xs ih =>
    have hn := List.nodup_cons.mp h
    have hp : x ∉ (normalize xs).2 := fun hx =>
      hn.1 ((norm_perm xs).mem_iff.mp hx)
    simp only [normalize,word_cons]
    rw [ih hn.2, signed_mul_right, ← word_cons,
      ins_eval d ha x (normalize xs).2 hp, signed_signed]

/-- Complete reduction of a signed word to its normalized representative. -/
theorem signed_norm_eval (d : ι → A) (ha : ∀ x y, x ≠ y → d x*d y = -(d y*d x))
    (b : Bool) (L : List ι) (h : L.Nodup) :
    signed b (word d L) =
      signed (b ^^ (normalize L).1) (word d (normalize L).2) := by
  conv_lhs => rw [norm_eval d ha L h]
  rw [signed_signed]

#print axioms ins_perm
#print axioms ins_eval
#print axioms norm_perm
#print axioms norm_eval
#print axioms signed_norm_eval
end FCP.BMNFinite
