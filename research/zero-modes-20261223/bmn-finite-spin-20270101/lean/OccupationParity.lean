import PhysicalSpin
import Mathlib.Basic.Complex.Basic
namespace FCP.BMNFinite
noncomputable section
variable {A : Type*} [Ring A] [Algebra ℂ A]

def modeZ (c a : A) : A := 1 - (2 : ℂ) • (c*a)

theorem mode_pair (c a : A) (hc : c*c=0) (ha : a*a=0) (h : c*a+a*c=1) :
    (c+a) * (Complex.I • (c-a)) = Complex.I • modeZ c a := by
  rw [mul_smul_comm]
  congr 1
  have h' : a*c = 1 - c*a := by
    calc
      a*c = c*a+a*c-c*a := by abel
      _ = _ := by rw [h]
  simp only [add_mul,mul_sub,hc,ha,h',modeZ,two_smul]
  abel

theorem word_smul (ι : Type*) (d : ι → A) (z : ℂ) (L : List ι) :
    word (fun i => z • d i) L = (z^L.length) • word d L := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [word_cons,ih,List.length_cons,pow_succ',smul_mul_smul_comm]

abbrev Mode := Fin 3 × Fin 8
def evenSpin (j : Fin 8) : Fin 16 := ⟨2*j.val, by omega⟩
def oddSpin (j : Fin 8) : Fin 16 := ⟨2*j.val+1, by omega⟩
def modeList : List Mode :=
  (List.finRange 3).flatMap fun c => (List.finRange 8).map fun j => (c,j)

omit [Algebra ℂ A] in
/-- The mode labels are precisely the adjacent pairs in each color word. -/
theorem volume_group (d : Index → A) :
    volume d = word (fun m : Mode => d (m.1,evenSpin m.2) * d (m.1,oddSpin m.2)) modeList := by
  -- Reduce the finite index lists only, leaving the operators opaque.
  have h16 : List.finRange 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := by decide
  have h8 : List.finRange 8 = [0,1,2,3,4,5,6,7] := by decide
  have h3 : List.finRange 3 = [0,1,2] := by decide
  unfold volume modeList
  rw [h16,h8,h3]
  simp only [List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,
    List.cons_append,List.nil_append,word_cons,word_nil,mul_one]
  -- The label equalities are definitional.
  simp only [evenSpin, oddSpin]
  noncomm_ring

def occupationParity (c a : Mode → A) : A :=
    word (fun m => modeZ (c m) (a m)) modeList

theorem modeList_length : modeList.length = 24 := by decide

theorem volume_occupation (d : Index → A) (c a : Mode → A)
    (hc : ∀ m, c m*c m=0) (ha : ∀ m, a m*a m=0)
    (hca : ∀ m, c m*a m+a m*c m=1)
    (he : ∀ m : Mode, d (m.1,evenSpin m.2) = c m+a m)
    (ho : ∀ m : Mode, d (m.1,oddSpin m.2) = Complex.I • (c m-a m)) :
    volume d = occupationParity c a := by
  rw [volume_group]
  have heq : (fun m : Mode => d (m.1,evenSpin m.2)*d (m.1,oddSpin m.2)) =
      fun m => Complex.I • modeZ (c m) (a m) := by
    funext m
    rw [he m,ho m,mode_pair _ _ (hc m) (ha m) (hca m)]
  rw [heq, word_smul, modeList_length]
  have hI : Complex.I^24 = 1 := by
    rw [show (24 : ℕ) = 2*12 by decide, pow_mul, Complex.I_sq]
    norm_num
  simp [hI,occupationParity]

#print axioms mode_pair
#print axioms word_smul
#print axioms volume_group
#print axioms volume_occupation
end
end FCP.BMNFinite
