import Orbital
namespace FCP.BMNFinite
open OAI.BFSSQuantum Real
noncomputable section
abbrev Row := ColorIndex 2 → ℝ
def row (x : Boson 2) (k : Fin 9) : Row := fun c => x (k,c)
variable (i j : Fin 9)
theorem rot_row (t : ℝ) (x : Boson 2) (k : Fin 9) :
    row (rot i j t x) k =
      if k = i then cos t • row x i - sin t • row x j
      else if k = j then sin t • row x i + cos t • row x j
      else row x k := by
  funext c
  split_ifs <;> simp_all [row,rot]

theorem color_commutes (t : ℝ) (B : Boson 2 → Boson 2) (C : Row →ₗ[ℝ] Row)
    (hb : ∀ x k, row (B x) k = C (row x k)) (x : Boson 2) :
    rot i j t (B x) = B (rot i j t x) := by
  have e (k : Fin 9) : row (rot i j t (B x)) k = row (B (rot i j t x)) k := by
    rw [hb,rot_row,rot_row]
    split_ifs <;> simp [hb]
  ext ⟨k,c⟩
  exact congrFun (e k) c

theorem combined_equivariant (M : AlgebraData 2) (h : i < j) (t : ℝ)
    (B : Boson 2 → Boson 2) (C : Row →ₗ[ℝ] Row) (F : Fermion 2 → Fermion 2)
    (hb : ∀ x k, row (B x) k = C (row x k))
    (hs : ∀ v, sourceSpin M i j t (F v) = F (sourceSpin M i j t v))
    (f : SmoothCore 2) (hf : ∀ x, f (B x) = F (f x)) (x : Boson 2) :
    combined i j M h t f (B x) = F (combined i j M h t f x) := by
  rw [combined_apply,combined_apply,color_commutes i j t B C hb,hf,hs]

theorem combined_period (M : AlgebraData 2) (h : i < j) (t : ℝ) (f : SmoothCore 2) :
    combined i j M h (t+4*π) f = combined i j M h t f := by
  apply DFunLike.ext
  intro x
  have he : rot i j (4*π) x = x := by
    rw [show 4*π = 2*π+2*π by ring,rot_add i j h,rot_turn,rot_turn]
  rw [combined_apply,combined_apply,sourceSpin_periodic M i j h,
    add_comm t,rot_add i j h,he]
#print axioms color_commutes
#print axioms combined_equivariant
#print axioms combined_period
end
end FCP.BMNFinite
