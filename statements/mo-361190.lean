import Mathlib

/-!
# Conjugacy of elements in a parabolic subgroup
Source: https://mathoverflow.net/questions/361190

Negative answer to the refined question, in the standard upper triangular
Borel (a parabolic subgroup) of the connected complex reductive group GL₃.
Here g = I + E₁₂ and h = I + E₁₃. Both are invertible upper triangular
matrices with diagonal (1,1,1), hence have the same image in the reductive
quotient (the diagonal torus). An invertible permutation matrix conjugates
them, but no invertible upper triangular matrix does. Conjugacy is written
as Xg = hX to avoid choosing inverses.
-/

namespace OMA.S_mo_361190
open scoped Matrix

abbrev M := Matrix (Fin 3) (Fin 3) ℂ

def g : M := !![1, 1, 0; 0, 1, 0; 0, 0, 1]
def h : M := !![1, 0, 1; 0, 1, 0; 0, 0, 1]
def s : M := !![1, 0, 0; 0, 0, 1; 0, 1, 0]
def Upper (A : M) : Prop := ∀ i j, i > j → A i j = 0
def Inv (A : M) : Prop := ∃ B : M, A * B = 1 ∧ B * A = 1

theorem main :
    Upper g ∧ Inv g ∧ Upper h ∧ Inv h ∧
    (∀ i, g i i = 1 ∧ h i i = 1) ∧
    Inv s ∧ s * g = h * s ∧
    ¬ ∃ X : M, Upper X ∧ Inv X ∧ X * g = h * X := by
  sorry

end OMA.S_mo_361190
