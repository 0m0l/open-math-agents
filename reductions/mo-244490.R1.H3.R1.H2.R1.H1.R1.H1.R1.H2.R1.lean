import OMAReductions.R_mo_244490_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_244490_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1

open OMA.S_mo_244490 (Cell Rotation box pieces move)
open Matrix

/-- Reusable structural fact: every integer rotation matrix has rows of squared
norm one. Over the integers this forces each entry into {-1,0,1}, so each piece
has only finitely many legal placements inside the box. That finiteness is what
the forcing argument of H2 relies on. -/
def H1 : Prop :=
  ∀ R : Rotation, ∀ i : Fin 3,
    R.val i 0 * R.val i 0 + R.val i 1 * R.val i 1 + R.val i 2 * R.val i 2 = 1

/-- Forcing / uniqueness: given the rotation row-norm structure, any two legal
fully-pinned assemblies coincide. -/
def H2 : Prop :=
  (∀ R : Rotation, ∀ i : Fin 3,
      R.val i 0 * R.val i 0 + R.val i 1 * R.val i 1 + R.val i 2 * R.val i 2 = 1) →
  ∀ a b : Fin 13 → Finset Cell,
    (a 4 = (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) ∧
      a 1 = (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)]) ∧
      (![0, 0, 0] : Cell) ∈ a 9 ∧
      (![2, 0, 0] : Cell) ∈ a 0 ∧
      (![1, 3, 0] : Cell) ∈ a 5 ∧
      (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
      (∀ p ∈ box, ∃! i, p ∈ a i)) →
    (b 4 = (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) ∧
      b 1 = (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)]) ∧
      (![0, 0, 0] : Cell) ∈ b 9 ∧
      (![2, 0, 0] : Cell) ∈ b 0 ∧
      (![1, 3, 0] : Cell) ∈ b 5 ∧
      (∀ i, b i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), b i = move R t (pieces i)) ∧
      (∀ p ∈ box, ∃! i, p ∈ b i)) →
    a = b

theorem main : H1 → H2 → OMA.R_mo_244490_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro hC hF
  exact hF hC

end OMA.R_mo_244490_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
