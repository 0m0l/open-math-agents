import OMAReductions.R_mo_244490_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_244490_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.S_mo_244490 (Cell Rotation box pieces move)
open Matrix

/-- Subset forcing: given the integer-rotation row-norm structure, in any legal
fully-pinned assembly each piece lies inside its cells in the unique exact-cover
solution, computed by exhaustive search of the 4x4x4 box. -/
def H1 : Prop :=
  (∀ R : Rotation, ∀ i : Fin 3,
      R.val i 0 * R.val i 0 + R.val i 1 * R.val i 1 + R.val i 2 * R.val i 2 = 1) →
  ∀ a : Fin 13 → Finset Cell,
    (a 4 = (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) ∧
      a 1 = (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)]) ∧
      (![0, 0, 0] : Cell) ∈ a 9 ∧
      (![2, 0, 0] : Cell) ∈ a 0 ∧
      (![1, 3, 0] : Cell) ∈ a 5 ∧
      (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
      (∀ p ∈ box, ∃! i, p ∈ a i)) →
    ∀ i : Fin 13, a i ⊆
      (![ {![1,0,1], ![2,0,0], ![2,0,1], ![2,0,2], ![3,0,0]},
          {![0,2,3], ![1,0,3], ![1,1,3], ![1,2,3], ![2,2,3]},
          {![1,3,3], ![2,3,3], ![3,1,3], ![3,2,3], ![3,3,3]},
          {![3,0,1], ![3,0,2], ![3,1,0], ![3,1,1], ![3,2,0]},
          {![0,1,0], ![1,0,0], ![1,1,0], ![1,2,0], ![2,1,0]},
          {![0,3,0], ![1,3,0], ![1,3,1], ![1,3,2], ![2,3,2]},
          {![2,3,0], ![3,2,2], ![3,3,0], ![3,3,1], ![3,3,2]},
          {![0,2,2], ![0,3,2], ![0,3,3], ![1,2,2], ![2,2,2]},
          {![0,0,3], ![0,1,1], ![0,1,2], ![0,1,3], ![1,1,1]},
          {![0,0,0], ![0,0,1], ![0,0,2], ![1,0,2], ![1,1,2]},
          {![2,1,1], ![2,2,0], ![2,2,1], ![2,3,1], ![3,2,1]},
          {![2,0,3], ![2,1,2], ![2,1,3], ![3,0,3], ![3,1,2]},
          {![0,2,0], ![0,2,1], ![0,3,1], ![1,2,1]} ] : Fin 13 → Finset Cell) i

/-- Superset forcing: the same, every cell of each solution piece is occupied by
that piece in any legal fully-pinned assembly. Together with H1 this forces each
assembly to equal the explicit solution, so any two of them coincide. -/
def H2 : Prop :=
  (∀ R : Rotation, ∀ i : Fin 3,
      R.val i 0 * R.val i 0 + R.val i 1 * R.val i 1 + R.val i 2 * R.val i 2 = 1) →
  ∀ a : Fin 13 → Finset Cell,
    (a 4 = (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) ∧
      a 1 = (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)]) ∧
      (![0, 0, 0] : Cell) ∈ a 9 ∧
      (![2, 0, 0] : Cell) ∈ a 0 ∧
      (![1, 3, 0] : Cell) ∈ a 5 ∧
      (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
      (∀ p ∈ box, ∃! i, p ∈ a i)) →
    ∀ i : Fin 13,
      (![ {![1,0,1], ![2,0,0], ![2,0,1], ![2,0,2], ![3,0,0]},
          {![0,2,3], ![1,0,3], ![1,1,3], ![1,2,3], ![2,2,3]},
          {![1,3,3], ![2,3,3], ![3,1,3], ![3,2,3], ![3,3,3]},
          {![3,0,1], ![3,0,2], ![3,1,0], ![3,1,1], ![3,2,0]},
          {![0,1,0], ![1,0,0], ![1,1,0], ![1,2,0], ![2,1,0]},
          {![0,3,0], ![1,3,0], ![1,3,1], ![1,3,2], ![2,3,2]},
          {![2,3,0], ![3,2,2], ![3,3,0], ![3,3,1], ![3,3,2]},
          {![0,2,2], ![0,3,2], ![0,3,3], ![1,2,2], ![2,2,2]},
          {![0,0,3], ![0,1,1], ![0,1,2], ![0,1,3], ![1,1,1]},
          {![0,0,0], ![0,0,1], ![0,0,2], ![1,0,2], ![1,1,2]},
          {![2,1,1], ![2,2,0], ![2,2,1], ![2,3,1], ![3,2,1]},
          {![2,0,3], ![2,1,2], ![2,1,3], ![3,0,3], ![3,1,2]},
          {![0,2,0], ![0,2,1], ![0,3,1], ![1,2,1]} ] : Fin 13 → Finset Cell) i ⊆ a i

theorem main : H1 → H2 → OMA.R_mo_244490_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 hC a b Pa Pb
  funext i
  exact (Finset.Subset.antisymm (h1 hC a Pa i) (h2 hC a Pa i)).trans
    (Finset.Subset.antisymm (h1 hC b Pb i) (h2 hC b Pb i)).symm

end OMA.R_mo_244490_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
