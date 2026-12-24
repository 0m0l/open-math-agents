import OMAReductions.R_mo_244490_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_244490_R1_H3_R1_H2_R1_H1_R1_H1_R1

open OMA.S_mo_244490 (Cell Rotation box pieces move)

/-- Existence: at least one fully pinned legal assembly exists. -/
def H1 : Prop :=
  ∃ a : Fin 13 → Finset Cell,
    a 4 = (pieces 4).image (fun p => p + ![0, 0, (0 : ℤ)]) ∧
    a 1 = (pieces 1).image (fun p => p + ![0, 0, (3 : ℤ)]) ∧
    (![0, 0, 0] : Cell) ∈ a 9 ∧
    (![2, 0, 0] : Cell) ∈ a 0 ∧
    (![1, 3, 0] : Cell) ∈ a 5 ∧
    (∀ i, a i ⊆ box ∧ ∃ (R : Rotation) (t : Cell), a i = move R t (pieces i)) ∧
    (∀ p ∈ box, ∃! i, p ∈ a i)

/-- Uniqueness: any two fully pinned legal assemblies coincide. -/
def H2 : Prop :=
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

theorem main : H1 → H2 → OMA.R_mo_244490_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro hE hU
  obtain ⟨a0, ha0⟩ := hE
  unfold OMA.R_mo_244490_R1_H3_R1_H2_R1_H1_R1.H1
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun x y => Subtype.ext (hU x.1 y.1 x.2 y.2)⟩, ⟨⟨a0, ha0⟩⟩⟩

end OMA.R_mo_244490_R1_H3_R1_H2_R1_H1_R1_H1_R1
