import OMAReductions.R_oeis_a262956_R1_H2_R1
import Mathlib

/-
Every n with 450 < n <= 470 is, or is one less than, a sum of a fourth power,
a square and a positive triangular number. The leftover is the same claim for
every n > 470.
-/

namespace OMA.R_oeis_a262956_R1_H2_R1_H2_R1

private theorem exists_451 :
    ∃ x w y : ℕ, 0 < y ∧ (451 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      451 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 4, 29, by decide, Or.inl (by decide)⟩
private theorem exists_452 :
    ∃ x w y : ℕ, 0 < y ∧ (452 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      452 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 19, 13, by decide, Or.inl (by decide)⟩
private theorem exists_453 :
    ∃ x w y : ℕ, 0 < y ∧ (453 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      453 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 19, 13, by decide, Or.inl (by decide)⟩
private theorem exists_454 :
    ∃ x w y : ℕ, 0 < y ∧ (454 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      454 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 7, 28, by decide, Or.inr (by decide)⟩
private theorem exists_455 :
    ∃ x w y : ℕ, 0 < y ∧ (455 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      455 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 7, 28, by decide, Or.inl (by decide)⟩
private theorem exists_456 :
    ∃ x w y : ℕ, 0 < y ∧ (456 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      456 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 15, 21, by decide, Or.inl (by decide)⟩
private theorem exists_457 :
    ∃ x w y : ℕ, 0 < y ∧ (457 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      457 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 15, 21, by decide, Or.inl (by decide)⟩
private theorem exists_458 :
    ∃ x w y : ℕ, 0 < y ∧ (458 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      458 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨2, 6, 28, by decide, Or.inl (by decide)⟩
private theorem exists_459 :
    ∃ x w y : ℕ, 0 < y ∧ (459 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      459 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 9, 27, by decide, Or.inl (by decide)⟩
private theorem exists_460 :
    ∃ x w y : ℕ, 0 < y ∧ (460 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      460 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 5, 29, by decide, Or.inl (by decide)⟩
private theorem exists_461 :
    ∃ x w y : ℕ, 0 < y ∧ (461 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      461 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 5, 29, by decide, Or.inl (by decide)⟩
private theorem exists_462 :
    ∃ x w y : ℕ, 0 < y ∧ (462 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      462 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 21, 6, by decide, Or.inl (by decide)⟩
private theorem exists_463 :
    ∃ x w y : ℕ, 0 < y ∧ (463 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      463 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 21, 6, by decide, Or.inl (by decide)⟩
private theorem exists_464 :
    ∃ x w y : ℕ, 0 < y ∧ (464 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      464 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 0, 30, by decide, Or.inr (by decide)⟩
private theorem exists_465 :
    ∃ x w y : ℕ, 0 < y ∧ (465 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      465 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 0, 30, by decide, Or.inl (by decide)⟩
private theorem exists_466 :
    ∃ x w y : ℕ, 0 < y ∧ (466 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      466 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 1, 30, by decide, Or.inl (by decide)⟩
private theorem exists_467 :
    ∃ x w y : ℕ, 0 < y ∧ (467 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      467 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨1, 1, 30, by decide, Or.inl (by decide)⟩
private theorem exists_468 :
    ∃ x w y : ℕ, 0 < y ∧ (468 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      468 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨2, 19, 13, by decide, Or.inl (by decide)⟩
private theorem exists_469 :
    ∃ x w y : ℕ, 0 < y ∧ (469 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      469 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 2, 30, by decide, Or.inl (by decide)⟩
private theorem exists_470 :
    ∃ x w y : ℕ, 0 < y ∧ (470 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      470 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  refine ⟨0, 8, 28, by decide, Or.inl (by decide)⟩

private theorem exists_of_range (n : ℕ) (hn : 450 < n) (hN : n ≤ 470) (_hpos : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  have h0 : 451 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
  · exact exists_451
  · exact exists_452
  · exact exists_453
  · exact exists_454
  · exact exists_455
  · exact exists_456
  · exact exists_457
  · exact exists_458
  · exact exists_459
  · exact exists_460
  · exact exists_461
  · exact exists_462
  · exact exists_463
  · exact exists_464
  · exact exists_465
  · exact exists_466
  · exact exists_467
  · exact exists_468
  · exact exists_469
  · exact exists_470

def H1 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 470 → 0 < n →
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2)

def H2 : Prop :=
  ∀ n : ℕ, 470 < n → 0 < n →
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2)

theorem H1_holds : H1 := by
  intro n hn hN hpos
  exact exists_of_range n hn hN hpos

theorem main : H1 → H2 → OMA.R_oeis_a262956_R1_H2_R1.H2 := by
  intro h1 h2 n hgt hpos
  by_cases hle : n ≤ 470
  · exact h1 n hgt hle hpos
  · exact h2 n (Nat.lt_of_not_ge hle) hpos

end OMA.R_oeis_a262956_R1_H2_R1_H2_R1
