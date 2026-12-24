import OMAReductions.R_oeis_a306790_R1_H2_R1
import Mathlib

/-
Every n with 450 < n <= 470 is a nonzero generalized pentagonal number plus the
stated cubic binomial forms. The leftover is the same claim for every n > 470.
-/

namespace OMA.R_oeis_a306790_R1_H2_R1_H2_R1

private theorem exists_451 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (451 : ℤ) := by
  refine ⟨(-5 : ℤ), 8, 6, by decide, by decide⟩
private theorem exists_452 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (452 : ℤ) := by
  refine ⟨(-14 : ℤ), 0, 9, by decide, by decide⟩
private theorem exists_453 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (453 : ℤ) := by
  refine ⟨(-15 : ℤ), 1, 8, by decide, by decide⟩
private theorem exists_454 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (454 : ℤ) := by
  refine ⟨(12 : ℤ), 2, 10, by decide, by decide⟩
private theorem exists_455 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (455 : ℤ) := by
  refine ⟨(-17 : ℤ), 3, 0, by decide, by decide⟩
private theorem exists_456 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (456 : ℤ) := by
  refine ⟨(-17 : ℤ), 3, 1, by decide, by decide⟩
private theorem exists_457 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (457 : ℤ) := by
  refine ⟨(-17 : ℤ), 2, 4, by decide, by decide⟩
private theorem exists_458 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (458 : ℤ) := by
  refine ⟨(-7 : ℤ), 6, 10, by decide, by decide⟩
private theorem exists_459 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (459 : ℤ) := by
  refine ⟨(-17 : ℤ), 3, 2, by decide, by decide⟩
private theorem exists_460 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (460 : ℤ) := by
  refine ⟨(-17 : ℤ), 0, 5, by decide, by decide⟩
private theorem exists_461 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (461 : ℤ) := by
  refine ⟨(-10 : ℤ), 3, 11, by decide, by decide⟩
private theorem exists_462 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (462 : ℤ) := by
  refine ⟨(-16 : ℤ), 3, 6, by decide, by decide⟩
private theorem exists_463 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (463 : ℤ) := by
  refine ⟨(-17 : ℤ), 1, 5, by decide, by decide⟩
private theorem exists_464 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (464 : ℤ) := by
  refine ⟨(-14 : ℤ), 2, 9, by decide, by decide⟩
private theorem exists_465 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (465 : ℤ) := by
  refine ⟨(-17 : ℤ), 3, 3, by decide, by decide⟩
private theorem exists_466 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (466 : ℤ) := by
  refine ⟨(-12 : ℤ), 7, 2, by decide, by decide⟩
private theorem exists_467 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (467 : ℤ) := by
  refine ⟨(-14 : ℤ), 4, 8, by decide, by decide⟩
private theorem exists_468 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (468 : ℤ) := by
  refine ⟨(-8 : ℤ), 2, 12, by decide, by decide⟩
private theorem exists_469 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (469 : ℤ) := by
  refine ⟨(1 : ℤ), 2, 13, by decide, by decide⟩
private theorem exists_470 :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (470 : ℤ) := by
  refine ⟨(-15 : ℤ), 5, 5, by decide, by decide⟩

private theorem exists_of_range (n : ℕ) (hn : 450 < n) (hN : n ≤ 470) (_hpos : 0 < n) :
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (n : ℤ) := by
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
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (n : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 470 < n → 0 < n →
    ∃ x : ℤ, ∃ y z : ℕ, x ≠ 0 ∧
      x * (3 * x + 1) / 2 + ((y : ℤ) * (y + 1) * (y + 2)) / 2 +
        ((z : ℤ) * (z + 1) * (z + 2)) / 6 = (n : ℤ)

theorem H1_holds : H1 := by
  intro n hn hN hpos
  exact exists_of_range n hn hN hpos

theorem main : H1 → H2 → OMA.R_oeis_a306790_R1_H2_R1.H2 := by
  intro h1 h2 n hgt hpos
  by_cases hle : n ≤ 470
  · exact h1 n hgt hle hpos
  · exact h2 n (Nat.lt_of_not_ge hle) hpos

end OMA.R_oeis_a306790_R1_H2_R1_H2_R1
