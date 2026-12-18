import OMAReductions.R_oeis_a279056_R1_H2_R1
import Mathlib

/-
Every n with 450 < n <= 470 is a sum of four squares with a square side
condition on x, y, z. The leftover is the same claim for every n > 470.
-/

namespace OMA.R_oeis_a279056_R1_H2_R1_H2_R1

private theorem exists_451 :
    ∃ w x y z : ℕ, 0 < w ∧ 451 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 0, 15, 15, by decide, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_452 :
    ∃ w x y z : ℕ, 0 < w ∧ 452 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 1, 15, 15, by decide, by decide, ⟨(1 : ℤ), by decide⟩⟩
private theorem exists_453 :
    ∃ w x y z : ℕ, 0 < w ∧ 453 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 16, 0, 14, by decide, by decide, ⟨(64 : ℤ), by decide⟩⟩
private theorem exists_454 :
    ∃ w x y z : ℕ, 0 < w ∧ 454 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 0, 15, 15, by decide, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_455 :
    ∃ w x y z : ℕ, 0 < w ∧ 455 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 1, 15, 15, by decide, by decide, ⟨(1 : ℤ), by decide⟩⟩
private theorem exists_456 :
    ∃ w x y z : ℕ, 0 < w ∧ 456 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 16, 0, 14, by decide, by decide, ⟨(64 : ℤ), by decide⟩⟩
private theorem exists_457 :
    ∃ w x y z : ℕ, 0 < w ∧ 457 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 16, 10, 10, by decide, by decide, ⟨(64 : ℤ), by decide⟩⟩
private theorem exists_458 :
    ∃ w x y z : ℕ, 0 < w ∧ 458 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 4, 0, 21, by decide, by decide, ⟨(8 : ℤ), by decide⟩⟩
private theorem exists_459 :
    ∃ w x y z : ℕ, 0 < w ∧ 459 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 0, 15, 15, by decide, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_460 :
    ∃ w x y z : ℕ, 0 < w ∧ 460 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 16, 10, 10, by decide, by decide, ⟨(64 : ℤ), by decide⟩⟩
private theorem exists_461 :
    ∃ w x y z : ℕ, 0 < w ∧ 461 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 4, 0, 21, by decide, by decide, ⟨(8 : ℤ), by decide⟩⟩
private theorem exists_462 :
    ∃ w x y z : ℕ, 0 < w ∧ 462 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨4, 9, 13, 14, by decide, by decide, ⟨(1 : ℤ), by decide⟩⟩
private theorem exists_463 :
    ∃ w x y z : ℕ, 0 < w ∧ 463 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨7, 9, 18, 3, by decide, by decide, ⟨(63 : ℤ), by decide⟩⟩
private theorem exists_464 :
    ∃ w x y z : ℕ, 0 < w ∧ 464 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨8, 0, 0, 20, by decide, by decide, ⟨(0 : ℤ), by decide⟩⟩
private theorem exists_465 :
    ∃ w x y z : ℕ, 0 < w ∧ 465 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 16, 10, 10, by decide, by decide, ⟨(64 : ℤ), by decide⟩⟩
private theorem exists_466 :
    ∃ w x y z : ℕ, 0 < w ∧ 466 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨3, 4, 0, 21, by decide, by decide, ⟨(8 : ℤ), by decide⟩⟩
private theorem exists_467 :
    ∃ w x y z : ℕ, 0 < w ∧ 467 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 4, 15, 15, by decide, by decide, ⟨(8 : ℤ), by decide⟩⟩
private theorem exists_468 :
    ∃ w x y z : ℕ, 0 < w ∧ 468 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨4, 16, 0, 14, by decide, by decide, ⟨(64 : ℤ), by decide⟩⟩
private theorem exists_469 :
    ∃ w x y z : ℕ, 0 < w ∧ 469 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨1, 0, 18, 12, by decide, by decide, ⟨(72 : ℤ), by decide⟩⟩
private theorem exists_470 :
    ∃ w x y z : ℕ, 0 < w ∧ 470 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
  refine ⟨2, 4, 15, 15, by decide, by decide, ⟨(8 : ℤ), by decide⟩⟩

private theorem exists_of_range (n : ℕ) (hn : 450 < n) (hN : n ≤ 470) (_hpos : 0 < n) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ) := by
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
    ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 470 < n → 0 < n →
    ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (x ^ 3 + 4 * y * z * (y - z) : ℤ)

theorem H1_holds : H1 := by
  intro n hn hN hpos
  exact exists_of_range n hn hN hpos

theorem main : H1 → H2 → OMA.R_oeis_a279056_R1_H2_R1.H2 := by
  intro h1 h2 n hgt hpos
  by_cases hle : n ≤ 470
  · exact h1 n hgt hle hpos
  · exact h2 n (Nat.lt_of_not_ge hle) hpos

end OMA.R_oeis_a279056_R1_H2_R1_H2_R1
