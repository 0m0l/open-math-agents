import OMAReductions.R_oeis_a273458_R1_H2_R1
import Mathlib

/-
Every n with 450 < n <= 470 is a sum of four integer squares with the stated
ordering and a cubic linear form. The leftover is the same claim for every n > 470.
-/

namespace OMA.R_oeis_a273458_R1_H2_R1_H2_R1

private theorem exists_451 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (451 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(7 : ℤ), (1 : ℤ), (1 : ℤ), (20 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_452 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (452 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (1 : ℤ), (9 : ℤ), (-17 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_453 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (453 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (6 : ℤ), (8 : ℤ), (17 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_454 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (454 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (1 : ℤ), (8 : ℤ), (-17 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_455 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (455 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(9 : ℤ), (3 : ℤ), (2 : ℤ), (19 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_456 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (456 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(14 : ℤ), (0 : ℤ), (2 : ℤ), (-16 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_457 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (457 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(7 : ℤ), (2 : ℤ), (2 : ℤ), (20 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_458 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (458 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(12 : ℤ), (0 : ℤ), (5 : ℤ), (-17 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_459 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (459 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(3 : ℤ), (0 : ℤ), (3 : ℤ), (21 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_460 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (460 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(11 : ℤ), (1 : ℤ), (7 : ℤ), (-17 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_461 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (461 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(4 : ℤ), (0 : ℤ), (2 : ℤ), (21 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_462 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (462 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(11 : ℤ), (8 : ℤ), (-9 : ℤ), (14 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_463 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (463 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (1 : ℤ), (-1 : ℤ), (19 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_464 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (464 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(14 : ℤ), (6 : ℤ), (6 : ℤ), (-14 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_465 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (465 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (0 : ℤ), (-1 : ℤ), (20 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_466 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (466 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(11 : ℤ), (7 : ℤ), (-10 : ℤ), (14 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_467 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (467 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(4 : ℤ), (1 : ℤ), (3 : ℤ), (21 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_468 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (468 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(13 : ℤ), (3 : ℤ), (11 : ℤ), (-13 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_469 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (469 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(8 : ℤ), (2 : ℤ), (1 : ℤ), (20 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_470 :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (470 : ℤ) ∧
      0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧ |z| ≤ |w| ∧
      ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
  refine ⟨(10 : ℤ), (8 : ℤ), (-9 : ℤ), (15 : ℤ), by decide, by decide, by decide,
    by decide, by decide, ⟨2, by decide⟩⟩

private theorem exists_of_range (n : ℕ) (hn : 450 < n) (hN : n ≤ 470) :
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (n : ℤ) ∧ 0 ≤ y ∧ y ≤ x ∧
      |z| ≤ x ∧ |z| ≤ |w| ∧ ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3 := by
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
  ∀ n : ℕ, 450 < n → n ≤ 470 →
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (n : ℤ) ∧ 0 ≤ y ∧ y ≤ x ∧
      |z| ≤ x ∧ |z| ≤ |w| ∧ ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3

def H2 : Prop :=
  ∀ n : ℕ, 470 < n →
    ∃ x y z w : ℤ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (n : ℤ) ∧ 0 ≤ y ∧ y ≤ x ∧
      |z| ≤ x ∧ |z| ≤ |w| ∧ ∃ m : ℕ, x - y + z + w = (m : ℤ) ^ 3

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a273458_R1_H2_R1.H2 := by
  intro h1 h2 n hgt
  by_cases hle : n ≤ 470
  · exact h1 n hgt hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a273458_R1_H2_R1_H2_R1
