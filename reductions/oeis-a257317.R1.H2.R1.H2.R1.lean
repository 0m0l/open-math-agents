import OMAReductions.R_oeis_a257317_R1_H2_R1
import Mathlib

open OMA.S_oeis_a257317

/-
Every n with 450 < n <= 470 is a sum of two distinct elements of S, one even.
The leftover is every n > 470.
-/

namespace OMA.R_oeis_a257317_R1_H2_R1_H2_R1

private theorem exists_451 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 451 = a + b := by
  refine ⟨1, 450,
    ⟨4, by norm_num, by norm_num, by decide⟩,
    ⟨1350, by norm_num, by norm_num, by decide⟩,
    by decide, Or.inr (by decide), by decide⟩
private theorem exists_452 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 452 = a + b := by
  refine ⟨2, 450,
    ⟨6, by norm_num, by norm_num, by decide⟩,
    ⟨1350, by norm_num, by norm_num, by decide⟩,
    by decide, Or.inl (by decide), by decide⟩
private theorem exists_453 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 453 = a + b := by
  refine ⟨3, 450,
    ⟨10, by norm_num, by norm_num, by decide⟩,
    ⟨1350, by norm_num, by norm_num, by decide⟩,
    by decide, Or.inr (by decide), by decide⟩
private theorem exists_454 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 454 = a + b := by
  refine ⟨0, 454,
    ⟨2, by norm_num, by norm_num, by decide⟩,
    ⟨1364, by norm_num, by norm_num, by decide⟩,
    by decide, Or.inl (by decide), by decide⟩
private theorem exists_455 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 455 = a + b := by
  refine ⟨1, 454,
    ⟨4, by norm_num, by norm_num, by decide⟩,
    ⟨1364, by norm_num, by norm_num, by decide⟩,
    by decide, Or.inr (by decide), by decide⟩
private theorem exists_456 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 456 = a + b := by
  refine ⟨2, 454,
    ⟨6, by norm_num, by norm_num, by decide⟩,
    ⟨1364, by norm_num, by norm_num, by decide⟩,
    by decide, Or.inl (by decide), by decide⟩
private theorem exists_457 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 457 = a + b := by
  refine ⟨3, 454,
    ⟨10, by norm_num, by norm_num, by decide⟩,
    ⟨1364, by norm_num, by norm_num, by decide⟩,
    by decide, Or.inr (by decide), by decide⟩
private theorem exists_458 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 458 = a + b := by
  refine ⟨0, 458,
    ⟨2, by norm_num, by norm_num, by decide⟩,
    ⟨1376, by norm_num, by norm_num, by decide⟩,
    by decide, Or.inl (by decide), by decide⟩
private theorem exists_459 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 459 = a + b := by
  refine ⟨1, 458,
    ⟨4, by norm_num, by norm_num, by decide⟩,
    ⟨1376, by norm_num, by norm_num, by decide⟩,
    by decide, Or.inr (by decide), by decide⟩
private theorem exists_460 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 460 = a + b := by
  refine ⟨2, 458,
    ⟨6, by norm_num, by norm_num, by decide⟩,
    ⟨1376, by norm_num, by norm_num, by decide⟩,
    by decide, Or.inl (by decide), by decide⟩
private theorem exists_461 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 461 = a + b := by
  refine ⟨3, 458,
    ⟨10, by norm_num, by norm_num, by decide⟩,
    ⟨1376, by norm_num, by norm_num, by decide⟩,
    by decide, Or.inr (by decide), by decide⟩
private theorem exists_462 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 462 = a + b := by
  refine ⟨0, 462,
    ⟨2, by norm_num, by norm_num, by decide⟩,
    ⟨1386, by norm_num, by norm_num, by decide⟩,
    by decide, Or.inl (by decide), by decide⟩
private theorem exists_463 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 463 = a + b := by
  refine ⟨1, 462,
    ⟨4, by norm_num, by norm_num, by decide⟩,
    ⟨1386, by norm_num, by norm_num, by decide⟩,
    by decide, Or.inr (by decide), by decide⟩
private theorem exists_464 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 464 = a + b := by
  refine ⟨2, 462,
    ⟨6, by norm_num, by norm_num, by decide⟩,
    ⟨1386, by norm_num, by norm_num, by decide⟩,
    by decide, Or.inl (by decide), by decide⟩
private theorem exists_465 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 465 = a + b := by
  refine ⟨3, 462,
    ⟨10, by norm_num, by norm_num, by decide⟩,
    ⟨1386, by norm_num, by norm_num, by decide⟩,
    by decide, Or.inr (by decide), by decide⟩
private theorem exists_466 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 466 = a + b := by
  refine ⟨4, 462,
    ⟨14, by norm_num, by norm_num, by decide⟩,
    ⟨1386, by norm_num, by norm_num, by decide⟩,
    by decide, Or.inl (by decide), by decide⟩
private theorem exists_467 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 467 = a + b := by
  refine ⟨21, 446,
    ⟨64, by norm_num, by norm_num, by decide⟩,
    ⟨1340, by norm_num, by norm_num, by decide⟩,
    by decide, Or.inr (by decide), by decide⟩
private theorem exists_468 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 468 = a + b := by
  refine ⟨0, 468,
    ⟨2, by norm_num, by norm_num, by decide⟩,
    ⟨1406, by norm_num, by norm_num, by decide⟩,
    by decide, Or.inl (by decide), by decide⟩
private theorem exists_469 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 469 = a + b := by
  refine ⟨1, 468,
    ⟨4, by norm_num, by norm_num, by decide⟩,
    ⟨1406, by norm_num, by norm_num, by decide⟩,
    by decide, Or.inr (by decide), by decide⟩
private theorem exists_470 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 470 = a + b := by
  refine ⟨0, 470,
    ⟨2, by norm_num, by norm_num, by decide⟩,
    ⟨1410, by norm_num, by norm_num, by decide⟩,
    by decide, Or.inl (by decide), by decide⟩

private theorem exists_of_range (n : ℕ) (hn : 450 < n) (hN : n ≤ 470) :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b := by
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
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b

def H2 : Prop :=
  ∀ n : ℕ, 470 < n → 0 < n →
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b

theorem H1_holds : H1 := by
  intro n hn hN _hpos
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a257317_R1_H2_R1.H2 := by
  intro h1 h2 n hgt hpos
  by_cases hle : n ≤ 470
  · exact h1 n hgt hle hpos
  · exact h2 n (Nat.lt_of_not_ge hle) hpos

end OMA.R_oeis_a257317_R1_H2_R1_H2_R1
