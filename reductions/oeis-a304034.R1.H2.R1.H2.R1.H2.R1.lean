import OMAReductions.R_oeis_a304034_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 471 ≤ n ≤ 620 satisfies oeis-a304034.
  The leftover is every n > 620.
-/

namespace OMA.R_oeis_a304034_R1_H2_R1_H2_R1_H2_R1

private theorem exists_471 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 471 % 2) * 3 ^ m) ∧ 471 = p + 2 ^ k + (1 + 471 % 2) * 3 ^ m :=
  ⟨461, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 471 % 2) * 3 ^ 1 = 2 * 5 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_472 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 472 % 2) * 3 ^ m) ∧ 472 = p + 2 ^ k + (1 + 472 % 2) * 3 ^ m :=
  ⟨467, 1, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 472 % 2) * 3 ^ 1 = 5 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_473 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 473 % 2) * 3 ^ m) ∧ 473 = p + 2 ^ k + (1 + 473 % 2) * 3 ^ m :=
  ⟨463, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 473 % 2) * 3 ^ 1 = 2 * 5 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_474 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 474 % 2) * 3 ^ m) ∧ 474 = p + 2 ^ k + (1 + 474 % 2) * 3 ^ m :=
  ⟨463, 1, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 474 % 2) * 3 ^ 2 = 11 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_475 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 475 % 2) * 3 ^ m) ∧ 475 = p + 2 ^ k + (1 + 475 % 2) * 3 ^ m :=
  ⟨461, 3, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 3 + (1 + 475 % 2) * 3 ^ 1 = 2 * 7 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_476 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 476 % 2) * 3 ^ m) ∧ 476 = p + 2 ^ k + (1 + 476 % 2) * 3 ^ m :=
  ⟨463, 2, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 476 % 2) * 3 ^ 2 = 13 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_477 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 477 % 2) * 3 ^ m) ∧ 477 = p + 2 ^ k + (1 + 477 % 2) * 3 ^ m :=
  ⟨467, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 477 % 2) * 3 ^ 1 = 2 * 5 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_478 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 478 % 2) * 3 ^ m) ∧ 478 = p + 2 ^ k + (1 + 478 % 2) * 3 ^ m :=
  ⟨467, 1, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 478 % 2) * 3 ^ 2 = 11 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_479 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 479 % 2) * 3 ^ m) ∧ 479 = p + 2 ^ k + (1 + 479 % 2) * 3 ^ m :=
  ⟨457, 2, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 479 % 2) * 3 ^ 2 = 2 * 11 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_480 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 480 % 2) * 3 ^ m) ∧ 480 = p + 2 ^ k + (1 + 480 % 2) * 3 ^ m :=
  ⟨397, 1, 4, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 480 % 2) * 3 ^ 4 = 83 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_481 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 481 % 2) * 3 ^ m) ∧ 481 = p + 2 ^ k + (1 + 481 % 2) * 3 ^ m :=
  ⟨467, 3, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 3 + (1 + 481 % 2) * 3 ^ 1 = 2 * 7 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_482 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 482 % 2) * 3 ^ m) ∧ 482 = p + 2 ^ k + (1 + 482 % 2) * 3 ^ m :=
  ⟨463, 4, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 4 + (1 + 482 % 2) * 3 ^ 1 = 19 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_483 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 483 % 2) * 3 ^ m) ∧ 483 = p + 2 ^ k + (1 + 483 % 2) * 3 ^ m :=
  ⟨461, 2, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 483 % 2) * 3 ^ 2 = 2 * 11 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_484 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 484 % 2) * 3 ^ m) ∧ 484 = p + 2 ^ k + (1 + 484 % 2) * 3 ^ m :=
  ⟨479, 1, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 484 % 2) * 3 ^ 1 = 5 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_485 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 485 % 2) * 3 ^ m) ∧ 485 = p + 2 ^ k + (1 + 485 % 2) * 3 ^ m :=
  ⟨463, 2, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 485 % 2) * 3 ^ 2 = 2 * 11 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_486 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 486 % 2) * 3 ^ m) ∧ 486 = p + 2 ^ k + (1 + 486 % 2) * 3 ^ m :=
  ⟨457, 1, 3, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 486 % 2) * 3 ^ 3 = 29 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_487 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 487 % 2) * 3 ^ m) ∧ 487 = p + 2 ^ k + (1 + 487 % 2) * 3 ^ m :=
  ⟨461, 3, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 3 + (1 + 487 % 2) * 3 ^ 2 = 2 * 13 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_488 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 488 % 2) * 3 ^ m) ∧ 488 = p + 2 ^ k + (1 + 488 % 2) * 3 ^ m :=
  ⟨457, 2, 3, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 488 % 2) * 3 ^ 3 = 31 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_489 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 489 % 2) * 3 ^ m) ∧ 489 = p + 2 ^ k + (1 + 489 % 2) * 3 ^ m :=
  ⟨479, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 489 % 2) * 3 ^ 1 = 2 * 5 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_490 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 490 % 2) * 3 ^ m) ∧ 490 = p + 2 ^ k + (1 + 490 % 2) * 3 ^ m :=
  ⟨479, 1, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 490 % 2) * 3 ^ 2 = 11 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_491 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 491 % 2) * 3 ^ m) ∧ 491 = p + 2 ^ k + (1 + 491 % 2) * 3 ^ m :=
  ⟨433, 2, 3, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 491 % 2) * 3 ^ 3 = 2 * 29 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_492 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 492 % 2) * 3 ^ m) ∧ 492 = p + 2 ^ k + (1 + 492 % 2) * 3 ^ m :=
  ⟨487, 1, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 492 % 2) * 3 ^ 1 = 5 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_493 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 493 % 2) * 3 ^ m) ∧ 493 = p + 2 ^ k + (1 + 493 % 2) * 3 ^ m :=
  ⟨479, 3, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 3 + (1 + 493 % 2) * 3 ^ 1 = 2 * 7 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_494 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 494 % 2) * 3 ^ m) ∧ 494 = p + 2 ^ k + (1 + 494 % 2) * 3 ^ m :=
  ⟨487, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 494 % 2) * 3 ^ 1 = 7 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_495 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 495 % 2) * 3 ^ m) ∧ 495 = p + 2 ^ k + (1 + 495 % 2) * 3 ^ m :=
  ⟨433, 3, 3, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 3 + (1 + 495 % 2) * 3 ^ 3 = 2 * 31 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_496 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 496 % 2) * 3 ^ m) ∧ 496 = p + 2 ^ k + (1 + 496 % 2) * 3 ^ m :=
  ⟨491, 1, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 496 % 2) * 3 ^ 1 = 5 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_497 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 497 % 2) * 3 ^ m) ∧ 497 = p + 2 ^ k + (1 + 497 % 2) * 3 ^ m :=
  ⟨487, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 497 % 2) * 3 ^ 1 = 2 * 5 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_498 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 498 % 2) * 3 ^ m) ∧ 498 = p + 2 ^ k + (1 + 498 % 2) * 3 ^ m :=
  ⟨487, 1, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 498 % 2) * 3 ^ 2 = 11 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_499 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 499 % 2) * 3 ^ m) ∧ 499 = p + 2 ^ k + (1 + 499 % 2) * 3 ^ m :=
  ⟨461, 5, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 5 + (1 + 499 % 2) * 3 ^ 1 = 2 * 19 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_500 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 500 % 2) * 3 ^ m) ∧ 500 = p + 2 ^ k + (1 + 500 % 2) * 3 ^ m :=
  ⟨487, 2, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 500 % 2) * 3 ^ 2 = 13 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_501 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 501 % 2) * 3 ^ m) ∧ 501 = p + 2 ^ k + (1 + 501 % 2) * 3 ^ m :=
  ⟨491, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 501 % 2) * 3 ^ 1 = 2 * 5 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_502 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 502 % 2) * 3 ^ m) ∧ 502 = p + 2 ^ k + (1 + 502 % 2) * 3 ^ m :=
  ⟨491, 1, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 502 % 2) * 3 ^ 2 = 11 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_503 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 503 % 2) * 3 ^ m) ∧ 503 = p + 2 ^ k + (1 + 503 % 2) * 3 ^ m :=
  ⟨337, 2, 4, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 503 % 2) * 3 ^ 4 = 2 * 83 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_504 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 504 % 2) * 3 ^ m) ∧ 504 = p + 2 ^ k + (1 + 504 % 2) * 3 ^ m :=
  ⟨499, 1, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 504 % 2) * 3 ^ 1 = 5 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_505 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 505 % 2) * 3 ^ m) ∧ 505 = p + 2 ^ k + (1 + 505 % 2) * 3 ^ m :=
  ⟨491, 3, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 3 + (1 + 505 % 2) * 3 ^ 1 = 2 * 7 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_506 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 506 % 2) * 3 ^ m) ∧ 506 = p + 2 ^ k + (1 + 506 % 2) * 3 ^ m :=
  ⟨499, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 506 % 2) * 3 ^ 1 = 7 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_507 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 507 % 2) * 3 ^ m) ∧ 507 = p + 2 ^ k + (1 + 507 % 2) * 3 ^ m :=
  ⟨449, 2, 3, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 507 % 2) * 3 ^ 3 = 2 * 29 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_508 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 508 % 2) * 3 ^ m) ∧ 508 = p + 2 ^ k + (1 + 508 % 2) * 3 ^ m :=
  ⟨503, 1, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 508 % 2) * 3 ^ 1 = 5 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_509 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 509 % 2) * 3 ^ m) ∧ 509 = p + 2 ^ k + (1 + 509 % 2) * 3 ^ m :=
  ⟨499, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 509 % 2) * 3 ^ 1 = 2 * 5 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_510 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 510 % 2) * 3 ^ m) ∧ 510 = p + 2 ^ k + (1 + 510 % 2) * 3 ^ m :=
  ⟨499, 1, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 510 % 2) * 3 ^ 2 = 11 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_511 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 511 % 2) * 3 ^ m) ∧ 511 = p + 2 ^ k + (1 + 511 % 2) * 3 ^ m :=
  ⟨449, 3, 3, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 3 + (1 + 511 % 2) * 3 ^ 3 = 2 * 31 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_512 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 512 % 2) * 3 ^ m) ∧ 512 = p + 2 ^ k + (1 + 512 % 2) * 3 ^ m :=
  ⟨499, 2, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 512 % 2) * 3 ^ 2 = 13 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_513 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 513 % 2) * 3 ^ m) ∧ 513 = p + 2 ^ k + (1 + 513 % 2) * 3 ^ m :=
  ⟨503, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 513 % 2) * 3 ^ 1 = 2 * 5 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_514 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 514 % 2) * 3 ^ m) ∧ 514 = p + 2 ^ k + (1 + 514 % 2) * 3 ^ m :=
  ⟨509, 1, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 514 % 2) * 3 ^ 1 = 5 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_515 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 515 % 2) * 3 ^ m) ∧ 515 = p + 2 ^ k + (1 + 515 % 2) * 3 ^ m :=
  ⟨457, 2, 3, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 515 % 2) * 3 ^ 3 = 2 * 29 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_516 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 516 % 2) * 3 ^ m) ∧ 516 = p + 2 ^ k + (1 + 516 % 2) * 3 ^ m :=
  ⟨487, 1, 3, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 516 % 2) * 3 ^ 3 = 29 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_517 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 517 % 2) * 3 ^ m) ∧ 517 = p + 2 ^ k + (1 + 517 % 2) * 3 ^ m :=
  ⟨503, 3, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 3 + (1 + 517 % 2) * 3 ^ 1 = 2 * 7 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_518 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 518 % 2) * 3 ^ m) ∧ 518 = p + 2 ^ k + (1 + 518 % 2) * 3 ^ m :=
  ⟨487, 2, 3, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 518 % 2) * 3 ^ 3 = 31 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_519 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 519 % 2) * 3 ^ m) ∧ 519 = p + 2 ^ k + (1 + 519 % 2) * 3 ^ m :=
  ⟨509, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 519 % 2) * 3 ^ 1 = 2 * 5 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_520 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 520 % 2) * 3 ^ m) ∧ 520 = p + 2 ^ k + (1 + 520 % 2) * 3 ^ m :=
  ⟨509, 1, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 520 % 2) * 3 ^ 2 = 11 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_521 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 521 % 2) * 3 ^ m) ∧ 521 = p + 2 ^ k + (1 + 521 % 2) * 3 ^ m :=
  ⟨499, 2, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 521 % 2) * 3 ^ 2 = 2 * 11 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_522 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 522 % 2) * 3 ^ m) ∧ 522 = p + 2 ^ k + (1 + 522 % 2) * 3 ^ m :=
  ⟨439, 1, 4, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 522 % 2) * 3 ^ 4 = 83 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_523 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 523 % 2) * 3 ^ m) ∧ 523 = p + 2 ^ k + (1 + 523 % 2) * 3 ^ m :=
  ⟨509, 3, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 3 + (1 + 523 % 2) * 3 ^ 1 = 2 * 7 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_524 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 524 % 2) * 3 ^ m) ∧ 524 = p + 2 ^ k + (1 + 524 % 2) * 3 ^ m :=
  ⟨457, 6, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 6 + (1 + 524 % 2) * 3 ^ 1 = 67 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_525 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 525 % 2) * 3 ^ m) ∧ 525 = p + 2 ^ k + (1 + 525 % 2) * 3 ^ m :=
  ⟨503, 2, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 525 % 2) * 3 ^ 2 = 2 * 11 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_526 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 526 % 2) * 3 ^ m) ∧ 526 = p + 2 ^ k + (1 + 526 % 2) * 3 ^ m :=
  ⟨521, 1, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 526 % 2) * 3 ^ 1 = 5 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_527 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 527 % 2) * 3 ^ m) ∧ 527 = p + 2 ^ k + (1 + 527 % 2) * 3 ^ m :=
  ⟨349, 4, 4, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 4 + (1 + 527 % 2) * 3 ^ 4 = 2 * 89 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_528 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 528 % 2) * 3 ^ m) ∧ 528 = p + 2 ^ k + (1 + 528 % 2) * 3 ^ m :=
  ⟨523, 1, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 528 % 2) * 3 ^ 1 = 5 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_529 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 529 % 2) * 3 ^ m) ∧ 529 = p + 2 ^ k + (1 + 529 % 2) * 3 ^ m :=
  ⟨503, 3, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 3 + (1 + 529 % 2) * 3 ^ 2 = 2 * 13 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_530 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 530 % 2) * 3 ^ m) ∧ 530 = p + 2 ^ k + (1 + 530 % 2) * 3 ^ m :=
  ⟨523, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 530 % 2) * 3 ^ 1 = 7 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_531 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 531 % 2) * 3 ^ m) ∧ 531 = p + 2 ^ k + (1 + 531 % 2) * 3 ^ m :=
  ⟨521, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 531 % 2) * 3 ^ 1 = 2 * 5 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_532 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 532 % 2) * 3 ^ m) ∧ 532 = p + 2 ^ k + (1 + 532 % 2) * 3 ^ m :=
  ⟨521, 1, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 532 % 2) * 3 ^ 2 = 11 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_533 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 533 % 2) * 3 ^ m) ∧ 533 = p + 2 ^ k + (1 + 533 % 2) * 3 ^ m :=
  ⟨523, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 533 % 2) * 3 ^ 1 = 2 * 5 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_534 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 534 % 2) * 3 ^ m) ∧ 534 = p + 2 ^ k + (1 + 534 % 2) * 3 ^ m :=
  ⟨523, 1, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 534 % 2) * 3 ^ 2 = 11 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_535 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 535 % 2) * 3 ^ m) ∧ 535 = p + 2 ^ k + (1 + 535 % 2) * 3 ^ m :=
  ⟨521, 3, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 3 + (1 + 535 % 2) * 3 ^ 1 = 2 * 7 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_536 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 536 % 2) * 3 ^ m) ∧ 536 = p + 2 ^ k + (1 + 536 % 2) * 3 ^ m :=
  ⟨523, 2, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 536 % 2) * 3 ^ 2 = 13 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_537 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 537 % 2) * 3 ^ m) ∧ 537 = p + 2 ^ k + (1 + 537 % 2) * 3 ^ m :=
  ⟨479, 2, 3, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 537 % 2) * 3 ^ 3 = 2 * 29 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_538 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 538 % 2) * 3 ^ m) ∧ 538 = p + 2 ^ k + (1 + 538 % 2) * 3 ^ m :=
  ⟨509, 1, 3, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 538 % 2) * 3 ^ 3 = 29 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_539 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 539 % 2) * 3 ^ m) ∧ 539 = p + 2 ^ k + (1 + 539 % 2) * 3 ^ m :=
  ⟨373, 2, 4, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 539 % 2) * 3 ^ 4 = 2 * 83 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_540 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 540 % 2) * 3 ^ m) ∧ 540 = p + 2 ^ k + (1 + 540 % 2) * 3 ^ m :=
  ⟨457, 1, 4, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 540 % 2) * 3 ^ 4 = 83 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_541 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 541 % 2) * 3 ^ m) ∧ 541 = p + 2 ^ k + (1 + 541 % 2) * 3 ^ m :=
  ⟨479, 3, 3, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 3 + (1 + 541 % 2) * 3 ^ 3 = 2 * 31 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_542 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 542 % 2) * 3 ^ m) ∧ 542 = p + 2 ^ k + (1 + 542 % 2) * 3 ^ m :=
  ⟨523, 4, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 4 + (1 + 542 % 2) * 3 ^ 1 = 19 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_543 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 543 % 2) * 3 ^ m) ∧ 543 = p + 2 ^ k + (1 + 543 % 2) * 3 ^ m :=
  ⟨521, 2, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 543 % 2) * 3 ^ 2 = 2 * 11 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_544 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 544 % 2) * 3 ^ m) ∧ 544 = p + 2 ^ k + (1 + 544 % 2) * 3 ^ m :=
  ⟨461, 1, 4, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 544 % 2) * 3 ^ 4 = 83 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_545 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 545 % 2) * 3 ^ m) ∧ 545 = p + 2 ^ k + (1 + 545 % 2) * 3 ^ m :=
  ⟨523, 2, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 545 % 2) * 3 ^ 2 = 2 * 11 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_546 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 546 % 2) * 3 ^ m) ∧ 546 = p + 2 ^ k + (1 + 546 % 2) * 3 ^ m :=
  ⟨541, 1, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 546 % 2) * 3 ^ 1 = 5 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_547 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 547 % 2) * 3 ^ m) ∧ 547 = p + 2 ^ k + (1 + 547 % 2) * 3 ^ m :=
  ⟨521, 3, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 3 + (1 + 547 % 2) * 3 ^ 2 = 2 * 13 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_548 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 548 % 2) * 3 ^ m) ∧ 548 = p + 2 ^ k + (1 + 548 % 2) * 3 ^ m :=
  ⟨541, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 548 % 2) * 3 ^ 1 = 7 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_549 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 549 % 2) * 3 ^ m) ∧ 549 = p + 2 ^ k + (1 + 549 % 2) * 3 ^ m :=
  ⟨491, 2, 3, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 549 % 2) * 3 ^ 3 = 2 * 29 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_550 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 550 % 2) * 3 ^ m) ∧ 550 = p + 2 ^ k + (1 + 550 % 2) * 3 ^ m :=
  ⟨521, 1, 3, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 550 % 2) * 3 ^ 3 = 29 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_551 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 551 % 2) * 3 ^ m) ∧ 551 = p + 2 ^ k + (1 + 551 % 2) * 3 ^ m :=
  ⟨541, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 551 % 2) * 3 ^ 1 = 2 * 5 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_552 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 552 % 2) * 3 ^ m) ∧ 552 = p + 2 ^ k + (1 + 552 % 2) * 3 ^ m :=
  ⟨547, 1, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 552 % 2) * 3 ^ 1 = 5 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_553 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 553 % 2) * 3 ^ m) ∧ 553 = p + 2 ^ k + (1 + 553 % 2) * 3 ^ m :=
  ⟨491, 3, 3, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 3 + (1 + 553 % 2) * 3 ^ 3 = 2 * 31 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_554 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 554 % 2) * 3 ^ m) ∧ 554 = p + 2 ^ k + (1 + 554 % 2) * 3 ^ m :=
  ⟨547, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 554 % 2) * 3 ^ 1 = 7 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_555 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 555 % 2) * 3 ^ m) ∧ 555 = p + 2 ^ k + (1 + 555 % 2) * 3 ^ m :=
  ⟨389, 2, 4, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 555 % 2) * 3 ^ 4 = 2 * 83 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_556 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 556 % 2) * 3 ^ m) ∧ 556 = p + 2 ^ k + (1 + 556 % 2) * 3 ^ m :=
  ⟨467, 3, 4, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 3 + (1 + 556 % 2) * 3 ^ 4 = 89 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_557 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 557 % 2) * 3 ^ m) ∧ 557 = p + 2 ^ k + (1 + 557 % 2) * 3 ^ m :=
  ⟨547, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 557 % 2) * 3 ^ 1 = 2 * 5 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_558 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 558 % 2) * 3 ^ m) ∧ 558 = p + 2 ^ k + (1 + 558 % 2) * 3 ^ m :=
  ⟨547, 1, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 558 % 2) * 3 ^ 2 = 11 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_559 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 559 % 2) * 3 ^ m) ∧ 559 = p + 2 ^ k + (1 + 559 % 2) * 3 ^ m :=
  ⟨521, 5, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 5 + (1 + 559 % 2) * 3 ^ 1 = 2 * 19 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_560 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 560 % 2) * 3 ^ m) ∧ 560 = p + 2 ^ k + (1 + 560 % 2) * 3 ^ m :=
  ⟨547, 2, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 560 % 2) * 3 ^ 2 = 13 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_561 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 561 % 2) * 3 ^ m) ∧ 561 = p + 2 ^ k + (1 + 561 % 2) * 3 ^ m :=
  ⟨503, 2, 3, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 561 % 2) * 3 ^ 3 = 2 * 29 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_562 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 562 % 2) * 3 ^ m) ∧ 562 = p + 2 ^ k + (1 + 562 % 2) * 3 ^ m :=
  ⟨557, 1, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 562 % 2) * 3 ^ 1 = 5 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_563 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 563 % 2) * 3 ^ m) ∧ 563 = p + 2 ^ k + (1 + 563 % 2) * 3 ^ m :=
  ⟨541, 2, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 563 % 2) * 3 ^ 2 = 2 * 11 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_564 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 564 % 2) * 3 ^ m) ∧ 564 = p + 2 ^ k + (1 + 564 % 2) * 3 ^ m :=
  ⟨557, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 564 % 2) * 3 ^ 1 = 7 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_565 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 565 % 2) * 3 ^ m) ∧ 565 = p + 2 ^ k + (1 + 565 % 2) * 3 ^ m :=
  ⟨503, 3, 3, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 3 + (1 + 565 % 2) * 3 ^ 3 = 2 * 31 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_566 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 566 % 2) * 3 ^ m) ∧ 566 = p + 2 ^ k + (1 + 566 % 2) * 3 ^ m :=
  ⟨547, 4, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 4 + (1 + 566 % 2) * 3 ^ 1 = 19 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_567 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 567 % 2) * 3 ^ m) ∧ 567 = p + 2 ^ k + (1 + 567 % 2) * 3 ^ m :=
  ⟨557, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 567 % 2) * 3 ^ 1 = 2 * 5 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_568 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 568 % 2) * 3 ^ m) ∧ 568 = p + 2 ^ k + (1 + 568 % 2) * 3 ^ m :=
  ⟨563, 1, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 568 % 2) * 3 ^ 1 = 5 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_569 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 569 % 2) * 3 ^ m) ∧ 569 = p + 2 ^ k + (1 + 569 % 2) * 3 ^ m :=
  ⟨547, 2, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 569 % 2) * 3 ^ 2 = 2 * 11 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_570 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 570 % 2) * 3 ^ m) ∧ 570 = p + 2 ^ k + (1 + 570 % 2) * 3 ^ m :=
  ⟨541, 1, 3, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 570 % 2) * 3 ^ 3 = 29 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_571 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 571 % 2) * 3 ^ m) ∧ 571 = p + 2 ^ k + (1 + 571 % 2) * 3 ^ m :=
  ⟨557, 3, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 3 + (1 + 571 % 2) * 3 ^ 1 = 2 * 7 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_572 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 572 % 2) * 3 ^ m) ∧ 572 = p + 2 ^ k + (1 + 572 % 2) * 3 ^ m :=
  ⟨541, 2, 3, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 572 % 2) * 3 ^ 3 = 31 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_573 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 573 % 2) * 3 ^ m) ∧ 573 = p + 2 ^ k + (1 + 573 % 2) * 3 ^ m :=
  ⟨563, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 573 % 2) * 3 ^ 1 = 2 * 5 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_574 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 574 % 2) * 3 ^ m) ∧ 574 = p + 2 ^ k + (1 + 574 % 2) * 3 ^ m :=
  ⟨569, 1, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 574 % 2) * 3 ^ 1 = 5 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_575 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 575 % 2) * 3 ^ m) ∧ 575 = p + 2 ^ k + (1 + 575 % 2) * 3 ^ m :=
  ⟨409, 2, 4, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 575 % 2) * 3 ^ 4 = 2 * 83 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_576 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 576 % 2) * 3 ^ m) ∧ 576 = p + 2 ^ k + (1 + 576 % 2) * 3 ^ m :=
  ⟨571, 1, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 576 % 2) * 3 ^ 1 = 5 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_577 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 577 % 2) * 3 ^ m) ∧ 577 = p + 2 ^ k + (1 + 577 % 2) * 3 ^ m :=
  ⟨563, 3, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 3 + (1 + 577 % 2) * 3 ^ 1 = 2 * 7 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_578 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 578 % 2) * 3 ^ m) ∧ 578 = p + 2 ^ k + (1 + 578 % 2) * 3 ^ m :=
  ⟨571, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 578 % 2) * 3 ^ 1 = 7 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_579 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 579 % 2) * 3 ^ m) ∧ 579 = p + 2 ^ k + (1 + 579 % 2) * 3 ^ m :=
  ⟨569, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 579 % 2) * 3 ^ 1 = 2 * 5 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_580 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 580 % 2) * 3 ^ m) ∧ 580 = p + 2 ^ k + (1 + 580 % 2) * 3 ^ m :=
  ⟨569, 1, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 580 % 2) * 3 ^ 2 = 11 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_581 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 581 % 2) * 3 ^ m) ∧ 581 = p + 2 ^ k + (1 + 581 % 2) * 3 ^ m :=
  ⟨571, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 581 % 2) * 3 ^ 1 = 2 * 5 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_582 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 582 % 2) * 3 ^ m) ∧ 582 = p + 2 ^ k + (1 + 582 % 2) * 3 ^ m :=
  ⟨577, 1, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 582 % 2) * 3 ^ 1 = 5 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_583 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 583 % 2) * 3 ^ m) ∧ 583 = p + 2 ^ k + (1 + 583 % 2) * 3 ^ m :=
  ⟨569, 3, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 3 + (1 + 583 % 2) * 3 ^ 1 = 2 * 7 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_584 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 584 % 2) * 3 ^ m) ∧ 584 = p + 2 ^ k + (1 + 584 % 2) * 3 ^ m :=
  ⟨577, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 584 % 2) * 3 ^ 1 = 7 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_585 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 585 % 2) * 3 ^ m) ∧ 585 = p + 2 ^ k + (1 + 585 % 2) * 3 ^ m :=
  ⟨563, 2, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 585 % 2) * 3 ^ 2 = 2 * 11 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_586 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 586 % 2) * 3 ^ m) ∧ 586 = p + 2 ^ k + (1 + 586 % 2) * 3 ^ m :=
  ⟨557, 1, 3, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 586 % 2) * 3 ^ 3 = 29 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_587 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 587 % 2) * 3 ^ m) ∧ 587 = p + 2 ^ k + (1 + 587 % 2) * 3 ^ m :=
  ⟨577, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 587 % 2) * 3 ^ 1 = 2 * 5 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_588 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 588 % 2) * 3 ^ m) ∧ 588 = p + 2 ^ k + (1 + 588 % 2) * 3 ^ m :=
  ⟨577, 1, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 588 % 2) * 3 ^ 2 = 11 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_589 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 589 % 2) * 3 ^ m) ∧ 589 = p + 2 ^ k + (1 + 589 % 2) * 3 ^ m :=
  ⟨563, 3, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 3 + (1 + 589 % 2) * 3 ^ 2 = 2 * 13 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_590 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 590 % 2) * 3 ^ m) ∧ 590 = p + 2 ^ k + (1 + 590 % 2) * 3 ^ m :=
  ⟨577, 2, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 590 % 2) * 3 ^ 2 = 13 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_591 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 591 % 2) * 3 ^ m) ∧ 591 = p + 2 ^ k + (1 + 591 % 2) * 3 ^ m :=
  ⟨569, 2, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 591 % 2) * 3 ^ 2 = 2 * 11 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_592 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 592 % 2) * 3 ^ m) ∧ 592 = p + 2 ^ k + (1 + 592 % 2) * 3 ^ m :=
  ⟨587, 1, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 592 % 2) * 3 ^ 1 = 5 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_593 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 593 % 2) * 3 ^ m) ∧ 593 = p + 2 ^ k + (1 + 593 % 2) * 3 ^ m :=
  ⟨571, 2, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 593 % 2) * 3 ^ 2 = 2 * 11 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_594 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 594 % 2) * 3 ^ m) ∧ 594 = p + 2 ^ k + (1 + 594 % 2) * 3 ^ m :=
  ⟨587, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 594 % 2) * 3 ^ 1 = 7 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_595 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 595 % 2) * 3 ^ m) ∧ 595 = p + 2 ^ k + (1 + 595 % 2) * 3 ^ m :=
  ⟨569, 3, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 3 + (1 + 595 % 2) * 3 ^ 2 = 2 * 13 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_596 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 596 % 2) * 3 ^ m) ∧ 596 = p + 2 ^ k + (1 + 596 % 2) * 3 ^ m :=
  ⟨577, 4, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 4 + (1 + 596 % 2) * 3 ^ 1 = 19 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_597 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 597 % 2) * 3 ^ m) ∧ 597 = p + 2 ^ k + (1 + 597 % 2) * 3 ^ m :=
  ⟨587, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 597 % 2) * 3 ^ 1 = 2 * 5 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_598 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 598 % 2) * 3 ^ m) ∧ 598 = p + 2 ^ k + (1 + 598 % 2) * 3 ^ m :=
  ⟨593, 1, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 598 % 2) * 3 ^ 1 = 5 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_599 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 599 % 2) * 3 ^ m) ∧ 599 = p + 2 ^ k + (1 + 599 % 2) * 3 ^ m :=
  ⟨577, 2, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 599 % 2) * 3 ^ 2 = 2 * 11 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_600 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 600 % 2) * 3 ^ m) ∧ 600 = p + 2 ^ k + (1 + 600 % 2) * 3 ^ m :=
  ⟨571, 1, 3, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 600 % 2) * 3 ^ 3 = 29 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_601 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 601 % 2) * 3 ^ m) ∧ 601 = p + 2 ^ k + (1 + 601 % 2) * 3 ^ m :=
  ⟨587, 3, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 3 + (1 + 601 % 2) * 3 ^ 1 = 2 * 7 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_602 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 602 % 2) * 3 ^ m) ∧ 602 = p + 2 ^ k + (1 + 602 % 2) * 3 ^ m :=
  ⟨571, 2, 3, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 602 % 2) * 3 ^ 3 = 31 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_603 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 603 % 2) * 3 ^ m) ∧ 603 = p + 2 ^ k + (1 + 603 % 2) * 3 ^ m :=
  ⟨593, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 603 % 2) * 3 ^ 1 = 2 * 5 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_604 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 604 % 2) * 3 ^ m) ∧ 604 = p + 2 ^ k + (1 + 604 % 2) * 3 ^ m :=
  ⟨599, 1, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 604 % 2) * 3 ^ 1 = 5 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_605 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 605 % 2) * 3 ^ m) ∧ 605 = p + 2 ^ k + (1 + 605 % 2) * 3 ^ m :=
  ⟨547, 2, 3, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 605 % 2) * 3 ^ 3 = 2 * 29 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_606 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 606 % 2) * 3 ^ m) ∧ 606 = p + 2 ^ k + (1 + 606 % 2) * 3 ^ m :=
  ⟨601, 1, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 606 % 2) * 3 ^ 1 = 5 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_607 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 607 % 2) * 3 ^ m) ∧ 607 = p + 2 ^ k + (1 + 607 % 2) * 3 ^ m :=
  ⟨593, 3, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 3 + (1 + 607 % 2) * 3 ^ 1 = 2 * 7 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_608 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 608 % 2) * 3 ^ m) ∧ 608 = p + 2 ^ k + (1 + 608 % 2) * 3 ^ m :=
  ⟨601, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 608 % 2) * 3 ^ 1 = 7 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_609 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 609 % 2) * 3 ^ m) ∧ 609 = p + 2 ^ k + (1 + 609 % 2) * 3 ^ m :=
  ⟨599, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 609 % 2) * 3 ^ 1 = 2 * 5 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_610 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 610 % 2) * 3 ^ m) ∧ 610 = p + 2 ^ k + (1 + 610 % 2) * 3 ^ m :=
  ⟨599, 1, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 610 % 2) * 3 ^ 2 = 11 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_611 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 611 % 2) * 3 ^ m) ∧ 611 = p + 2 ^ k + (1 + 611 % 2) * 3 ^ m :=
  ⟨601, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 611 % 2) * 3 ^ 1 = 2 * 5 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_612 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 612 % 2) * 3 ^ m) ∧ 612 = p + 2 ^ k + (1 + 612 % 2) * 3 ^ m :=
  ⟨607, 1, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 612 % 2) * 3 ^ 1 = 5 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_613 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 613 % 2) * 3 ^ m) ∧ 613 = p + 2 ^ k + (1 + 613 % 2) * 3 ^ m :=
  ⟨599, 3, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 3 + (1 + 613 % 2) * 3 ^ 1 = 2 * 7 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_614 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 614 % 2) * 3 ^ m) ∧ 614 = p + 2 ^ k + (1 + 614 % 2) * 3 ^ m :=
  ⟨607, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 614 % 2) * 3 ^ 1 = 7 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_615 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 615 % 2) * 3 ^ m) ∧ 615 = p + 2 ^ k + (1 + 615 % 2) * 3 ^ m :=
  ⟨593, 2, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 615 % 2) * 3 ^ 2 = 2 * 11 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_616 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 616 % 2) * 3 ^ m) ∧ 616 = p + 2 ^ k + (1 + 616 % 2) * 3 ^ m :=
  ⟨587, 1, 3, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 616 % 2) * 3 ^ 3 = 29 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_617 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 617 % 2) * 3 ^ m) ∧ 617 = p + 2 ^ k + (1 + 617 % 2) * 3 ^ m :=
  ⟨607, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 617 % 2) * 3 ^ 1 = 2 * 5 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_618 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 618 % 2) * 3 ^ m) ∧ 618 = p + 2 ^ k + (1 + 618 % 2) * 3 ^ m :=
  ⟨613, 1, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 1 + (1 + 618 % 2) * 3 ^ 1 = 5 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_619 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 619 % 2) * 3 ^ m) ∧ 619 = p + 2 ^ k + (1 + 619 % 2) * 3 ^ m :=
  ⟨593, 3, 2, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 3 + (1 + 619 % 2) * 3 ^ 2 = 2 * 13 by norm_num]; exact Nat.squarefree_mul_iff.mpr ⟨by decide, Prime.squarefree (Nat.prime_iff.mp (by norm_num)), Prime.squarefree (Nat.prime_iff.mp (by norm_num))⟩, by norm_num⟩
private theorem exists_620 : ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + 620 % 2) * 3 ^ m) ∧ 620 = p + 2 ^ k + (1 + 620 % 2) * 3 ^ m :=
  ⟨613, 2, 1, by norm_num, by norm_num, by norm_num, by rw [show 2 ^ 2 + (1 + 620 % 2) * 3 ^ 1 = 7 by norm_num]; exact Prime.squarefree (Nat.prime_iff.mp (by norm_num)), by norm_num⟩
private theorem exists_block_471_490 (n : ℕ) (hlo : 471 ≤ n) (hhi : n ≤ 490) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧ n = p + 2 ^ k + (1 + n % 2) * 3 ^ m := by
  interval_cases n
  · exact exists_471
  · exact exists_472
  · exact exists_473
  · exact exists_474
  · exact exists_475
  · exact exists_476
  · exact exists_477
  · exact exists_478
  · exact exists_479
  · exact exists_480
  · exact exists_481
  · exact exists_482
  · exact exists_483
  · exact exists_484
  · exact exists_485
  · exact exists_486
  · exact exists_487
  · exact exists_488
  · exact exists_489
  · exact exists_490
private theorem exists_block_491_510 (n : ℕ) (hlo : 491 ≤ n) (hhi : n ≤ 510) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧ n = p + 2 ^ k + (1 + n % 2) * 3 ^ m := by
  interval_cases n
  · exact exists_491
  · exact exists_492
  · exact exists_493
  · exact exists_494
  · exact exists_495
  · exact exists_496
  · exact exists_497
  · exact exists_498
  · exact exists_499
  · exact exists_500
  · exact exists_501
  · exact exists_502
  · exact exists_503
  · exact exists_504
  · exact exists_505
  · exact exists_506
  · exact exists_507
  · exact exists_508
  · exact exists_509
  · exact exists_510
private theorem exists_block_511_530 (n : ℕ) (hlo : 511 ≤ n) (hhi : n ≤ 530) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧ n = p + 2 ^ k + (1 + n % 2) * 3 ^ m := by
  interval_cases n
  · exact exists_511
  · exact exists_512
  · exact exists_513
  · exact exists_514
  · exact exists_515
  · exact exists_516
  · exact exists_517
  · exact exists_518
  · exact exists_519
  · exact exists_520
  · exact exists_521
  · exact exists_522
  · exact exists_523
  · exact exists_524
  · exact exists_525
  · exact exists_526
  · exact exists_527
  · exact exists_528
  · exact exists_529
  · exact exists_530
private theorem exists_block_531_550 (n : ℕ) (hlo : 531 ≤ n) (hhi : n ≤ 550) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧ n = p + 2 ^ k + (1 + n % 2) * 3 ^ m := by
  interval_cases n
  · exact exists_531
  · exact exists_532
  · exact exists_533
  · exact exists_534
  · exact exists_535
  · exact exists_536
  · exact exists_537
  · exact exists_538
  · exact exists_539
  · exact exists_540
  · exact exists_541
  · exact exists_542
  · exact exists_543
  · exact exists_544
  · exact exists_545
  · exact exists_546
  · exact exists_547
  · exact exists_548
  · exact exists_549
  · exact exists_550
private theorem exists_block_551_570 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 570) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧ n = p + 2 ^ k + (1 + n % 2) * 3 ^ m := by
  interval_cases n
  · exact exists_551
  · exact exists_552
  · exact exists_553
  · exact exists_554
  · exact exists_555
  · exact exists_556
  · exact exists_557
  · exact exists_558
  · exact exists_559
  · exact exists_560
  · exact exists_561
  · exact exists_562
  · exact exists_563
  · exact exists_564
  · exact exists_565
  · exact exists_566
  · exact exists_567
  · exact exists_568
  · exact exists_569
  · exact exists_570
private theorem exists_block_571_590 (n : ℕ) (hlo : 571 ≤ n) (hhi : n ≤ 590) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧ n = p + 2 ^ k + (1 + n % 2) * 3 ^ m := by
  interval_cases n
  · exact exists_571
  · exact exists_572
  · exact exists_573
  · exact exists_574
  · exact exists_575
  · exact exists_576
  · exact exists_577
  · exact exists_578
  · exact exists_579
  · exact exists_580
  · exact exists_581
  · exact exists_582
  · exact exists_583
  · exact exists_584
  · exact exists_585
  · exact exists_586
  · exact exists_587
  · exact exists_588
  · exact exists_589
  · exact exists_590
private theorem exists_block_591_610 (n : ℕ) (hlo : 591 ≤ n) (hhi : n ≤ 610) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧ n = p + 2 ^ k + (1 + n % 2) * 3 ^ m := by
  interval_cases n
  · exact exists_591
  · exact exists_592
  · exact exists_593
  · exact exists_594
  · exact exists_595
  · exact exists_596
  · exact exists_597
  · exact exists_598
  · exact exists_599
  · exact exists_600
  · exact exists_601
  · exact exists_602
  · exact exists_603
  · exact exists_604
  · exact exists_605
  · exact exists_606
  · exact exists_607
  · exact exists_608
  · exact exists_609
  · exact exists_610
private theorem exists_block_611_620 (n : ℕ) (hlo : 611 ≤ n) (hhi : n ≤ 620) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧ n = p + 2 ^ k + (1 + n % 2) * 3 ^ m := by
  interval_cases n
  · exact exists_611
  · exact exists_612
  · exact exists_613
  · exact exists_614
  · exact exists_615
  · exact exists_616
  · exact exists_617
  · exact exists_618
  · exact exists_619
  · exact exists_620

private theorem exists_of_range (n : ℕ) (hn : 470 < n) (hN : n ≤ 620) :
    ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧ n = p + 2 ^ k + (1 + n % 2) * 3 ^ m := by
  rcases Nat.lt_or_ge n 491 with h491 | h491
  · exact exists_block_471_490 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h491)
  rcases Nat.lt_or_ge n 511 with h511 | h511
  · exact exists_block_491_510 n h491 (Nat.lt_succ_iff.mp h511)
  rcases Nat.lt_or_ge n 531 with h531 | h531
  · exact exists_block_511_530 n h511 (Nat.lt_succ_iff.mp h531)
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact exists_block_531_550 n h531 (Nat.lt_succ_iff.mp h551)
  rcases Nat.lt_or_ge n 571 with h571 | h571
  · exact exists_block_551_570 n h551 (Nat.lt_succ_iff.mp h571)
  rcases Nat.lt_or_ge n 591 with h591 | h591
  · exact exists_block_571_590 n h571 (Nat.lt_succ_iff.mp h591)
  rcases Nat.lt_or_ge n 611 with h611 | h611
  · exact exists_block_591_610 n h591 (Nat.lt_succ_iff.mp h611)
  exact exists_block_611_620 n h611 hN

def H1 : Prop :=
  ∀ n : ℕ, 470 < n → n ≤ 620 → ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧ n = p + 2 ^ k + (1 + n % 2) * 3 ^ m

def H2 : Prop :=
  ∀ n : ℕ, 620 < n → 11 < n → ∃ p k m : ℕ, p.Prime ∧ 0 < k ∧ 0 < m ∧ Squarefree (2 ^ k + (1 + n % 2) * 3 ^ m) ∧ n = p + 2 ^ k + (1 + n % 2) * 3 ^ m

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a304034_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h11
  rcases Nat.lt_or_ge 620 n with h | h
  · exact h2 n h h11
  · exact h1 n hn h

end OMA.R_oeis_a304034_R1_H2_R1_H2_R1_H2_R1
