import OMAReductions.R_oeis_a249113_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 471 ≤ n ≤ 620 satisfies oeis-a249113.
  The leftover is every n > 620.
-/

namespace OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1

private theorem exists_471 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (471 + k₁ * (k₁ + 1) / 2).Prime ∧ (471 + k₂ * (k₂ + 1) / 2).Prime ∧ (471 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 16, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (472 + k₁ * (k₁ + 1) / 2).Prime ∧ (472 + k₂ * (k₂ + 1) / 2).Prime ∧ (472 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 13, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (473 + k₁ * (k₁ + 1) / 2).Prime ∧ (473 + k₂ * (k₂ + 1) / 2).Prime ∧ (473 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (474 + k₁ * (k₁ + 1) / 2).Prime ∧ (474 + k₂ * (k₂ + 1) / 2).Prime ∧ (474 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨22, 34, 49, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_475 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (475 + k₁ * (k₁ + 1) / 2).Prime ∧ (475 + k₂ * (k₂ + 1) / 2).Prime ∧ (475 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 11, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (476 + k₁ * (k₁ + 1) / 2).Prime ∧ (476 + k₂ * (k₂ + 1) / 2).Prime ∧ (476 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (477 + k₁ * (k₁ + 1) / 2).Prime ∧ (477 + k₂ * (k₂ + 1) / 2).Prime ∧ (477 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (478 + k₁ * (k₁ + 1) / 2).Prime ∧ (478 + k₂ * (k₂ + 1) / 2).Prime ∧ (478 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (479 + k₁ * (k₁ + 1) / 2).Prime ∧ (479 + k₂ * (k₂ + 1) / 2).Prime ∧ (479 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 15, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (480 + k₁ * (k₁ + 1) / 2).Prime ∧ (480 + k₂ * (k₂ + 1) / 2).Prime ∧ (480 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 22, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (481 + k₁ * (k₁ + 1) / 2).Prime ∧ (481 + k₂ * (k₂ + 1) / 2).Prime ∧ (481 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (482 + k₁ * (k₁ + 1) / 2).Prime ∧ (482 + k₂ * (k₂ + 1) / 2).Prime ∧ (482 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 14, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (483 + k₁ * (k₁ + 1) / 2).Prime ∧ (483 + k₂ * (k₂ + 1) / 2).Prime ∧ (483 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 19, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (484 + k₁ * (k₁ + 1) / 2).Prime ∧ (484 + k₂ * (k₂ + 1) / 2).Prime ∧ (484 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_485 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (485 + k₁ * (k₁ + 1) / 2).Prime ∧ (485 + k₂ * (k₂ + 1) / 2).Prime ∧ (485 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (486 + k₁ * (k₁ + 1) / 2).Prime ∧ (486 + k₂ * (k₂ + 1) / 2).Prime ∧ (486 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_487 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (487 + k₁ * (k₁ + 1) / 2).Prime ∧ (487 + k₂ * (k₂ + 1) / 2).Prime ∧ (487 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 15, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (488 + k₁ * (k₁ + 1) / 2).Prime ∧ (488 + k₂ * (k₂ + 1) / 2).Prime ∧ (488 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (489 + k₁ * (k₁ + 1) / 2).Prime ∧ (489 + k₂ * (k₂ + 1) / 2).Prime ∧ (489 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 52, 55, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (490 + k₁ * (k₁ + 1) / 2).Prime ∧ (490 + k₂ * (k₂ + 1) / 2).Prime ∧ (490 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 17, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (491 + k₁ * (k₁ + 1) / 2).Prime ∧ (491 + k₂ * (k₂ + 1) / 2).Prime ∧ (491 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 12, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (492 + k₁ * (k₁ + 1) / 2).Prime ∧ (492 + k₂ * (k₂ + 1) / 2).Prime ∧ (492 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 34, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_493 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (493 + k₁ * (k₁ + 1) / 2).Prime ∧ (493 + k₂ * (k₂ + 1) / 2).Prime ∧ (493 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (494 + k₁ * (k₁ + 1) / 2).Prime ∧ (494 + k₂ * (k₂ + 1) / 2).Prime ∧ (494 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 14, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (495 + k₁ * (k₁ + 1) / 2).Prime ∧ (495 + k₂ * (k₂ + 1) / 2).Prime ∧ (495 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 16, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (496 + k₁ * (k₁ + 1) / 2).Prime ∧ (496 + k₂ * (k₂ + 1) / 2).Prime ∧ (496 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 9, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_497 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (497 + k₁ * (k₁ + 1) / 2).Prime ∧ (497 + k₂ * (k₂ + 1) / 2).Prime ∧ (497 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (498 + k₁ * (k₁ + 1) / 2).Prime ∧ (498 + k₂ * (k₂ + 1) / 2).Prime ∧ (498 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 22, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (499 + k₁ * (k₁ + 1) / 2).Prime ∧ (499 + k₂ * (k₂ + 1) / 2).Prime ∧ (499 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 12, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (500 + k₁ * (k₁ + 1) / 2).Prime ∧ (500 + k₂ * (k₂ + 1) / 2).Prime ∧ (500 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_501 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (501 + k₁ * (k₁ + 1) / 2).Prime ∧ (501 + k₂ * (k₂ + 1) / 2).Prime ∧ (501 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨19, 28, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (502 + k₁ * (k₁ + 1) / 2).Prime ∧ (502 + k₂ * (k₂ + 1) / 2).Prime ∧ (502 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (503 + k₁ * (k₁ + 1) / 2).Prime ∧ (503 + k₂ * (k₂ + 1) / 2).Prime ∧ (503 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (504 + k₁ * (k₁ + 1) / 2).Prime ∧ (504 + k₂ * (k₂ + 1) / 2).Prime ∧ (504 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨22, 25, 82, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (505 + k₁ * (k₁ + 1) / 2).Prime ∧ (505 + k₂ * (k₂ + 1) / 2).Prime ∧ (505 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (506 + k₁ * (k₁ + 1) / 2).Prime ∧ (506 + k₂ * (k₂ + 1) / 2).Prime ∧ (506 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (507 + k₁ * (k₁ + 1) / 2).Prime ∧ (507 + k₂ * (k₂ + 1) / 2).Prime ∧ (507 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 40, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (508 + k₁ * (k₁ + 1) / 2).Prime ∧ (508 + k₂ * (k₂ + 1) / 2).Prime ∧ (508 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (509 + k₁ * (k₁ + 1) / 2).Prime ∧ (509 + k₂ * (k₂ + 1) / 2).Prime ∧ (509 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 20, 24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (510 + k₁ * (k₁ + 1) / 2).Prime ∧ (510 + k₂ * (k₂ + 1) / 2).Prime ∧ (510 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 37, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (511 + k₁ * (k₁ + 1) / 2).Prime ∧ (511 + k₂ * (k₂ + 1) / 2).Prime ∧ (511 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (512 + k₁ * (k₁ + 1) / 2).Prime ∧ (512 + k₂ * (k₂ + 1) / 2).Prime ∧ (512 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 14, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (513 + k₁ * (k₁ + 1) / 2).Prime ∧ (513 + k₂ * (k₂ + 1) / 2).Prime ∧ (513 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (514 + k₁ * (k₁ + 1) / 2).Prime ∧ (514 + k₂ * (k₂ + 1) / 2).Prime ∧ (514 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 14, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (515 + k₁ * (k₁ + 1) / 2).Prime ∧ (515 + k₂ * (k₂ + 1) / 2).Prime ∧ (515 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 12, 36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (516 + k₁ * (k₁ + 1) / 2).Prime ∧ (516 + k₂ * (k₂ + 1) / 2).Prime ∧ (516 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 13, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (517 + k₁ * (k₁ + 1) / 2).Prime ∧ (517 + k₂ * (k₂ + 1) / 2).Prime ∧ (517 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 16, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (518 + k₁ * (k₁ + 1) / 2).Prime ∧ (518 + k₂ * (k₂ + 1) / 2).Prime ∧ (518 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 9, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (519 + k₁ * (k₁ + 1) / 2).Prime ∧ (519 + k₂ * (k₂ + 1) / 2).Prime ∧ (519 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 19, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (520 + k₁ * (k₁ + 1) / 2).Prime ∧ (520 + k₂ * (k₂ + 1) / 2).Prime ∧ (520 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (521 + k₁ * (k₁ + 1) / 2).Prime ∧ (521 + k₂ * (k₂ + 1) / 2).Prime ∧ (521 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (522 + k₁ * (k₁ + 1) / 2).Prime ∧ (522 + k₂ * (k₂ + 1) / 2).Prime ∧ (522 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (523 + k₁ * (k₁ + 1) / 2).Prime ∧ (523 + k₂ * (k₂ + 1) / 2).Prime ∧ (523 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 15, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (524 + k₁ * (k₁ + 1) / 2).Prime ∧ (524 + k₂ * (k₂ + 1) / 2).Prime ∧ (524 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 17, 42, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (525 + k₁ * (k₁ + 1) / 2).Prime ∧ (525 + k₂ * (k₂ + 1) / 2).Prime ∧ (525 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 31, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (526 + k₁ * (k₁ + 1) / 2).Prime ∧ (526 + k₂ * (k₂ + 1) / 2).Prime ∧ (526 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (527 + k₁ * (k₁ + 1) / 2).Prime ∧ (527 + k₂ * (k₂ + 1) / 2).Prime ∧ (527 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (528 + k₁ * (k₁ + 1) / 2).Prime ∧ (528 + k₂ * (k₂ + 1) / 2).Prime ∧ (528 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 25, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (529 + k₁ * (k₁ + 1) / 2).Prime ∧ (529 + k₂ * (k₂ + 1) / 2).Prime ∧ (529 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 12, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (530 + k₁ * (k₁ + 1) / 2).Prime ∧ (530 + k₂ * (k₂ + 1) / 2).Prime ∧ (530 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨17, 18, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (531 + k₁ * (k₁ + 1) / 2).Prime ∧ (531 + k₂ * (k₂ + 1) / 2).Prime ∧ (531 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 28, 76, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (532 + k₁ * (k₁ + 1) / 2).Prime ∧ (532 + k₂ * (k₂ + 1) / 2).Prime ∧ (532 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 9, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (533 + k₁ * (k₁ + 1) / 2).Prime ∧ (533 + k₂ * (k₂ + 1) / 2).Prime ∧ (533 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (534 + k₁ * (k₁ + 1) / 2).Prime ∧ (534 + k₂ * (k₂ + 1) / 2).Prime ∧ (534 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨22, 25, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (535 + k₁ * (k₁ + 1) / 2).Prime ∧ (535 + k₂ * (k₂ + 1) / 2).Prime ∧ (535 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (536 + k₁ * (k₁ + 1) / 2).Prime ∧ (536 + k₂ * (k₂ + 1) / 2).Prime ∧ (536 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 14, 26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (537 + k₁ * (k₁ + 1) / 2).Prime ∧ (537 + k₂ * (k₂ + 1) / 2).Prime ∧ (537 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (538 + k₁ * (k₁ + 1) / 2).Prime ∧ (538 + k₂ * (k₂ + 1) / 2).Prime ∧ (538 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 10, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (539 + k₁ * (k₁ + 1) / 2).Prime ∧ (539 + k₂ * (k₂ + 1) / 2).Prime ∧ (539 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 15, 24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (540 + k₁ * (k₁ + 1) / 2).Prime ∧ (540 + k₂ * (k₂ + 1) / 2).Prime ∧ (540 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 13, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (541 + k₁ * (k₁ + 1) / 2).Prime ∧ (541 + k₂ * (k₂ + 1) / 2).Prime ∧ (541 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (542 + k₁ * (k₁ + 1) / 2).Prime ∧ (542 + k₂ * (k₂ + 1) / 2).Prime ∧ (542 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (543 + k₁ * (k₁ + 1) / 2).Prime ∧ (543 + k₂ * (k₂ + 1) / 2).Prime ∧ (543 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 19, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (544 + k₁ * (k₁ + 1) / 2).Prime ∧ (544 + k₂ * (k₂ + 1) / 2).Prime ∧ (544 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 10, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (545 + k₁ * (k₁ + 1) / 2).Prime ∧ (545 + k₂ * (k₂ + 1) / 2).Prime ∧ (545 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨23, 48, 51, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (546 + k₁ * (k₁ + 1) / 2).Prime ∧ (546 + k₂ * (k₂ + 1) / 2).Prime ∧ (546 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (547 + k₁ * (k₁ + 1) / 2).Prime ∧ (547 + k₂ * (k₂ + 1) / 2).Prime ∧ (547 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 11, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (548 + k₁ * (k₁ + 1) / 2).Prime ∧ (548 + k₂ * (k₂ + 1) / 2).Prime ∧ (548 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (549 + k₁ * (k₁ + 1) / 2).Prime ∧ (549 + k₂ * (k₂ + 1) / 2).Prime ∧ (549 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 19, 55, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (550 + k₁ * (k₁ + 1) / 2).Prime ∧ (550 + k₂ * (k₂ + 1) / 2).Prime ∧ (550 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 13, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (551 + k₁ * (k₁ + 1) / 2).Prime ∧ (551 + k₂ * (k₂ + 1) / 2).Prime ∧ (551 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (552 + k₁ * (k₁ + 1) / 2).Prime ∧ (552 + k₂ * (k₂ + 1) / 2).Prime ∧ (552 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 13, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (553 + k₁ * (k₁ + 1) / 2).Prime ∧ (553 + k₂ * (k₂ + 1) / 2).Prime ∧ (553 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (554 + k₁ * (k₁ + 1) / 2).Prime ∧ (554 + k₂ * (k₂ + 1) / 2).Prime ∧ (554 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (555 + k₁ * (k₁ + 1) / 2).Prime ∧ (555 + k₂ * (k₂ + 1) / 2).Prime ∧ (555 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 31, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (556 + k₁ * (k₁ + 1) / 2).Prime ∧ (556 + k₂ * (k₂ + 1) / 2).Prime ∧ (556 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (557 + k₁ * (k₁ + 1) / 2).Prime ∧ (557 + k₂ * (k₂ + 1) / 2).Prime ∧ (557 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (558 + k₁ * (k₁ + 1) / 2).Prime ∧ (558 + k₂ * (k₂ + 1) / 2).Prime ∧ (558 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 22, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (559 + k₁ * (k₁ + 1) / 2).Prime ∧ (559 + k₂ * (k₂ + 1) / 2).Prime ∧ (559 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (560 + k₁ * (k₁ + 1) / 2).Prime ∧ (560 + k₂ * (k₂ + 1) / 2).Prime ∧ (560 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 26, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (561 + k₁ * (k₁ + 1) / 2).Prime ∧ (561 + k₂ * (k₂ + 1) / 2).Prime ∧ (561 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 19, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (562 + k₁ * (k₁ + 1) / 2).Prime ∧ (562 + k₂ * (k₂ + 1) / 2).Prime ∧ (562 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (563 + k₁ * (k₁ + 1) / 2).Prime ∧ (563 + k₂ * (k₂ + 1) / 2).Prime ∧ (563 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (564 + k₁ * (k₁ + 1) / 2).Prime ∧ (564 + k₂ * (k₂ + 1) / 2).Prime ∧ (564 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 49, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (565 + k₁ * (k₁ + 1) / 2).Prime ∧ (565 + k₂ * (k₂ + 1) / 2).Prime ∧ (565 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (566 + k₁ * (k₁ + 1) / 2).Prime ∧ (566 + k₂ * (k₂ + 1) / 2).Prime ∧ (566 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (567 + k₁ * (k₁ + 1) / 2).Prime ∧ (567 + k₂ * (k₂ + 1) / 2).Prime ∧ (567 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 19, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (568 + k₁ * (k₁ + 1) / 2).Prime ∧ (568 + k₂ * (k₂ + 1) / 2).Prime ∧ (568 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (569 + k₁ * (k₁ + 1) / 2).Prime ∧ (569 + k₂ * (k₂ + 1) / 2).Prime ∧ (569 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 27, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (570 + k₁ * (k₁ + 1) / 2).Prime ∧ (570 + k₂ * (k₂ + 1) / 2).Prime ∧ (570 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 13, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (571 + k₁ * (k₁ + 1) / 2).Prime ∧ (571 + k₂ * (k₂ + 1) / 2).Prime ∧ (571 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (572 + k₁ * (k₁ + 1) / 2).Prime ∧ (572 + k₂ * (k₂ + 1) / 2).Prime ∧ (572 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (573 + k₁ * (k₁ + 1) / 2).Prime ∧ (573 + k₂ * (k₂ + 1) / 2).Prime ∧ (573 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 16, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (574 + k₁ * (k₁ + 1) / 2).Prime ∧ (574 + k₂ * (k₂ + 1) / 2).Prime ∧ (574 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 9, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (575 + k₁ * (k₁ + 1) / 2).Prime ∧ (575 + k₂ * (k₂ + 1) / 2).Prime ∧ (575 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 12, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (576 + k₁ * (k₁ + 1) / 2).Prime ∧ (576 + k₂ * (k₂ + 1) / 2).Prime ∧ (576 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_577 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (577 + k₁ * (k₁ + 1) / 2).Prime ∧ (577 + k₂ * (k₂ + 1) / 2).Prime ∧ (577 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (578 + k₁ * (k₁ + 1) / 2).Prime ∧ (578 + k₂ * (k₂ + 1) / 2).Prime ∧ (578 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (579 + k₁ * (k₁ + 1) / 2).Prime ∧ (579 + k₂ * (k₂ + 1) / 2).Prime ∧ (579 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 19, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (580 + k₁ * (k₁ + 1) / 2).Prime ∧ (580 + k₂ * (k₂ + 1) / 2).Prime ∧ (580 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 17, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (581 + k₁ * (k₁ + 1) / 2).Prime ∧ (581 + k₂ * (k₂ + 1) / 2).Prime ∧ (581 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (582 + k₁ * (k₁ + 1) / 2).Prime ∧ (582 + k₂ * (k₂ + 1) / 2).Prime ∧ (582 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 25, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (583 + k₁ * (k₁ + 1) / 2).Prime ∧ (583 + k₂ * (k₂ + 1) / 2).Prime ∧ (583 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (584 + k₁ * (k₁ + 1) / 2).Prime ∧ (584 + k₂ * (k₂ + 1) / 2).Prime ∧ (584 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (585 + k₁ * (k₁ + 1) / 2).Prime ∧ (585 + k₂ * (k₂ + 1) / 2).Prime ∧ (585 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 28, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (586 + k₁ * (k₁ + 1) / 2).Prime ∧ (586 + k₂ * (k₂ + 1) / 2).Prime ∧ (586 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (587 + k₁ * (k₁ + 1) / 2).Prime ∧ (587 + k₂ * (k₂ + 1) / 2).Prime ∧ (587 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (588 + k₁ * (k₁ + 1) / 2).Prime ∧ (588 + k₂ * (k₂ + 1) / 2).Prime ∧ (588 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 37, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (589 + k₁ * (k₁ + 1) / 2).Prime ∧ (589 + k₂ * (k₂ + 1) / 2).Prime ∧ (589 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (590 + k₁ * (k₁ + 1) / 2).Prime ∧ (590 + k₂ * (k₂ + 1) / 2).Prime ∧ (590 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 17, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (591 + k₁ * (k₁ + 1) / 2).Prime ∧ (591 + k₂ * (k₂ + 1) / 2).Prime ∧ (591 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (592 + k₁ * (k₁ + 1) / 2).Prime ∧ (592 + k₂ * (k₂ + 1) / 2).Prime ∧ (592 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (593 + k₁ * (k₁ + 1) / 2).Prime ∧ (593 + k₂ * (k₂ + 1) / 2).Prime ∧ (593 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (594 + k₁ * (k₁ + 1) / 2).Prime ∧ (594 + k₂ * (k₂ + 1) / 2).Prime ∧ (594 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨25, 37, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (595 + k₁ * (k₁ + 1) / 2).Prime ∧ (595 + k₂ * (k₂ + 1) / 2).Prime ∧ (595 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (596 + k₁ * (k₁ + 1) / 2).Prime ∧ (596 + k₂ * (k₂ + 1) / 2).Prime ∧ (596 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (597 + k₁ * (k₁ + 1) / 2).Prime ∧ (597 + k₂ * (k₂ + 1) / 2).Prime ∧ (597 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (598 + k₁ * (k₁ + 1) / 2).Prime ∧ (598 + k₂ * (k₂ + 1) / 2).Prime ∧ (598 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (599 + k₁ * (k₁ + 1) / 2).Prime ∧ (599 + k₂ * (k₂ + 1) / 2).Prime ∧ (599 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 15, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (600 + k₁ * (k₁ + 1) / 2).Prime ∧ (600 + k₂ * (k₂ + 1) / 2).Prime ∧ (600 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 13, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_601 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (601 + k₁ * (k₁ + 1) / 2).Prime ∧ (601 + k₂ * (k₂ + 1) / 2).Prime ∧ (601 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 20, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (602 + k₁ * (k₁ + 1) / 2).Prime ∧ (602 + k₂ * (k₂ + 1) / 2).Prime ∧ (602 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 9, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (603 + k₁ * (k₁ + 1) / 2).Prime ∧ (603 + k₂ * (k₂ + 1) / 2).Prime ∧ (603 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (604 + k₁ * (k₁ + 1) / 2).Prime ∧ (604 + k₂ * (k₂ + 1) / 2).Prime ∧ (604 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (605 + k₁ * (k₁ + 1) / 2).Prime ∧ (605 + k₂ * (k₂ + 1) / 2).Prime ∧ (605 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 12, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (606 + k₁ * (k₁ + 1) / 2).Prime ∧ (606 + k₂ * (k₂ + 1) / 2).Prime ∧ (606 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (607 + k₁ * (k₁ + 1) / 2).Prime ∧ (607 + k₂ * (k₂ + 1) / 2).Prime ∧ (607 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (608 + k₁ * (k₁ + 1) / 2).Prime ∧ (608 + k₂ * (k₂ + 1) / 2).Prime ∧ (608 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 17, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (609 + k₁ * (k₁ + 1) / 2).Prime ∧ (609 + k₂ * (k₂ + 1) / 2).Prime ∧ (609 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 40, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (610 + k₁ * (k₁ + 1) / 2).Prime ∧ (610 + k₂ * (k₂ + 1) / 2).Prime ∧ (610 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (611 + k₁ * (k₁ + 1) / 2).Prime ∧ (611 + k₂ * (k₂ + 1) / 2).Prime ∧ (611 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (612 + k₁ * (k₁ + 1) / 2).Prime ∧ (612 + k₂ * (k₂ + 1) / 2).Prime ∧ (612 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 25, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (613 + k₁ * (k₁ + 1) / 2).Prime ∧ (613 + k₂ * (k₂ + 1) / 2).Prime ∧ (613 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 7, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (614 + k₁ * (k₁ + 1) / 2).Prime ∧ (614 + k₂ * (k₂ + 1) / 2).Prime ∧ (614 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 9, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (615 + k₁ * (k₁ + 1) / 2).Prime ∧ (615 + k₂ * (k₂ + 1) / 2).Prime ∧ (615 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 16, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_616 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (616 + k₁ * (k₁ + 1) / 2).Prime ∧ (616 + k₂ * (k₂ + 1) / 2).Prime ∧ (616 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (617 + k₁ * (k₁ + 1) / 2).Prime ∧ (617 + k₂ * (k₂ + 1) / 2).Prime ∧ (617 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (618 + k₁ * (k₁ + 1) / 2).Prime ∧ (618 + k₂ * (k₂ + 1) / 2).Prime ∧ (618 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (619 + k₁ * (k₁ + 1) / 2).Prime ∧ (619 + k₂ * (k₂ + 1) / 2).Prime ∧ (619 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 15, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (620 + k₁ * (k₁ + 1) / 2).Prime ∧ (620 + k₂ * (k₂ + 1) / 2).Prime ∧ (620 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 17, 26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_471_490 (n : ℕ) (hlo : 471 ≤ n) (hhi : n ≤ 490) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
  ∀ n : ℕ, 470 < n → n ≤ 620 → ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 620 < n → 1 ≤ n → ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a249113_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h1n
  rcases Nat.lt_or_ge 620 n with h | h
  · exact h2 n h h1n
  · exact h1 n hn h

end OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1
