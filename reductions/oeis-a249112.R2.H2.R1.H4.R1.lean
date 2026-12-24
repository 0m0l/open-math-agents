import OMAReductions.R_oeis_a249112_R2_H2_R1
import Mathlib

/-
  Every n with 17501 ≤ n ≤ 17650: some 0 < k₁ < k₂ have n + k₁(k₁ + 1)/2 and n + k₂(k₂ + 1)/2 prime.
  The leftover is every n > 17650.
-/

namespace OMA.R_oeis_a249112_R2_H2_R1_H4_R1

private theorem exists_17501 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17501 + k₁ * (k₁ + 1) / 2).Prime ∧ (17501 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨12, 35, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17502 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17502 + k₁ * (k₁ + 1) / 2).Prime ∧ (17502 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨25, 34, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17503 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17503 + k₁ * (k₁ + 1) / 2).Prime ∧ (17503 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨3, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17504 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17504 + k₁ * (k₁ + 1) / 2).Prime ∧ (17504 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨5, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17505 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17505 + k₁ * (k₁ + 1) / 2).Prime ∧ (17505 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨28, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17506 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17506 + k₁ * (k₁ + 1) / 2).Prime ∧ (17506 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨2, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17507 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17507 + k₁ * (k₁ + 1) / 2).Prime ∧ (17507 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨11, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17508 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17508 + k₁ * (k₁ + 1) / 2).Prime ∧ (17508 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨1, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17509 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17509 + k₁ * (k₁ + 1) / 2).Prime ∧ (17509 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨4, 39, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17510 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17510 + k₁ * (k₁ + 1) / 2).Prime ∧ (17510 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨18, 38, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17511 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17511 + k₁ * (k₁ + 1) / 2).Prime ∧ (17511 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨7, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17512 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17512 + k₁ * (k₁ + 1) / 2).Prime ∧ (17512 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨18, 25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17513 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17513 + k₁ * (k₁ + 1) / 2).Prime ∧ (17513 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨3, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17514 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17514 + k₁ * (k₁ + 1) / 2).Prime ∧ (17514 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨10, 25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17515 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17515 + k₁ * (k₁ + 1) / 2).Prime ∧ (17515 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨8, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17516 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17516 + k₁ * (k₁ + 1) / 2).Prime ∧ (17516 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17517 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17517 + k₁ * (k₁ + 1) / 2).Prime ∧ (17517 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨19, 28, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17518 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17518 + k₁ * (k₁ + 1) / 2).Prime ∧ (17518 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨1, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17519 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17519 + k₁ * (k₁ + 1) / 2).Prime ∧ (17519 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨12, 20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17520 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17520 + k₁ * (k₁ + 1) / 2).Prime ∧ (17520 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨37, 58, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17521 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17521 + k₁ * (k₁ + 1) / 2).Prime ∧ (17521 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨12, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17522 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17522 + k₁ * (k₁ + 1) / 2).Prime ∧ (17522 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨14, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17523 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17523 + k₁ * (k₁ + 1) / 2).Prime ∧ (17523 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨7, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17524 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17524 + k₁ * (k₁ + 1) / 2).Prime ∧ (17524 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨5, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17525 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17525 + k₁ * (k₁ + 1) / 2).Prime ∧ (17525 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨27, 36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17526 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17526 + k₁ * (k₁ + 1) / 2).Prime ∧ (17526 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨10, 25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17527 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17527 + k₁ * (k₁ + 1) / 2).Prime ∧ (17527 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨20, 24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17528 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17528 + k₁ * (k₁ + 1) / 2).Prime ∧ (17528 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨9, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17529 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17529 + k₁ * (k₁ + 1) / 2).Prime ∧ (17529 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨4, 55, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17530 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17530 + k₁ * (k₁ + 1) / 2).Prime ∧ (17530 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨6, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17531 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17531 + k₁ * (k₁ + 1) / 2).Prime ∧ (17531 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨11, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17532 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17532 + k₁ * (k₁ + 1) / 2).Prime ∧ (17532 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨13, 34, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17533 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17533 + k₁ * (k₁ + 1) / 2).Prime ∧ (17533 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨3, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17534 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17534 + k₁ * (k₁ + 1) / 2).Prime ∧ (17534 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨9, 69, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17535 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17535 + k₁ * (k₁ + 1) / 2).Prime ∧ (17535 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨43, 52, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17536 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17536 + k₁ * (k₁ + 1) / 2).Prime ∧ (17536 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17537 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17537 + k₁ * (k₁ + 1) / 2).Prime ∧ (17537 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨8, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17538 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17538 + k₁ * (k₁ + 1) / 2).Prime ∧ (17538 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨1, 22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17539 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17539 + k₁ * (k₁ + 1) / 2).Prime ∧ (17539 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨15, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17540 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17540 + k₁ * (k₁ + 1) / 2).Prime ∧ (17540 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨26, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17541 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17541 + k₁ * (k₁ + 1) / 2).Prime ∧ (17541 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨4, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17542 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17542 + k₁ * (k₁ + 1) / 2).Prime ∧ (17542 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨10, 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17543 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17543 + k₁ * (k₁ + 1) / 2).Prime ∧ (17543 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨8, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17544 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17544 + k₁ * (k₁ + 1) / 2).Prime ∧ (17544 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨10, 70, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17545 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17545 + k₁ * (k₁ + 1) / 2).Prime ∧ (17545 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨3, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17546 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17546 + k₁ * (k₁ + 1) / 2).Prime ∧ (17546 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨29, 38, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17547 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17547 + k₁ * (k₁ + 1) / 2).Prime ∧ (17547 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨16, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17548 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17548 + k₁ * (k₁ + 1) / 2).Prime ∧ (17548 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨2, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17549 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17549 + k₁ * (k₁ + 1) / 2).Prime ∧ (17549 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨12, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17550 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17550 + k₁ * (k₁ + 1) / 2).Prime ∧ (17550 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨1, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17551 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17551 + k₁ * (k₁ + 1) / 2).Prime ∧ (17551 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨7, 20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17552 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17552 + k₁ * (k₁ + 1) / 2).Prime ∧ (17552 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨6, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17553 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17553 + k₁ * (k₁ + 1) / 2).Prime ∧ (17553 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨7, 28, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17554 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17554 + k₁ * (k₁ + 1) / 2).Prime ∧ (17554 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨5, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17555 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17555 + k₁ * (k₁ + 1) / 2).Prime ∧ (17555 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨48, 63, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17556 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17556 + k₁ * (k₁ + 1) / 2).Prime ∧ (17556 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨25, 46, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17557 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17557 + k₁ * (k₁ + 1) / 2).Prime ∧ (17557 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨11, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17558 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17558 + k₁ * (k₁ + 1) / 2).Prime ∧ (17558 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨5, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17559 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17559 + k₁ * (k₁ + 1) / 2).Prime ∧ (17559 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨4, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17560 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17560 + k₁ * (k₁ + 1) / 2).Prime ∧ (17560 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨6, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17561 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17561 + k₁ * (k₁ + 1) / 2).Prime ∧ (17561 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨8, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17562 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17562 + k₁ * (k₁ + 1) / 2).Prime ∧ (17562 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨49, 58, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17563 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17563 + k₁ * (k₁ + 1) / 2).Prime ∧ (17563 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17564 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17564 + k₁ * (k₁ + 1) / 2).Prime ∧ (17564 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨5, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17565 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17565 + k₁ * (k₁ + 1) / 2).Prime ∧ (17565 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨28, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17566 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17566 + k₁ * (k₁ + 1) / 2).Prime ∧ (17566 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17567 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17567 + k₁ * (k₁ + 1) / 2).Prime ∧ (17567 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨3, 36, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17568 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17568 + k₁ * (k₁ + 1) / 2).Prime ∧ (17568 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨1, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17569 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17569 + k₁ * (k₁ + 1) / 2).Prime ∧ (17569 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨4, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17570 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17570 + k₁ * (k₁ + 1) / 2).Prime ∧ (17570 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨2, 26, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17571 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17571 + k₁ * (k₁ + 1) / 2).Prime ∧ (17571 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨4, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17572 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17572 + k₁ * (k₁ + 1) / 2).Prime ∧ (17572 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨1, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17573 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17573 + k₁ * (k₁ + 1) / 2).Prime ∧ (17573 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨3, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17574 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17574 + k₁ * (k₁ + 1) / 2).Prime ∧ (17574 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨22, 34, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17575 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17575 + k₁ * (k₁ + 1) / 2).Prime ∧ (17575 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨3, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17576 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17576 + k₁ * (k₁ + 1) / 2).Prime ∧ (17576 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨2, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17577 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17577 + k₁ * (k₁ + 1) / 2).Prime ∧ (17577 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨16, 40, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17578 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17578 + k₁ * (k₁ + 1) / 2).Prime ∧ (17578 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17579 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17579 + k₁ * (k₁ + 1) / 2).Prime ∧ (17579 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨12, 20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17580 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17580 + k₁ * (k₁ + 1) / 2).Prime ∧ (17580 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨1, 46, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17581 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17581 + k₁ * (k₁ + 1) / 2).Prime ∧ (17581 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨7, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17582 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17582 + k₁ * (k₁ + 1) / 2).Prime ∧ (17582 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨5, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17583 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17583 + k₁ * (k₁ + 1) / 2).Prime ∧ (17583 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨28, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17584 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17584 + k₁ * (k₁ + 1) / 2).Prime ∧ (17584 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨5, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17585 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17585 + k₁ * (k₁ + 1) / 2).Prime ∧ (17585 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨36, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17586 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17586 + k₁ * (k₁ + 1) / 2).Prime ∧ (17586 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨22, 25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17587 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17587 + k₁ * (k₁ + 1) / 2).Prime ∧ (17587 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨4, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17588 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17588 + k₁ * (k₁ + 1) / 2).Prime ∧ (17588 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨6, 26, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17589 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17589 + k₁ * (k₁ + 1) / 2).Prime ∧ (17589 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨4, 67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17590 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17590 + k₁ * (k₁ + 1) / 2).Prime ∧ (17590 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨13, 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17591 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17591 + k₁ * (k₁ + 1) / 2).Prime ∧ (17591 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨3, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17592 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17592 + k₁ * (k₁ + 1) / 2).Prime ∧ (17592 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨13, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17593 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17593 + k₁ * (k₁ + 1) / 2).Prime ∧ (17593 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨3, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17594 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17594 + k₁ * (k₁ + 1) / 2).Prime ∧ (17594 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17595 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17595 + k₁ * (k₁ + 1) / 2).Prime ∧ (17595 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨7, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17596 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17596 + k₁ * (k₁ + 1) / 2).Prime ∧ (17596 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17597 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17597 + k₁ * (k₁ + 1) / 2).Prime ∧ (17597 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨20, 44, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17598 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17598 + k₁ * (k₁ + 1) / 2).Prime ∧ (17598 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨1, 22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17599 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17599 + k₁ * (k₁ + 1) / 2).Prime ∧ (17599 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨4, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17600 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17600 + k₁ * (k₁ + 1) / 2).Prime ∧ (17600 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨38, 41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17601 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17601 + k₁ * (k₁ + 1) / 2).Prime ∧ (17601 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨16, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17602 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17602 + k₁ * (k₁ + 1) / 2).Prime ∧ (17602 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨6, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17603 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17603 + k₁ * (k₁ + 1) / 2).Prime ∧ (17603 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨3, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17604 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17604 + k₁ * (k₁ + 1) / 2).Prime ∧ (17604 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨10, 25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17605 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17605 + k₁ * (k₁ + 1) / 2).Prime ∧ (17605 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨12, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17606 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17606 + k₁ * (k₁ + 1) / 2).Prime ∧ (17606 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨2, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17607 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17607 + k₁ * (k₁ + 1) / 2).Prime ∧ (17607 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨28, 40, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17608 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17608 + k₁ * (k₁ + 1) / 2).Prime ∧ (17608 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨1, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17609 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17609 + k₁ * (k₁ + 1) / 2).Prime ∧ (17609 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨15, 24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17610 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17610 + k₁ * (k₁ + 1) / 2).Prime ∧ (17610 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨22, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17611 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17611 + k₁ * (k₁ + 1) / 2).Prime ∧ (17611 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨16, 24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17612 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17612 + k₁ * (k₁ + 1) / 2).Prime ∧ (17612 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨5, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17613 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17613 + k₁ * (k₁ + 1) / 2).Prime ∧ (17613 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨4, 16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17614 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17614 + k₁ * (k₁ + 1) / 2).Prime ∧ (17614 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨9, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17615 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17615 + k₁ * (k₁ + 1) / 2).Prime ∧ (17615 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨11, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17616 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17616 + k₁ * (k₁ + 1) / 2).Prime ∧ (17616 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨13, 34, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17617 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17617 + k₁ * (k₁ + 1) / 2).Prime ∧ (17617 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨3, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17618 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17618 + k₁ * (k₁ + 1) / 2).Prime ∧ (17618 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨18, 42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17619 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17619 + k₁ * (k₁ + 1) / 2).Prime ∧ (17619 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨40, 64, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17620 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17620 + k₁ * (k₁ + 1) / 2).Prime ∧ (17620 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨2, 18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17621 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17621 + k₁ * (k₁ + 1) / 2).Prime ∧ (17621 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨3, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17622 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17622 + k₁ * (k₁ + 1) / 2).Prime ∧ (17622 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨1, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17623 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17623 + k₁ * (k₁ + 1) / 2).Prime ∧ (17623 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨8, 24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17624 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17624 + k₁ * (k₁ + 1) / 2).Prime ∧ (17624 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨2, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17625 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17625 + k₁ * (k₁ + 1) / 2).Prime ∧ (17625 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨16, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17626 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17626 + k₁ * (k₁ + 1) / 2).Prime ∧ (17626 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨1, 10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17627 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17627 + k₁ * (k₁ + 1) / 2).Prime ∧ (17627 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨15, 20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17628 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17628 + k₁ * (k₁ + 1) / 2).Prime ∧ (17628 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨10, 22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17629 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17629 + k₁ * (k₁ + 1) / 2).Prime ∧ (17629 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨7, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17630 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17630 + k₁ * (k₁ + 1) / 2).Prime ∧ (17630 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨17, 26, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17631 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17631 + k₁ * (k₁ + 1) / 2).Prime ∧ (17631 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨7, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17632 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17632 + k₁ * (k₁ + 1) / 2).Prime ∧ (17632 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨14, 21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17633 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17633 + k₁ * (k₁ + 1) / 2).Prime ∧ (17633 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨8, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17634 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17634 + k₁ * (k₁ + 1) / 2).Prime ∧ (17634 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨25, 34, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17635 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17635 + k₁ * (k₁ + 1) / 2).Prime ∧ (17635 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨12, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17636 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17636 + k₁ * (k₁ + 1) / 2).Prime ∧ (17636 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨6, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17637 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17637 + k₁ * (k₁ + 1) / 2).Prime ∧ (17637 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨19, 28, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17638 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17638 + k₁ * (k₁ + 1) / 2).Prime ∧ (17638 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨6, 9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17639 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17639 + k₁ * (k₁ + 1) / 2).Prime ∧ (17639 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨24, 35, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17640 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17640 + k₁ * (k₁ + 1) / 2).Prime ∧ (17640 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨61, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17641 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17641 + k₁ * (k₁ + 1) / 2).Prime ∧ (17641 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨7, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17642 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17642 + k₁ * (k₁ + 1) / 2).Prime ∧ (17642 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨5, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17643 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17643 + k₁ * (k₁ + 1) / 2).Prime ∧ (17643 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨28, 55, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17644 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17644 + k₁ * (k₁ + 1) / 2).Prime ∧ (17644 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨5, 14, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17645 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17645 + k₁ * (k₁ + 1) / 2).Prime ∧ (17645 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨8, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17646 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17646 + k₁ * (k₁ + 1) / 2).Prime ∧ (17646 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨13, 25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17647 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17647 + k₁ * (k₁ + 1) / 2).Prime ∧ (17647 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨4, 8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17648 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17648 + k₁ * (k₁ + 1) / 2).Prime ∧ (17648 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨6, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17649 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17649 + k₁ * (k₁ + 1) / 2).Prime ∧ (17649 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨4, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17650 : ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (17650 + k₁ * (k₁ + 1) / 2).Prime ∧ (17650 + k₂ * (k₂ + 1) / 2).Prime :=
  ⟨21, 22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_17501_17520 (n : ℕ) (hlo : 17501 ≤ n) (hhi : n ≤ 17520) :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_17501
  · exact exists_17502
  · exact exists_17503
  · exact exists_17504
  · exact exists_17505
  · exact exists_17506
  · exact exists_17507
  · exact exists_17508
  · exact exists_17509
  · exact exists_17510
  · exact exists_17511
  · exact exists_17512
  · exact exists_17513
  · exact exists_17514
  · exact exists_17515
  · exact exists_17516
  · exact exists_17517
  · exact exists_17518
  · exact exists_17519
  · exact exists_17520
private theorem exists_block_17521_17540 (n : ℕ) (hlo : 17521 ≤ n) (hhi : n ≤ 17540) :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_17521
  · exact exists_17522
  · exact exists_17523
  · exact exists_17524
  · exact exists_17525
  · exact exists_17526
  · exact exists_17527
  · exact exists_17528
  · exact exists_17529
  · exact exists_17530
  · exact exists_17531
  · exact exists_17532
  · exact exists_17533
  · exact exists_17534
  · exact exists_17535
  · exact exists_17536
  · exact exists_17537
  · exact exists_17538
  · exact exists_17539
  · exact exists_17540
private theorem exists_block_17541_17560 (n : ℕ) (hlo : 17541 ≤ n) (hhi : n ≤ 17560) :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_17541
  · exact exists_17542
  · exact exists_17543
  · exact exists_17544
  · exact exists_17545
  · exact exists_17546
  · exact exists_17547
  · exact exists_17548
  · exact exists_17549
  · exact exists_17550
  · exact exists_17551
  · exact exists_17552
  · exact exists_17553
  · exact exists_17554
  · exact exists_17555
  · exact exists_17556
  · exact exists_17557
  · exact exists_17558
  · exact exists_17559
  · exact exists_17560
private theorem exists_block_17561_17580 (n : ℕ) (hlo : 17561 ≤ n) (hhi : n ≤ 17580) :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_17561
  · exact exists_17562
  · exact exists_17563
  · exact exists_17564
  · exact exists_17565
  · exact exists_17566
  · exact exists_17567
  · exact exists_17568
  · exact exists_17569
  · exact exists_17570
  · exact exists_17571
  · exact exists_17572
  · exact exists_17573
  · exact exists_17574
  · exact exists_17575
  · exact exists_17576
  · exact exists_17577
  · exact exists_17578
  · exact exists_17579
  · exact exists_17580
private theorem exists_block_17581_17600 (n : ℕ) (hlo : 17581 ≤ n) (hhi : n ≤ 17600) :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_17581
  · exact exists_17582
  · exact exists_17583
  · exact exists_17584
  · exact exists_17585
  · exact exists_17586
  · exact exists_17587
  · exact exists_17588
  · exact exists_17589
  · exact exists_17590
  · exact exists_17591
  · exact exists_17592
  · exact exists_17593
  · exact exists_17594
  · exact exists_17595
  · exact exists_17596
  · exact exists_17597
  · exact exists_17598
  · exact exists_17599
  · exact exists_17600
private theorem exists_block_17601_17620 (n : ℕ) (hlo : 17601 ≤ n) (hhi : n ≤ 17620) :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_17601
  · exact exists_17602
  · exact exists_17603
  · exact exists_17604
  · exact exists_17605
  · exact exists_17606
  · exact exists_17607
  · exact exists_17608
  · exact exists_17609
  · exact exists_17610
  · exact exists_17611
  · exact exists_17612
  · exact exists_17613
  · exact exists_17614
  · exact exists_17615
  · exact exists_17616
  · exact exists_17617
  · exact exists_17618
  · exact exists_17619
  · exact exists_17620
private theorem exists_block_17621_17640 (n : ℕ) (hlo : 17621 ≤ n) (hhi : n ≤ 17640) :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_17621
  · exact exists_17622
  · exact exists_17623
  · exact exists_17624
  · exact exists_17625
  · exact exists_17626
  · exact exists_17627
  · exact exists_17628
  · exact exists_17629
  · exact exists_17630
  · exact exists_17631
  · exact exists_17632
  · exact exists_17633
  · exact exists_17634
  · exact exists_17635
  · exact exists_17636
  · exact exists_17637
  · exact exists_17638
  · exact exists_17639
  · exact exists_17640
private theorem exists_block_17641_17650 (n : ℕ) (hlo : 17641 ≤ n) (hhi : n ≤ 17650) :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_17641
  · exact exists_17642
  · exact exists_17643
  · exact exists_17644
  · exact exists_17645
  · exact exists_17646
  · exact exists_17647
  · exact exists_17648
  · exact exists_17649
  · exact exists_17650

private theorem exists_of_range (n : ℕ) (hn : 17500 < n) (hN : n ≤ 17650) :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime := by
  rcases Nat.lt_or_ge n 17521 with h17521 | h17521
  · exact exists_block_17501_17520 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h17521)
  rcases Nat.lt_or_ge n 17541 with h17541 | h17541
  · exact exists_block_17521_17540 n h17521 (Nat.lt_succ_iff.mp h17541)
  rcases Nat.lt_or_ge n 17561 with h17561 | h17561
  · exact exists_block_17541_17560 n h17541 (Nat.lt_succ_iff.mp h17561)
  rcases Nat.lt_or_ge n 17581 with h17581 | h17581
  · exact exists_block_17561_17580 n h17561 (Nat.lt_succ_iff.mp h17581)
  rcases Nat.lt_or_ge n 17601 with h17601 | h17601
  · exact exists_block_17581_17600 n h17581 (Nat.lt_succ_iff.mp h17601)
  rcases Nat.lt_or_ge n 17621 with h17621 | h17621
  · exact exists_block_17601_17620 n h17601 (Nat.lt_succ_iff.mp h17621)
  rcases Nat.lt_or_ge n 17641 with h17641 | h17641
  · exact exists_block_17621_17640 n h17621 (Nat.lt_succ_iff.mp h17641)
  exact exists_block_17641_17650 n h17641 hN

def H1 : Prop :=
  ∀ n : ℕ, 17500 < n → n ≤ 17650 → ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 17650 < n → 1 ≤ n → ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a249112_R2_H2_R1.H4 := by
  intro h1 h2 n hl h1x
  rcases Nat.lt_or_ge 17650 n with h | h
  · exact h2 n h h1x
  · exact h1 n hl h

end OMA.R_oeis_a249112_R2_H2_R1_H4_R1
