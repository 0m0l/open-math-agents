import OMAReductions.R_oeis_a257317_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 471 ≤ n ≤ 620 satisfies oeis-a257317.R1.H2.R1.H2.R1.H2.
  The leftover is every n > 620.
-/

namespace OMA.R_oeis_a257317_R1_H2_R1_H2_R1_H2_R1

private theorem exists_471 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 471 = a + b :=
  ⟨0, 471, ⟨2, by norm_num, by norm_num, by decide⟩, ⟨1414, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_472 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 472 = a + b :=
  ⟨2, 470, ⟨6, by norm_num, by norm_num, by decide⟩, ⟨1410, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_473 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 473 = a + b :=
  ⟨0, 473, ⟨2, by norm_num, by norm_num, by decide⟩, ⟨1420, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_474 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 474 = a + b :=
  ⟨0, 474, ⟨2, by norm_num, by norm_num, by decide⟩, ⟨1424, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_475 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 475 = a + b :=
  ⟨1, 474, ⟨4, by norm_num, by norm_num, by decide⟩, ⟨1424, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_476 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 476 = a + b :=
  ⟨2, 474, ⟨6, by norm_num, by norm_num, by decide⟩, ⟨1424, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_477 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 477 = a + b :=
  ⟨3, 474, ⟨10, by norm_num, by norm_num, by decide⟩, ⟨1424, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_478 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 478 = a + b :=
  ⟨4, 474, ⟨14, by norm_num, by norm_num, by decide⟩, ⟨1424, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_479 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 479 = a + b :=
  ⟨6, 473, ⟨20, by norm_num, by norm_num, by decide⟩, ⟨1420, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_480 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 480 = a + b :=
  ⟨6, 474, ⟨20, by norm_num, by norm_num, by decide⟩, ⟨1424, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_481 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 481 = a + b :=
  ⟨8, 473, ⟨24, by norm_num, by norm_num, by decide⟩, ⟨1420, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_482 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 482 = a + b :=
  ⟨0, 482, ⟨2, by norm_num, by norm_num, by decide⟩, ⟨1446, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_483 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 483 = a + b :=
  ⟨1, 482, ⟨4, by norm_num, by norm_num, by decide⟩, ⟨1446, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_484 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 484 = a + b :=
  ⟨2, 482, ⟨6, by norm_num, by norm_num, by decide⟩, ⟨1446, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_485 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 485 = a + b :=
  ⟨3, 482, ⟨10, by norm_num, by norm_num, by decide⟩, ⟨1446, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_486 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 486 = a + b :=
  ⟨4, 482, ⟨14, by norm_num, by norm_num, by decide⟩, ⟨1446, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_487 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 487 = a + b :=
  ⟨16, 471, ⟨50, by norm_num, by norm_num, by decide⟩, ⟨1414, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_488 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 488 = a + b :=
  ⟨6, 482, ⟨20, by norm_num, by norm_num, by decide⟩, ⟨1446, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_489 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 489 = a + b :=
  ⟨15, 474, ⟨46, by norm_num, by norm_num, by decide⟩, ⟨1424, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_490 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 490 = a + b :=
  ⟨8, 482, ⟨24, by norm_num, by norm_num, by decide⟩, ⟨1446, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_491 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 491 = a + b :=
  ⟨0, 491, ⟨2, by norm_num, by norm_num, by decide⟩, ⟨1474, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_492 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 492 = a + b :=
  ⟨22, 470, ⟨66, by norm_num, by norm_num, by decide⟩, ⟨1410, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_493 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 493 = a + b :=
  ⟨2, 491, ⟨6, by norm_num, by norm_num, by decide⟩, ⟨1474, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_494 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 494 = a + b :=
  ⟨12, 482, ⟨36, by norm_num, by norm_num, by decide⟩, ⟨1446, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_495 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 495 = a + b :=
  ⟨4, 491, ⟨14, by norm_num, by norm_num, by decide⟩, ⟨1474, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_496 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 496 = a + b :=
  ⟨22, 474, ⟨66, by norm_num, by norm_num, by decide⟩, ⟨1424, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_497 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 497 = a + b :=
  ⟨6, 491, ⟨20, by norm_num, by norm_num, by decide⟩, ⟨1474, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_498 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 498 = a + b :=
  ⟨0, 498, ⟨2, by norm_num, by norm_num, by decide⟩, ⟨1494, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_499 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 499 = a + b :=
  ⟨1, 498, ⟨4, by norm_num, by norm_num, by decide⟩, ⟨1494, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_500 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 500 = a + b :=
  ⟨2, 498, ⟨6, by norm_num, by norm_num, by decide⟩, ⟨1494, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_501 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 501 = a + b :=
  ⟨3, 498, ⟨10, by norm_num, by norm_num, by decide⟩, ⟨1494, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_502 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 502 = a + b :=
  ⟨0, 502, ⟨2, by norm_num, by norm_num, by decide⟩, ⟨1506, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_503 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 503 = a + b :=
  ⟨1, 502, ⟨4, by norm_num, by norm_num, by decide⟩, ⟨1506, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_504 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 504 = a + b :=
  ⟨2, 502, ⟨6, by norm_num, by norm_num, by decide⟩, ⟨1506, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_505 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 505 = a + b :=
  ⟨0, 505, ⟨2, by norm_num, by norm_num, by decide⟩, ⟨1516, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_506 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 506 = a + b :=
  ⟨4, 502, ⟨14, by norm_num, by norm_num, by decide⟩, ⟨1506, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_507 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 507 = a + b :=
  ⟨2, 505, ⟨6, by norm_num, by norm_num, by decide⟩, ⟨1516, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_508 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 508 = a + b :=
  ⟨6, 502, ⟨20, by norm_num, by norm_num, by decide⟩, ⟨1506, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_509 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 509 = a + b :=
  ⟨4, 505, ⟨14, by norm_num, by norm_num, by decide⟩, ⟨1516, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_510 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 510 = a + b :=
  ⟨8, 502, ⟨24, by norm_num, by norm_num, by decide⟩, ⟨1506, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_511 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 511 = a + b :=
  ⟨6, 505, ⟨20, by norm_num, by norm_num, by decide⟩, ⟨1516, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_512 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 512 = a + b :=
  ⟨30, 482, ⟨90, by norm_num, by norm_num, by decide⟩, ⟨1446, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_513 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 513 = a + b :=
  ⟨8, 505, ⟨24, by norm_num, by norm_num, by decide⟩, ⟨1516, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_514 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 514 = a + b :=
  ⟨12, 502, ⟨36, by norm_num, by norm_num, by decide⟩, ⟨1506, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_515 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 515 = a + b :=
  ⟨0, 515, ⟨2, by norm_num, by norm_num, by decide⟩, ⟨1546, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_516 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 516 = a + b :=
  ⟨0, 516, ⟨2, by norm_num, by norm_num, by decide⟩, ⟨1550, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_517 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 517 = a + b :=
  ⟨1, 516, ⟨4, by norm_num, by norm_num, by decide⟩, ⟨1550, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_518 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 518 = a + b :=
  ⟨2, 516, ⟨6, by norm_num, by norm_num, by decide⟩, ⟨1550, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_519 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 519 = a + b :=
  ⟨3, 516, ⟨10, by norm_num, by norm_num, by decide⟩, ⟨1550, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_520 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 520 = a + b :=
  ⟨4, 516, ⟨14, by norm_num, by norm_num, by decide⟩, ⟨1550, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_521 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 521 = a + b :=
  ⟨6, 515, ⟨20, by norm_num, by norm_num, by decide⟩, ⟨1546, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_522 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 522 = a + b :=
  ⟨6, 516, ⟨20, by norm_num, by norm_num, by decide⟩, ⟨1550, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_523 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 523 = a + b :=
  ⟨8, 515, ⟨24, by norm_num, by norm_num, by decide⟩, ⟨1546, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_524 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 524 = a + b :=
  ⟨0, 524, ⟨2, by norm_num, by norm_num, by decide⟩, ⟨1574, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_525 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 525 = a + b :=
  ⟨1, 524, ⟨4, by norm_num, by norm_num, by decide⟩, ⟨1574, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_526 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 526 = a + b :=
  ⟨2, 524, ⟨6, by norm_num, by norm_num, by decide⟩, ⟨1574, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_527 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 527 = a + b :=
  ⟨3, 524, ⟨10, by norm_num, by norm_num, by decide⟩, ⟨1574, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_528 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 528 = a + b :=
  ⟨4, 524, ⟨14, by norm_num, by norm_num, by decide⟩, ⟨1574, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_529 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 529 = a + b :=
  ⟨31, 498, ⟨94, by norm_num, by norm_num, by decide⟩, ⟨1494, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_530 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 530 = a + b :=
  ⟨6, 524, ⟨20, by norm_num, by norm_num, by decide⟩, ⟨1574, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_531 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 531 = a + b :=
  ⟨15, 516, ⟨46, by norm_num, by norm_num, by decide⟩, ⟨1550, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_532 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 532 = a + b :=
  ⟨0, 532, ⟨2, by norm_num, by norm_num, by decide⟩, ⟨1596, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_533 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 533 = a + b :=
  ⟨0, 533, ⟨2, by norm_num, by norm_num, by decide⟩, ⟨1600, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_534 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 534 = a + b :=
  ⟨2, 532, ⟨6, by norm_num, by norm_num, by decide⟩, ⟨1596, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_535 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 535 = a + b :=
  ⟨2, 533, ⟨6, by norm_num, by norm_num, by decide⟩, ⟨1600, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_536 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 536 = a + b :=
  ⟨4, 532, ⟨14, by norm_num, by norm_num, by decide⟩, ⟨1596, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_537 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 537 = a + b :=
  ⟨4, 533, ⟨14, by norm_num, by norm_num, by decide⟩, ⟨1600, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_538 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 538 = a + b :=
  ⟨6, 532, ⟨20, by norm_num, by norm_num, by decide⟩, ⟨1596, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_539 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 539 = a + b :=
  ⟨6, 533, ⟨20, by norm_num, by norm_num, by decide⟩, ⟨1600, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_540 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 540 = a + b :=
  ⟨8, 532, ⟨24, by norm_num, by norm_num, by decide⟩, ⟨1596, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_541 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 541 = a + b :=
  ⟨8, 533, ⟨24, by norm_num, by norm_num, by decide⟩, ⟨1600, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_542 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 542 = a + b :=
  ⟨26, 516, ⟨80, by norm_num, by norm_num, by decide⟩, ⟨1550, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_543 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 543 = a + b :=
  ⟨11, 532, ⟨34, by norm_num, by norm_num, by decide⟩, ⟨1596, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_544 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 544 = a + b :=
  ⟨12, 532, ⟨36, by norm_num, by norm_num, by decide⟩, ⟨1596, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_545 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 545 = a + b :=
  ⟨12, 533, ⟨36, by norm_num, by norm_num, by decide⟩, ⟨1600, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_546 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 546 = a + b :=
  ⟨22, 524, ⟨66, by norm_num, by norm_num, by decide⟩, ⟨1574, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_547 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 547 = a + b :=
  ⟨15, 532, ⟨46, by norm_num, by norm_num, by decide⟩, ⟨1596, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_548 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 548 = a + b :=
  ⟨0, 548, ⟨2, by norm_num, by norm_num, by decide⟩, ⟨1644, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_549 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 549 = a + b :=
  ⟨1, 548, ⟨4, by norm_num, by norm_num, by decide⟩, ⟨1644, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_550 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 550 = a + b :=
  ⟨2, 548, ⟨6, by norm_num, by norm_num, by decide⟩, ⟨1644, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_551 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 551 = a + b :=
  ⟨3, 548, ⟨10, by norm_num, by norm_num, by decide⟩, ⟨1644, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_552 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 552 = a + b :=
  ⟨0, 552, ⟨2, by norm_num, by norm_num, by decide⟩, ⟨1656, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_553 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 553 = a + b :=
  ⟨1, 552, ⟨4, by norm_num, by norm_num, by decide⟩, ⟨1656, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_554 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 554 = a + b :=
  ⟨2, 552, ⟨6, by norm_num, by norm_num, by decide⟩, ⟨1656, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_555 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 555 = a + b :=
  ⟨3, 552, ⟨10, by norm_num, by norm_num, by decide⟩, ⟨1656, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_556 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 556 = a + b :=
  ⟨0, 556, ⟨2, by norm_num, by norm_num, by decide⟩, ⟨1670, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_557 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 557 = a + b :=
  ⟨1, 556, ⟨4, by norm_num, by norm_num, by decide⟩, ⟨1670, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_558 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 558 = a + b :=
  ⟨0, 558, ⟨2, by norm_num, by norm_num, by decide⟩, ⟨1674, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_559 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 559 = a + b :=
  ⟨1, 558, ⟨4, by norm_num, by norm_num, by decide⟩, ⟨1674, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_560 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 560 = a + b :=
  ⟨2, 558, ⟨6, by norm_num, by norm_num, by decide⟩, ⟨1674, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_561 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 561 = a + b :=
  ⟨3, 558, ⟨10, by norm_num, by norm_num, by decide⟩, ⟨1674, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_562 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 562 = a + b :=
  ⟨4, 558, ⟨14, by norm_num, by norm_num, by decide⟩, ⟨1674, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_563 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 563 = a + b :=
  ⟨11, 552, ⟨34, by norm_num, by norm_num, by decide⟩, ⟨1656, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_564 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 564 = a + b :=
  ⟨6, 558, ⟨20, by norm_num, by norm_num, by decide⟩, ⟨1674, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_565 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 565 = a + b :=
  ⟨63, 502, ⟨190, by norm_num, by norm_num, by decide⟩, ⟨1506, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_566 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 566 = a + b :=
  ⟨0, 566, ⟨2, by norm_num, by norm_num, by decide⟩, ⟨1700, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_567 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 567 = a + b :=
  ⟨1, 566, ⟨4, by norm_num, by norm_num, by decide⟩, ⟨1700, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_568 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 568 = a + b :=
  ⟨2, 566, ⟨6, by norm_num, by norm_num, by decide⟩, ⟨1700, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_569 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 569 = a + b :=
  ⟨3, 566, ⟨10, by norm_num, by norm_num, by decide⟩, ⟨1700, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_570 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 570 = a + b :=
  ⟨4, 566, ⟨14, by norm_num, by norm_num, by decide⟩, ⟨1700, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_571 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 571 = a + b :=
  ⟨15, 556, ⟨46, by norm_num, by norm_num, by decide⟩, ⟨1670, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_572 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 572 = a + b :=
  ⟨6, 566, ⟨20, by norm_num, by norm_num, by decide⟩, ⟨1700, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_573 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 573 = a + b :=
  ⟨15, 558, ⟨46, by norm_num, by norm_num, by decide⟩, ⟨1674, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_574 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 574 = a + b :=
  ⟨8, 566, ⟨24, by norm_num, by norm_num, by decide⟩, ⟨1700, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_575 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 575 = a + b :=
  ⟨51, 524, ⟨154, by norm_num, by norm_num, by decide⟩, ⟨1574, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_576 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 576 = a + b :=
  ⟨20, 556, ⟨60, by norm_num, by norm_num, by decide⟩, ⟨1670, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_577 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 577 = a + b :=
  ⟨11, 566, ⟨34, by norm_num, by norm_num, by decide⟩, ⟨1700, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_578 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 578 = a + b :=
  ⟨12, 566, ⟨36, by norm_num, by norm_num, by decide⟩, ⟨1700, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_579 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 579 = a + b :=
  ⟨21, 558, ⟨64, by norm_num, by norm_num, by decide⟩, ⟨1674, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_580 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 580 = a + b :=
  ⟨22, 558, ⟨66, by norm_num, by norm_num, by decide⟩, ⟨1674, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_581 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 581 = a + b :=
  ⟨0, 581, ⟨2, by norm_num, by norm_num, by decide⟩, ⟨1744, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_582 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 582 = a + b :=
  ⟨16, 566, ⟨50, by norm_num, by norm_num, by decide⟩, ⟨1700, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_583 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 583 = a + b :=
  ⟨2, 581, ⟨6, by norm_num, by norm_num, by decide⟩, ⟨1744, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_584 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 584 = a + b :=
  ⟨26, 558, ⟨80, by norm_num, by norm_num, by decide⟩, ⟨1674, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_585 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 585 = a + b :=
  ⟨4, 581, ⟨14, by norm_num, by norm_num, by decide⟩, ⟨1744, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_586 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 586 = a + b :=
  ⟨0, 586, ⟨2, by norm_num, by norm_num, by decide⟩, ⟨1760, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_587 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 587 = a + b :=
  ⟨1, 586, ⟨4, by norm_num, by norm_num, by decide⟩, ⟨1760, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_588 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 588 = a + b :=
  ⟨2, 586, ⟨6, by norm_num, by norm_num, by decide⟩, ⟨1760, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_589 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 589 = a + b :=
  ⟨3, 586, ⟨10, by norm_num, by norm_num, by decide⟩, ⟨1760, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_590 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 590 = a + b :=
  ⟨4, 586, ⟨14, by norm_num, by norm_num, by decide⟩, ⟨1760, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_591 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 591 = a + b :=
  ⟨25, 566, ⟨76, by norm_num, by norm_num, by decide⟩, ⟨1700, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_592 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 592 = a + b :=
  ⟨6, 586, ⟨20, by norm_num, by norm_num, by decide⟩, ⟨1760, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_593 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 593 = a + b :=
  ⟨12, 581, ⟨36, by norm_num, by norm_num, by decide⟩, ⟨1744, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_594 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 594 = a + b :=
  ⟨8, 586, ⟨24, by norm_num, by norm_num, by decide⟩, ⟨1760, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_595 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 595 = a + b :=
  ⟨63, 532, ⟨190, by norm_num, by norm_num, by decide⟩, ⟨1596, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_596 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 596 = a + b :=
  ⟨30, 566, ⟨90, by norm_num, by norm_num, by decide⟩, ⟨1700, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_597 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 597 = a + b :=
  ⟨11, 586, ⟨34, by norm_num, by norm_num, by decide⟩, ⟨1760, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_598 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 598 = a + b :=
  ⟨12, 586, ⟨36, by norm_num, by norm_num, by decide⟩, ⟨1760, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_599 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 599 = a + b :=
  ⟨51, 548, ⟨154, by norm_num, by norm_num, by decide⟩, ⟨1644, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_600 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 600 = a + b :=
  ⟨34, 566, ⟨104, by norm_num, by norm_num, by decide⟩, ⟨1700, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_601 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 601 = a + b :=
  ⟨15, 586, ⟨46, by norm_num, by norm_num, by decide⟩, ⟨1760, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_602 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 602 = a + b :=
  ⟨0, 602, ⟨2, by norm_num, by norm_num, by decide⟩, ⟨1806, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_603 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 603 = a + b :=
  ⟨1, 602, ⟨4, by norm_num, by norm_num, by decide⟩, ⟨1806, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_604 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 604 = a + b :=
  ⟨0, 604, ⟨2, by norm_num, by norm_num, by decide⟩, ⟨1814, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_605 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 605 = a + b :=
  ⟨1, 604, ⟨4, by norm_num, by norm_num, by decide⟩, ⟨1814, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_606 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 606 = a + b :=
  ⟨2, 604, ⟨6, by norm_num, by norm_num, by decide⟩, ⟨1814, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_607 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 607 = a + b :=
  ⟨3, 604, ⟨10, by norm_num, by norm_num, by decide⟩, ⟨1814, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_608 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 608 = a + b :=
  ⟨0, 608, ⟨2, by norm_num, by norm_num, by decide⟩, ⟨1826, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_609 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 609 = a + b :=
  ⟨1, 608, ⟨4, by norm_num, by norm_num, by decide⟩, ⟨1826, by norm_num, by norm_num, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_610 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 610 = a + b :=
  ⟨2, 608, ⟨6, by norm_num, by norm_num, by decide⟩, ⟨1826, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_611 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 611 = a + b :=
  ⟨0, 611, ⟨2, by norm_num, by norm_num, by decide⟩, ⟨1834, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_612 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 612 = a + b :=
  ⟨4, 608, ⟨14, by norm_num, by norm_num, by decide⟩, ⟨1826, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_613 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 613 = a + b :=
  ⟨0, 613, ⟨2, by norm_num, by norm_num, by decide⟩, ⟨1840, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_614 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 614 = a + b :=
  ⟨6, 608, ⟨20, by norm_num, by norm_num, by decide⟩, ⟨1826, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_615 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 615 = a + b :=
  ⟨2, 613, ⟨6, by norm_num, by norm_num, by decide⟩, ⟨1840, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_616 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 616 = a + b :=
  ⟨8, 608, ⟨24, by norm_num, by norm_num, by decide⟩, ⟨1826, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_617 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 617 = a + b :=
  ⟨4, 613, ⟨14, by norm_num, by norm_num, by decide⟩, ⟨1840, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_618 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 618 = a + b :=
  ⟨16, 602, ⟨50, by norm_num, by norm_num, by decide⟩, ⟨1806, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_619 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 619 = a + b :=
  ⟨6, 613, ⟨20, by norm_num, by norm_num, by decide⟩, ⟨1840, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_620 : ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 620 = a + b :=
  ⟨12, 608, ⟨36, by norm_num, by norm_num, by decide⟩, ⟨1826, by norm_num, by norm_num, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_block_471_490 (n : ℕ) (hlo : 471 ≤ n) (hhi : n ≤ 490) :
    ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b := by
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
    ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b := by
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
    ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b := by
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
    ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b := by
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
    ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b := by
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
    ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b := by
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
    ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b := by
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
    ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b := by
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
    ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b := by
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
  ∀ n : ℕ, 470 < n → n ≤ 620 → ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b

def H2 : Prop :=
  ∀ n : ℕ, 620 < n → 0 < n → ∃ a b : ℕ, a ∈ OMA.S_oeis_a257317.S ∧ b ∈ OMA.S_oeis_a257317.S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a257317_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h0
  rcases Nat.lt_or_ge 620 n with h | h
  · exact h2 n h h0
  · exact h1 n hn h

end OMA.R_oeis_a257317_R1_H2_R1_H2_R1_H2_R1
