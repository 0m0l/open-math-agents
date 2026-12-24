import OMAReductions.R_oeis_a283273_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a283273.R1.H2.R1.H2.R1 at n = 650 (cases in [501, 650]). -/

namespace OMA.R_oeis_a283273_R1_H2_R1_H2_R1_H2_R1

private theorem exists_501 (hr : 501 % 8 = 2 ∨ 501 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (501 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_502 (hr : 502 % 8 = 2 ∨ 502 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (502 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-13 : ℤ), 18, 3, by norm_num, (-4 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_503 (hr : 503 % 8 = 2 ∨ 503 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (503 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_504 (hr : 504 % 8 = 2 ∨ 504 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (504 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_505 (hr : 505 % 8 = 2 ∨ 505 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (505 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_506 (hr : 506 % 8 = 2 ∨ 506 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (506 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-19 : ℤ), 12, 1, by norm_num, (-2 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_507 (hr : 507 % 8 = 2 ∨ 507 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (507 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_508 (hr : 508 % 8 = 2 ∨ 508 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (508 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_509 (hr : 509 % 8 = 2 ∨ 509 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (509 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_510 (hr : 510 % 8 = 2 ∨ 510 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (510 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨17, (-14 : ℤ), 5, by norm_num, (-2 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_511 (hr : 511 % 8 = 2 ∨ 511 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (511 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_512 (hr : 512 % 8 = 2 ∨ 512 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (512 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_513 (hr : 513 % 8 = 2 ∨ 513 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (513 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_514 (hr : 514 % 8 = 2 ∨ 514 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (514 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨15, 17, 0, by norm_num, (-7 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_515 (hr : 515 % 8 = 2 ∨ 515 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (515 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_516 (hr : 516 % 8 = 2 ∨ 516 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (516 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_517 (hr : 517 % 8 = 2 ∨ 517 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (517 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_518 (hr : 518 % 8 = 2 ∨ 518 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (518 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-15 : ℤ), 17, 2, by norm_num, (-5 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_519 (hr : 519 % 8 = 2 ∨ 519 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (519 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_520 (hr : 520 % 8 = 2 ∨ 520 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (520 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_521 (hr : 521 % 8 = 2 ∨ 521 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (521 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_522 (hr : 522 % 8 = 2 ∨ 522 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (522 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-11 : ℤ), 20, 1, by norm_num, (-4 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_523 (hr : 523 % 8 = 2 ∨ 523 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (523 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_524 (hr : 524 % 8 = 2 ∨ 524 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (524 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_525 (hr : 525 % 8 = 2 ∨ 525 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (525 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_526 (hr : 526 % 8 = 2 ∨ 526 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (526 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨21, (-9 : ℤ), 2, by norm_num, (-3 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_527 (hr : 527 % 8 = 2 ∨ 527 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (527 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_528 (hr : 528 % 8 = 2 ∨ 528 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (528 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_529 (hr : 529 % 8 = 2 ∨ 529 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (529 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_530 (hr : 530 % 8 = 2 ∨ 530 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (530 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-13 : ℤ), 19, 0, by norm_num, (-5 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_531 (hr : 531 % 8 = 2 ∨ 531 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (531 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_532 (hr : 532 % 8 = 2 ∨ 532 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (532 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_533 (hr : 533 % 8 = 2 ∨ 533 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (533 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_534 (hr : 534 % 8 = 2 ∨ 534 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (534 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨5, 22, 5, by norm_num, (-8 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_535 (hr : 535 % 8 = 2 ∨ 535 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (535 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_536 (hr : 536 % 8 = 2 ∨ 536 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (536 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_537 (hr : 537 % 8 = 2 ∨ 537 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (537 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_538 (hr : 538 % 8 = 2 ∨ 538 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (538 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨3, 23, 0, by norm_num, (-7 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_539 (hr : 539 % 8 = 2 ∨ 539 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (539 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_540 (hr : 540 % 8 = 2 ∨ 540 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (540 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_541 (hr : 541 % 8 = 2 ∨ 541 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (541 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_542 (hr : 542 % 8 = 2 ∨ 542 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (542 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-21 : ℤ), 10, 1, by norm_num, (-1 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_543 (hr : 543 % 8 = 2 ∨ 543 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (543 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_544 (hr : 544 % 8 = 2 ∨ 544 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (544 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_545 (hr : 545 % 8 = 2 ∨ 545 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (545 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_546 (hr : 546 % 8 = 2 ∨ 546 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (546 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-17 : ℤ), 16, 1, by norm_num, (-3 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_547 (hr : 547 % 8 = 2 ∨ 547 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (547 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_548 (hr : 548 % 8 = 2 ∨ 548 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (548 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_549 (hr : 549 % 8 = 2 ∨ 549 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (549 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_550 (hr : 550 % 8 = 2 ∨ 550 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (550 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-21 : ℤ), 10, 3, by norm_num, (-2 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_551 (hr : 551 % 8 = 2 ∨ 551 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (551 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_552 (hr : 552 % 8 = 2 ∨ 552 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (552 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_553 (hr : 553 % 8 = 2 ∨ 553 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (553 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_554 (hr : 554 % 8 = 2 ∨ 554 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (554 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-21 : ℤ), 8, 7, by norm_num, (-4 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_555 (hr : 555 % 8 = 2 ∨ 555 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (555 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_556 (hr : 556 % 8 = 2 ∨ 556 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (556 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_557 (hr : 557 % 8 = 2 ∨ 557 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (557 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_558 (hr : 558 % 8 = 2 ∨ 558 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (558 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨19, 14, 1, by norm_num, (-5 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_559 (hr : 559 % 8 = 2 ∨ 559 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (559 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_560 (hr : 560 % 8 = 2 ∨ 560 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (560 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_561 (hr : 561 % 8 = 2 ∨ 561 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (561 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_562 (hr : 562 % 8 = 2 ∨ 562 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (562 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-21 : ℤ), 11, 0, by norm_num, (-1 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_563 (hr : 563 % 8 = 2 ∨ 563 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (563 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_564 (hr : 564 % 8 = 2 ∨ 564 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (564 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_565 (hr : 565 % 8 = 2 ∨ 565 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (565 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_566 (hr : 566 % 8 = 2 ∨ 566 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (566 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨21, 11, 2, by norm_num, (-7 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_567 (hr : 567 % 8 = 2 ∨ 567 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (567 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_568 (hr : 568 % 8 = 2 ∨ 568 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (568 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_569 (hr : 569 % 8 = 2 ∨ 569 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (569 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_570 (hr : 570 % 8 = 2 ∨ 570 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (570 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-20 : ℤ), 13, 1, by norm_num, (-3 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_571 (hr : 571 % 8 = 2 ∨ 571 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (571 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_572 (hr : 572 % 8 = 2 ∨ 572 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (572 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_573 (hr : 573 % 8 = 2 ∨ 573 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (573 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_574 (hr : 574 % 8 = 2 ∨ 574 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (574 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-6 : ℤ), 23, 3, by norm_num, (-7 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_575 (hr : 575 % 8 = 2 ∨ 575 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (575 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_576 (hr : 576 % 8 = 2 ∨ 576 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (576 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_577 (hr : 577 % 8 = 2 ∨ 577 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (577 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_578 (hr : 578 % 8 = 2 ∨ 578 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (578 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨23, (-7 : ℤ), 0, by norm_num, (-3 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_579 (hr : 579 % 8 = 2 ∨ 579 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (579 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_580 (hr : 580 % 8 = 2 ∨ 580 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (580 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_581 (hr : 581 % 8 = 2 ∨ 581 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (581 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_582 (hr : 582 % 8 = 2 ∨ 582 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (582 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-23 : ℤ), 2, 7, by norm_num, (-1 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_583 (hr : 583 % 8 = 2 ∨ 583 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (583 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_584 (hr : 584 % 8 = 2 ∨ 584 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (584 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_585 (hr : 585 % 8 = 2 ∨ 585 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (585 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_586 (hr : 586 % 8 = 2 ∨ 586 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (586 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨19, 15, 0, by norm_num, (-7 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_587 (hr : 587 % 8 = 2 ∨ 587 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (587 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_588 (hr : 588 % 8 = 2 ∨ 588 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (588 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_589 (hr : 589 % 8 = 2 ∨ 589 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (589 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_590 (hr : 590 % 8 = 2 ∨ 590 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (590 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-23 : ℤ), 6, 5, by norm_num, (-2 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_591 (hr : 591 % 8 = 2 ∨ 591 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (591 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_592 (hr : 592 % 8 = 2 ∨ 592 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (592 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_593 (hr : 593 % 8 = 2 ∨ 593 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (593 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_594 (hr : 594 % 8 = 2 ∨ 594 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (594 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨23, 7, 4, by norm_num, (-7 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_595 (hr : 595 % 8 = 2 ∨ 595 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (595 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_596 (hr : 596 % 8 = 2 ∨ 596 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (596 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_597 (hr : 597 % 8 = 2 ∨ 597 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (597 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_598 (hr : 598 % 8 = 2 ∨ 598 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (598 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-11 : ℤ), 21, 6, by norm_num, (-7 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_599 (hr : 599 % 8 = 2 ∨ 599 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (599 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_600 (hr : 600 % 8 = 2 ∨ 600 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (600 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_601 (hr : 601 % 8 = 2 ∨ 601 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (601 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_602 (hr : 602 % 8 = 2 ∨ 602 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (602 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-23 : ℤ), 8, 3, by norm_num, (-1 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_603 (hr : 603 % 8 = 2 ∨ 603 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (603 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_604 (hr : 604 % 8 = 2 ∨ 604 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (604 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_605 (hr : 605 % 8 = 2 ∨ 605 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (605 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_606 (hr : 606 % 8 = 2 ∨ 606 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (606 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-11 : ℤ), 22, 1, by norm_num, (-6 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_607 (hr : 607 % 8 = 2 ∨ 607 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (607 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_608 (hr : 608 % 8 = 2 ∨ 608 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (608 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_609 (hr : 609 % 8 = 2 ∨ 609 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (609 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_610 (hr : 610 % 8 = 2 ∨ 610 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (610 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-21 : ℤ), 12, 5, by norm_num, (-3 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_611 (hr : 611 % 8 = 2 ∨ 611 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (611 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_612 (hr : 612 % 8 = 2 ∨ 612 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (612 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_613 (hr : 613 % 8 = 2 ∨ 613 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (613 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_614 (hr : 614 % 8 = 2 ∨ 614 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (614 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-23 : ℤ), 9, 2, by norm_num, (-1 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_615 (hr : 615 % 8 = 2 ∨ 615 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (615 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_616 (hr : 616 % 8 = 2 ∨ 616 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (616 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_617 (hr : 617 % 8 = 2 ∨ 617 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (617 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_618 (hr : 618 % 8 = 2 ∨ 618 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (618 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-19 : ℤ), 16, 1, by norm_num, (-4 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_619 (hr : 619 % 8 = 2 ∨ 619 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (619 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_620 (hr : 620 % 8 = 2 ∨ 620 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (620 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_621 (hr : 621 % 8 = 2 ∨ 621 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (621 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_622 (hr : 622 % 8 = 2 ∨ 622 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (622 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-18 : ℤ), 17, 3, by norm_num, (-5 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_623 (hr : 623 % 8 = 2 ∨ 623 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (623 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_624 (hr : 624 % 8 = 2 ∨ 624 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (624 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_625 (hr : 625 % 8 = 2 ∨ 625 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (625 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_626 (hr : 626 % 8 = 2 ∨ 626 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (626 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-1 : ℤ), 25, 0, by norm_num, (-7 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_627 (hr : 627 % 8 = 2 ∨ 627 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (627 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_628 (hr : 628 % 8 = 2 ∨ 628 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (628 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_629 (hr : 629 % 8 = 2 ∨ 629 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (629 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_630 (hr : 630 % 8 = 2 ∨ 630 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (630 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-23 : ℤ), 10, 1, by norm_num, 0, Or.inl (by norm_num)⟩
private theorem exists_631 (hr : 631 % 8 = 2 ∨ 631 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (631 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_632 (hr : 632 % 8 = 2 ∨ 632 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (632 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_633 (hr : 633 % 8 = 2 ∨ 633 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (633 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_634 (hr : 634 % 8 = 2 ∨ 634 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (634 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-7 : ℤ), 24, 3, by norm_num, (-5 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_635 (hr : 635 % 8 = 2 ∨ 635 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (635 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_636 (hr : 636 % 8 = 2 ∨ 636 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (636 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_637 (hr : 637 % 8 = 2 ∨ 637 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (637 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_638 (hr : 638 % 8 = 2 ∨ 638 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (638 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨25, (-3 : ℤ), 2, by norm_num, (-5 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_639 (hr : 639 % 8 = 2 ∨ 639 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (639 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_640 (hr : 640 % 8 = 2 ∨ 640 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (640 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_641 (hr : 641 % 8 = 2 ∨ 641 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (641 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_642 (hr : 642 % 8 = 2 ∨ 642 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (642 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-4 : ℤ), 25, 1, by norm_num, (-7 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_643 (hr : 643 % 8 = 2 ∨ 643 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (643 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_644 (hr : 644 % 8 = 2 ∨ 644 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (644 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_645 (hr : 645 % 8 = 2 ∨ 645 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (645 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_646 (hr : 646 % 8 = 2 ∨ 646 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (646 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-21 : ℤ), 14, 3, by norm_num, (-4 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_647 (hr : 647 % 8 = 2 ∨ 647 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (647 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_648 (hr : 648 % 8 = 2 ∨ 648 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (648 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_649 (hr : 649 % 8 = 2 ∨ 649 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (649 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  have _ := hr; (by omega)
private theorem exists_650 (hr : 650 % 8 = 2 ∨ 650 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (650 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨23, (-11 : ℤ), 0, by norm_num, (-1 : ℤ), Or.inl (by norm_num)⟩

private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (h0 : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
  interval_cases n
  · exact exists_501 h0
  · exact exists_502 h0
  · exact exists_503 h0
  · exact exists_504 h0
  · exact exists_505 h0
  · exact exists_506 h0
  · exact exists_507 h0
  · exact exists_508 h0
  · exact exists_509 h0
  · exact exists_510 h0
  · exact exists_511 h0
  · exact exists_512 h0
  · exact exists_513 h0
  · exact exists_514 h0
  · exact exists_515 h0
  · exact exists_516 h0
  · exact exists_517 h0
  · exact exists_518 h0
  · exact exists_519 h0
  · exact exists_520 h0
  · exact exists_521 h0
  · exact exists_522 h0
  · exact exists_523 h0
  · exact exists_524 h0
  · exact exists_525 h0
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) (h0 : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
  interval_cases n
  · exact exists_526 h0
  · exact exists_527 h0
  · exact exists_528 h0
  · exact exists_529 h0
  · exact exists_530 h0
  · exact exists_531 h0
  · exact exists_532 h0
  · exact exists_533 h0
  · exact exists_534 h0
  · exact exists_535 h0
  · exact exists_536 h0
  · exact exists_537 h0
  · exact exists_538 h0
  · exact exists_539 h0
  · exact exists_540 h0
  · exact exists_541 h0
  · exact exists_542 h0
  · exact exists_543 h0
  · exact exists_544 h0
  · exact exists_545 h0
  · exact exists_546 h0
  · exact exists_547 h0
  · exact exists_548 h0
  · exact exists_549 h0
  · exact exists_550 h0
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
  interval_cases n
  · exact exists_551 h0
  · exact exists_552 h0
  · exact exists_553 h0
  · exact exists_554 h0
  · exact exists_555 h0
  · exact exists_556 h0
  · exact exists_557 h0
  · exact exists_558 h0
  · exact exists_559 h0
  · exact exists_560 h0
  · exact exists_561 h0
  · exact exists_562 h0
  · exact exists_563 h0
  · exact exists_564 h0
  · exact exists_565 h0
  · exact exists_566 h0
  · exact exists_567 h0
  · exact exists_568 h0
  · exact exists_569 h0
  · exact exists_570 h0
  · exact exists_571 h0
  · exact exists_572 h0
  · exact exists_573 h0
  · exact exists_574 h0
  · exact exists_575 h0
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
  interval_cases n
  · exact exists_576 h0
  · exact exists_577 h0
  · exact exists_578 h0
  · exact exists_579 h0
  · exact exists_580 h0
  · exact exists_581 h0
  · exact exists_582 h0
  · exact exists_583 h0
  · exact exists_584 h0
  · exact exists_585 h0
  · exact exists_586 h0
  · exact exists_587 h0
  · exact exists_588 h0
  · exact exists_589 h0
  · exact exists_590 h0
  · exact exists_591 h0
  · exact exists_592 h0
  · exact exists_593 h0
  · exact exists_594 h0
  · exact exists_595 h0
  · exact exists_596 h0
  · exact exists_597 h0
  · exact exists_598 h0
  · exact exists_599 h0
  · exact exists_600 h0
private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
  interval_cases n
  · exact exists_601 h0
  · exact exists_602 h0
  · exact exists_603 h0
  · exact exists_604 h0
  · exact exists_605 h0
  · exact exists_606 h0
  · exact exists_607 h0
  · exact exists_608 h0
  · exact exists_609 h0
  · exact exists_610 h0
  · exact exists_611 h0
  · exact exists_612 h0
  · exact exists_613 h0
  · exact exists_614 h0
  · exact exists_615 h0
  · exact exists_616 h0
  · exact exists_617 h0
  · exact exists_618 h0
  · exact exists_619 h0
  · exact exists_620 h0
  · exact exists_621 h0
  · exact exists_622 h0
  · exact exists_623 h0
  · exact exists_624 h0
  · exact exists_625 h0
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
  interval_cases n
  · exact exists_626 h0
  · exact exists_627 h0
  · exact exists_628 h0
  · exact exists_629 h0
  · exact exists_630 h0
  · exact exists_631 h0
  · exact exists_632 h0
  · exact exists_633 h0
  · exact exists_634 h0
  · exact exists_635 h0
  · exact exists_636 h0
  · exact exists_637 h0
  · exact exists_638 h0
  · exact exists_639 h0
  · exact exists_640 h0
  · exact exists_641 h0
  · exact exists_642 h0
  · exact exists_643 h0
  · exact exists_644 h0
  · exact exists_645 h0
  · exact exists_646 h0
  · exact exists_647 h0
  · exact exists_648 h0
  · exact exists_649 h0
  · exact exists_650 h0

private theorem of_range (n : ℕ) (hlo : 501 ≤ n) (hN : n ≤ 650) (h0 : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact block_501_525 n hlo (Nat.lt_succ_iff.mp h526) h0
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact block_526_550 n h526 (Nat.lt_succ_iff.mp h551) h0
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n h551 (Nat.lt_succ_iff.mp h576) h0
  rcases Nat.lt_or_ge n 601 with h601 | h601
  · exact block_576_600 n h576 (Nat.lt_succ_iff.mp h601) h0
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n h601 (Nat.lt_succ_iff.mp h626) h0
  exact block_626_650 n h626 hN h0

def H1 : Prop := ∀ n : ℕ, 500 < n → n ≤ 650 → n % 8 = 2 ∨ n % 8 = 6 → ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2

def H2 : Prop := ∀ n : ℕ, 650 < n → n % 8 = 2 ∨ n % 8 = 6 → ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 501 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a283273_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 650
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a283273_R1_H2_R1_H2_R1_H2_R1
