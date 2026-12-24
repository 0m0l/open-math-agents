import OMAReductions.R_oeis_a306513_R1_H2_R2_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a306513.R1.H2.R2.H2.R1 at n = 650 (cases in [501, 650]). -/

namespace OMA.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1

private theorem exists_501 (he : Even 501) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 501 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 501 + 2 ∧ (p ≠ q ∨ (501 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_502 (he : Even 502) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 502 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 502 + 2 ∧ (p ≠ q ∨ (502 + 1).Prime)) :=
  Or.inl ⟨23, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 (he : Even 503) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 503 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 503 + 2 ∧ (p ≠ q ∨ (503 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_504 (he : Even 504) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 504 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 504 + 2 ∧ (p ≠ q ∨ (504 + 1).Prime)) :=
  Or.inl ⟨13, 997, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 (he : Even 505) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 505 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 505 + 2 ∧ (p ≠ q ∨ (505 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_506 (he : Even 506) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 506 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 506 + 2 ∧ (p ≠ q ∨ (506 + 1).Prime)) :=
  Or.inl ⟨5, 1009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 (he : Even 507) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 507 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 507 + 2 ∧ (p ≠ q ∨ (507 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_508 (he : Even 508) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 508 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 508 + 2 ∧ (p ≠ q ∨ (508 + 1).Prime)) :=
  Or.inl ⟨5, 1013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 (he : Even 509) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 509 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 509 + 2 ∧ (p ≠ q ∨ (509 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_510 (he : Even 510) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 510 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 510 + 2 ∧ (p ≠ q ∨ (510 + 1).Prime)) :=
  Or.inl ⟨3, 1019, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 (he : Even 511) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 511 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 511 + 2 ∧ (p ≠ q ∨ (511 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_512 (he : Even 512) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 512 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 512 + 2 ∧ (p ≠ q ∨ (512 + 1).Prime)) :=
  Or.inl ⟨5, 1021, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 (he : Even 513) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 513 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 513 + 2 ∧ (p ≠ q ∨ (513 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_514 (he : Even 514) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 514 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 514 + 2 ∧ (p ≠ q ∨ (514 + 1).Prime)) :=
  Or.inl ⟨11, 1019, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 (he : Even 515) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 515 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 515 + 2 ∧ (p ≠ q ∨ (515 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_516 (he : Even 516) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 516 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 516 + 2 ∧ (p ≠ q ∨ (516 + 1).Prime)) :=
  Or.inl ⟨3, 1031, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 (he : Even 517) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 517 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 517 + 2 ∧ (p ≠ q ∨ (517 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_518 (he : Even 518) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 518 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 518 + 2 ∧ (p ≠ q ∨ (518 + 1).Prime)) :=
  Or.inl ⟨5, 1033, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 (he : Even 519) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 519 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 519 + 2 ∧ (p ≠ q ∨ (519 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_520 (he : Even 520) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 520 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 520 + 2 ∧ (p ≠ q ∨ (520 + 1).Prime)) :=
  Or.inl ⟨3, 1039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 (he : Even 521) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 521 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 521 + 2 ∧ (p ≠ q ∨ (521 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_522 (he : Even 522) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 522 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 522 + 2 ∧ (p ≠ q ∨ (522 + 1).Prime)) :=
  Or.inl ⟨7, 1039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 (he : Even 523) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 523 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 523 + 2 ∧ (p ≠ q ∨ (523 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_524 (he : Even 524) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 524 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 524 + 2 ∧ (p ≠ q ∨ (524 + 1).Prime)) :=
  Or.inl ⟨11, 1039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 (he : Even 525) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 525 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 525 + 2 ∧ (p ≠ q ∨ (525 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_526 (he : Even 526) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 526 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 526 + 2 ∧ (p ≠ q ∨ (526 + 1).Prime)) :=
  Or.inl ⟨3, 1051, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 (he : Even 527) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 527 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 527 + 2 ∧ (p ≠ q ∨ (527 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_528 (he : Even 528) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 528 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 528 + 2 ∧ (p ≠ q ∨ (528 + 1).Prime)) :=
  Or.inl ⟨7, 1051, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 (he : Even 529) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 529 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 529 + 2 ∧ (p ≠ q ∨ (529 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_530 (he : Even 530) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 530 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 530 + 2 ∧ (p ≠ q ∨ (530 + 1).Prime)) :=
  Or.inl ⟨11, 1051, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 (he : Even 531) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 531 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 531 + 2 ∧ (p ≠ q ∨ (531 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_532 (he : Even 532) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 532 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 532 + 2 ∧ (p ≠ q ∨ (532 + 1).Prime)) :=
  Or.inl ⟨3, 1063, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 (he : Even 533) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 533 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 533 + 2 ∧ (p ≠ q ∨ (533 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_534 (he : Even 534) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 534 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 534 + 2 ∧ (p ≠ q ∨ (534 + 1).Prime)) :=
  Or.inl ⟨7, 1063, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 (he : Even 535) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 535 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 535 + 2 ∧ (p ≠ q ∨ (535 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_536 (he : Even 536) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 536 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 536 + 2 ∧ (p ≠ q ∨ (536 + 1).Prime)) :=
  Or.inl ⟨5, 1069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 (he : Even 537) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 537 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 537 + 2 ∧ (p ≠ q ∨ (537 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_538 (he : Even 538) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 538 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 538 + 2 ∧ (p ≠ q ∨ (538 + 1).Prime)) :=
  Or.inl ⟨17, 1061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 (he : Even 539) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 539 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 539 + 2 ∧ (p ≠ q ∨ (539 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_540 (he : Even 540) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 540 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 540 + 2 ∧ (p ≠ q ∨ (540 + 1).Prime)) :=
  Or.inl ⟨13, 1069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 (he : Even 541) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 541 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 541 + 2 ∧ (p ≠ q ∨ (541 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_542 (he : Even 542) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 542 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 542 + 2 ∧ (p ≠ q ∨ (542 + 1).Prime)) :=
  Or.inl ⟨17, 1069, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 (he : Even 543) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 543 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 543 + 2 ∧ (p ≠ q ∨ (543 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_544 (he : Even 544) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 544 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 544 + 2 ∧ (p ≠ q ∨ (544 + 1).Prime)) :=
  Or.inl ⟨3, 1087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 (he : Even 545) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 545 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 545 + 2 ∧ (p ≠ q ∨ (545 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_546 (he : Even 546) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 546 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 546 + 2 ∧ (p ≠ q ∨ (546 + 1).Prime)) :=
  Or.inl ⟨3, 1091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 (he : Even 547) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 547 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 547 + 2 ∧ (p ≠ q ∨ (547 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_548 (he : Even 548) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 548 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 548 + 2 ∧ (p ≠ q ∨ (548 + 1).Prime)) :=
  Or.inl ⟨5, 1093, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 (he : Even 549) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 549 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 549 + 2 ∧ (p ≠ q ∨ (549 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_550 (he : Even 550) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 550 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 550 + 2 ∧ (p ≠ q ∨ (550 + 1).Prime)) :=
  Or.inl ⟨5, 1097, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 (he : Even 551) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 551 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 551 + 2 ∧ (p ≠ q ∨ (551 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_552 (he : Even 552) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 552 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 552 + 2 ∧ (p ≠ q ∨ (552 + 1).Prime)) :=
  Or.inl ⟨3, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 (he : Even 553) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 553 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 553 + 2 ∧ (p ≠ q ∨ (553 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_554 (he : Even 554) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 554 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 554 + 2 ∧ (p ≠ q ∨ (554 + 1).Prime)) :=
  Or.inl ⟨7, 1103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 (he : Even 555) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 555 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 555 + 2 ∧ (p ≠ q ∨ (555 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_556 (he : Even 556) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 556 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 556 + 2 ∧ (p ≠ q ∨ (556 + 1).Prime)) :=
  Or.inl ⟨5, 1109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 (he : Even 557) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 557 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 557 + 2 ∧ (p ≠ q ∨ (557 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_558 (he : Even 558) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 558 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 558 + 2 ∧ (p ≠ q ∨ (558 + 1).Prime)) :=
  Or.inl ⟨31, 1087, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 (he : Even 559) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 559 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 559 + 2 ∧ (p ≠ q ∨ (559 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_560 (he : Even 560) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 560 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 560 + 2 ∧ (p ≠ q ∨ (560 + 1).Prime)) :=
  Or.inl ⟨5, 1117, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 (he : Even 561) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 561 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 561 + 2 ∧ (p ≠ q ∨ (561 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_562 (he : Even 562) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 562 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 562 + 2 ∧ (p ≠ q ∨ (562 + 1).Prime)) :=
  Or.inl ⟨3, 1123, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 (he : Even 563) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 563 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 563 + 2 ∧ (p ≠ q ∨ (563 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_564 (he : Even 564) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 564 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 564 + 2 ∧ (p ≠ q ∨ (564 + 1).Prime)) :=
  Or.inl ⟨7, 1123, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 (he : Even 565) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 565 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 565 + 2 ∧ (p ≠ q ∨ (565 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_566 (he : Even 566) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 566 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 566 + 2 ∧ (p ≠ q ∨ (566 + 1).Prime)) :=
  Or.inl ⟨5, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 (he : Even 567) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 567 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 567 + 2 ∧ (p ≠ q ∨ (567 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_568 (he : Even 568) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 568 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 568 + 2 ∧ (p ≠ q ∨ (568 + 1).Prime)) :=
  Or.inl ⟨29, 1109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 (he : Even 569) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 569 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 569 + 2 ∧ (p ≠ q ∨ (569 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_570 (he : Even 570) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 570 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 570 + 2 ∧ (p ≠ q ∨ (570 + 1).Prime)) :=
  Or.inl ⟨13, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 (he : Even 571) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 571 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 571 + 2 ∧ (p ≠ q ∨ (571 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_572 (he : Even 572) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 572 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 572 + 2 ∧ (p ≠ q ∨ (572 + 1).Prime)) :=
  Or.inl ⟨17, 1129, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 (he : Even 573) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 573 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 573 + 2 ∧ (p ≠ q ∨ (573 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_574 (he : Even 574) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 574 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 574 + 2 ∧ (p ≠ q ∨ (574 + 1).Prime)) :=
  Or.inl ⟨41, 1109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 (he : Even 575) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 575 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 575 + 2 ∧ (p ≠ q ∨ (575 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_576 (he : Even 576) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 576 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 576 + 2 ∧ (p ≠ q ∨ (576 + 1).Prime)) :=
  Or.inl ⟨3, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_577 (he : Even 577) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 577 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 577 + 2 ∧ (p ≠ q ∨ (577 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_578 (he : Even 578) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 578 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 578 + 2 ∧ (p ≠ q ∨ (578 + 1).Prime)) :=
  Or.inl ⟨5, 1153, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 (he : Even 579) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 579 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 579 + 2 ∧ (p ≠ q ∨ (579 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_580 (he : Even 580) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 580 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 580 + 2 ∧ (p ≠ q ∨ (580 + 1).Prime)) :=
  Or.inl ⟨11, 1151, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 (he : Even 581) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 581 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 581 + 2 ∧ (p ≠ q ∨ (581 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_582 (he : Even 582) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 582 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 582 + 2 ∧ (p ≠ q ∨ (582 + 1).Prime)) :=
  Or.inl ⟨3, 1163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 (he : Even 583) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 583 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 583 + 2 ∧ (p ≠ q ∨ (583 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_584 (he : Even 584) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 584 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 584 + 2 ∧ (p ≠ q ∨ (584 + 1).Prime)) :=
  Or.inl ⟨7, 1163, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 (he : Even 585) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 585 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 585 + 2 ∧ (p ≠ q ∨ (585 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_586 (he : Even 586) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 586 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 586 + 2 ∧ (p ≠ q ∨ (586 + 1).Prime)) :=
  Or.inl ⟨3, 1171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 (he : Even 587) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 587 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 587 + 2 ∧ (p ≠ q ∨ (587 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_588 (he : Even 588) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 588 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 588 + 2 ∧ (p ≠ q ∨ (588 + 1).Prime)) :=
  Or.inl ⟨7, 1171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 (he : Even 589) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 589 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 589 + 2 ∧ (p ≠ q ∨ (589 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_590 (he : Even 590) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 590 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 590 + 2 ∧ (p ≠ q ∨ (590 + 1).Prime)) :=
  Or.inl ⟨11, 1171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 (he : Even 591) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 591 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 591 + 2 ∧ (p ≠ q ∨ (591 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_592 (he : Even 592) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 592 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 592 + 2 ∧ (p ≠ q ∨ (592 + 1).Prime)) :=
  Or.inl ⟨5, 1181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 (he : Even 593) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 593 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 593 + 2 ∧ (p ≠ q ∨ (593 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_594 (he : Even 594) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 594 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 594 + 2 ∧ (p ≠ q ∨ (594 + 1).Prime)) :=
  Or.inl ⟨3, 1187, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 (he : Even 595) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 595 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 595 + 2 ∧ (p ≠ q ∨ (595 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_596 (he : Even 596) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 596 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 596 + 2 ∧ (p ≠ q ∨ (596 + 1).Prime)) :=
  Or.inl ⟨7, 1187, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 (he : Even 597) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 597 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 597 + 2 ∧ (p ≠ q ∨ (597 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_598 (he : Even 598) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 598 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 598 + 2 ∧ (p ≠ q ∨ (598 + 1).Prime)) :=
  Or.inl ⟨5, 1193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 (he : Even 599) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 599 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 599 + 2 ∧ (p ≠ q ∨ (599 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_600 (he : Even 600) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 600 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 600 + 2 ∧ (p ≠ q ∨ (600 + 1).Prime)) :=
  Or.inl ⟨31, 1171, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_601 (he : Even 601) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 601 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 601 + 2 ∧ (p ≠ q ∨ (601 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_602 (he : Even 602) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 602 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 602 + 2 ∧ (p ≠ q ∨ (602 + 1).Prime)) :=
  Or.inl ⟨5, 1201, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 (he : Even 603) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 603 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 603 + 2 ∧ (p ≠ q ∨ (603 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_604 (he : Even 604) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 604 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 604 + 2 ∧ (p ≠ q ∨ (604 + 1).Prime)) :=
  Or.inl ⟨17, 1193, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 (he : Even 605) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 605 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 605 + 2 ∧ (p ≠ q ∨ (605 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_606 (he : Even 606) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 606 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 606 + 2 ∧ (p ≠ q ∨ (606 + 1).Prime)) :=
  Or.inl ⟨13, 1201, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 (he : Even 607) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 607 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 607 + 2 ∧ (p ≠ q ∨ (607 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_608 (he : Even 608) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 608 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 608 + 2 ∧ (p ≠ q ∨ (608 + 1).Prime)) :=
  Or.inl ⟨5, 1213, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 (he : Even 609) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 609 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 609 + 2 ∧ (p ≠ q ∨ (609 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_610 (he : Even 610) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 610 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 610 + 2 ∧ (p ≠ q ∨ (610 + 1).Prime)) :=
  Or.inl ⟨5, 1217, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 (he : Even 611) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 611 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 611 + 2 ∧ (p ≠ q ∨ (611 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_612 (he : Even 612) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 612 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 612 + 2 ∧ (p ≠ q ∨ (612 + 1).Prime)) :=
  Or.inl ⟨3, 1223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 (he : Even 613) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 613 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 613 + 2 ∧ (p ≠ q ∨ (613 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_614 (he : Even 614) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 614 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 614 + 2 ∧ (p ≠ q ∨ (614 + 1).Prime)) :=
  Or.inl ⟨7, 1223, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 (he : Even 615) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 615 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 615 + 2 ∧ (p ≠ q ∨ (615 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_616 (he : Even 616) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 616 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 616 + 2 ∧ (p ≠ q ∨ (616 + 1).Prime)) :=
  Or.inl ⟨3, 1231, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 (he : Even 617) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 617 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 617 + 2 ∧ (p ≠ q ∨ (617 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_618 (he : Even 618) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 618 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 618 + 2 ∧ (p ≠ q ∨ (618 + 1).Prime)) :=
  Or.inl ⟨7, 1231, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 (he : Even 619) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 619 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 619 + 2 ∧ (p ≠ q ∨ (619 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_620 (he : Even 620) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 620 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 620 + 2 ∧ (p ≠ q ∨ (620 + 1).Prime)) :=
  Or.inl ⟨5, 1237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 (he : Even 621) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 621 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 621 + 2 ∧ (p ≠ q ∨ (621 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_622 (he : Even 622) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 622 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 622 + 2 ∧ (p ≠ q ∨ (622 + 1).Prime)) :=
  Or.inl ⟨17, 1229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 (he : Even 623) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 623 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 623 + 2 ∧ (p ≠ q ∨ (623 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_624 (he : Even 624) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 624 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 624 + 2 ∧ (p ≠ q ∨ (624 + 1).Prime)) :=
  Or.inl ⟨13, 1237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_625 (he : Even 625) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 625 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 625 + 2 ∧ (p ≠ q ∨ (625 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_626 (he : Even 626) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 626 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 626 + 2 ∧ (p ≠ q ∨ (626 + 1).Prime)) :=
  Or.inl ⟨5, 1249, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 (he : Even 627) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 627 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 627 + 2 ∧ (p ≠ q ∨ (627 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_628 (he : Even 628) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 628 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 628 + 2 ∧ (p ≠ q ∨ (628 + 1).Prime)) :=
  Or.inl ⟨29, 1229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 (he : Even 629) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 629 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 629 + 2 ∧ (p ≠ q ∨ (629 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_630 (he : Even 630) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 630 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 630 + 2 ∧ (p ≠ q ∨ (630 + 1).Prime)) :=
  Or.inl ⟨3, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 (he : Even 631) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 631 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 631 + 2 ∧ (p ≠ q ∨ (631 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_632 (he : Even 632) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 632 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 632 + 2 ∧ (p ≠ q ∨ (632 + 1).Prime)) :=
  Or.inl ⟨7, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 (he : Even 633) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 633 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 633 + 2 ∧ (p ≠ q ∨ (633 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_634 (he : Even 634) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 634 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 634 + 2 ∧ (p ≠ q ∨ (634 + 1).Prime)) :=
  Or.inl ⟨11, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 (he : Even 635) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 635 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 635 + 2 ∧ (p ≠ q ∨ (635 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_636 (he : Even 636) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 636 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 636 + 2 ∧ (p ≠ q ∨ (636 + 1).Prime)) :=
  Or.inl ⟨37, 1237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 (he : Even 637) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 637 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 637 + 2 ∧ (p ≠ q ∨ (637 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_638 (he : Even 638) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 638 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 638 + 2 ∧ (p ≠ q ∨ (638 + 1).Prime)) :=
  Or.inl ⟨19, 1259, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 (he : Even 639) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 639 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 639 + 2 ∧ (p ≠ q ∨ (639 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_640 (he : Even 640) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 640 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 640 + 2 ∧ (p ≠ q ∨ (640 + 1).Prime)) :=
  Or.inl ⟨3, 1279, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_641 (he : Even 641) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 641 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 641 + 2 ∧ (p ≠ q ∨ (641 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_642 (he : Even 642) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 642 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 642 + 2 ∧ (p ≠ q ∨ (642 + 1).Prime)) :=
  Or.inl ⟨3, 1283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 (he : Even 643) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 643 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 643 + 2 ∧ (p ≠ q ∨ (643 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_644 (he : Even 644) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 644 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 644 + 2 ∧ (p ≠ q ∨ (644 + 1).Prime)) :=
  Or.inl ⟨7, 1283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 (he : Even 645) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 645 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 645 + 2 ∧ (p ≠ q ∨ (645 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_646 (he : Even 646) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 646 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 646 + 2 ∧ (p ≠ q ∨ (646 + 1).Prime)) :=
  Or.inl ⟨3, 1291, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 (he : Even 647) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 647 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 647 + 2 ∧ (p ≠ q ∨ (647 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_648 (he : Even 648) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 648 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 648 + 2 ∧ (p ≠ q ∨ (648 + 1).Prime)) :=
  Or.inl ⟨7, 1291, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_649 (he : Even 649) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 649 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 649 + 2 ∧ (p ≠ q ∨ (649 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_650 (he : Even 650) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 650 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 650 + 2 ∧ (p ≠ q ∨ (650 + 1).Prime)) :=
  Or.inl ⟨5, 1297, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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
private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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

private theorem of_range (n : ℕ) (hlo : 501 ≤ n) (hN : n ≤ 650) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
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

def H1 : Prop := ∀ n : ℕ, 500 < n → n ≤ 650 → Even n → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime))

def H2 : Prop := ∀ n : ℕ, 650 < n → Even n → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime))

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 501 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a306513_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 650
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1
