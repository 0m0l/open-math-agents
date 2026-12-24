import OMAReductions.R_oeis_a187808_R2
import Mathlib

/-
  Every n with 500 < n ≤ 640 has a n > 0, and (since none of the listed
  exceptions lie in this range) a k with 0 < k < n such that 2k-3, 2k+3,
  n(n-k)-1 and n(n+k)-1 are all prime. The leftover is the same pair of
  claims for every n > 640.
-/

namespace OMA.R_oeis_a187808_R2_H2_R1

open OMA.S_oeis_a187808

private theorem pos_of_wit {n k : ℕ}
    (_h0 : 0 < k) (hk : k < n)
    (_h1 : Nat.Prime (2 * k - 3)) (h2 : Nat.Prime (2 * k + 3))
    (h3 : Nat.Prime (n * (n - k) - 1)) (h4 : Nat.Prime (n * (n + k) - 1)) :
    0 < a n := by
  unfold a
  refine Finset.card_pos.mpr ⟨k, ?_⟩
  simp [Finset.mem_filter, Finset.mem_range]
  exact ⟨hk, h2, h3, h4⟩

private theorem exists_501 :
    ∃ k : ℕ, 0 < k ∧ k < 501 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (501 * (501 - k) - 1) ∧ Nat.Prime (501 * (501 + k) - 1) := by
  refine ⟨17, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 :
    ∃ k : ℕ, 0 < k ∧ k < 502 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (502 * (502 - k) - 1) ∧ Nat.Prime (502 * (502 + k) - 1) := by
  refine ⟨22, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_503 :
    ∃ k : ℕ, 0 < k ∧ k < 503 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (503 * (503 - k) - 1) ∧ Nat.Prime (503 * (503 + k) - 1) := by
  refine ⟨13, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 :
    ∃ k : ℕ, 0 < k ∧ k < 504 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (504 * (504 - k) - 1) ∧ Nat.Prime (504 * (504 + k) - 1) := by
  refine ⟨272, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_505 :
    ∃ k : ℕ, 0 < k ∧ k < 505 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (505 * (505 - k) - 1) ∧ Nat.Prime (505 * (505 + k) - 1) := by
  refine ⟨17, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 :
    ∃ k : ℕ, 0 < k ∧ k < 506 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (506 * (506 - k) - 1) ∧ Nat.Prime (506 * (506 + k) - 1) := by
  refine ⟨17, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_507 :
    ∃ k : ℕ, 0 < k ∧ k < 507 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (507 * (507 - k) - 1) ∧ Nat.Prime (507 * (507 + k) - 1) := by
  refine ⟨175, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 :
    ∃ k : ℕ, 0 < k ∧ k < 508 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (508 * (508 - k) - 1) ∧ Nat.Prime (508 * (508 + k) - 1) := by
  refine ⟨8, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_509 :
    ∃ k : ℕ, 0 < k ∧ k < 509 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (509 * (509 - k) - 1) ∧ Nat.Prime (509 * (509 + k) - 1) := by
  refine ⟨7, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 :
    ∃ k : ℕ, 0 < k ∧ k < 510 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (510 * (510 - k) - 1) ∧ Nat.Prime (510 * (510 + k) - 1) := by
  refine ⟨8, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_511 :
    ∃ k : ℕ, 0 < k ∧ k < 511 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (511 * (511 - k) - 1) ∧ Nat.Prime (511 * (511 + k) - 1) := by
  refine ⟨43, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 :
    ∃ k : ℕ, 0 < k ∧ k < 512 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (512 * (512 - k) - 1) ∧ Nat.Prime (512 * (512 + k) - 1) := by
  refine ⟨20, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_513 :
    ∃ k : ℕ, 0 < k ∧ k < 513 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (513 * (513 - k) - 1) ∧ Nat.Prime (513 * (513 + k) - 1) := by
  refine ⟨7, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 :
    ∃ k : ℕ, 0 < k ∧ k < 514 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (514 * (514 - k) - 1) ∧ Nat.Prime (514 * (514 + k) - 1) := by
  refine ⟨17, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_515 :
    ∃ k : ℕ, 0 < k ∧ k < 515 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (515 * (515 - k) - 1) ∧ Nat.Prime (515 * (515 + k) - 1) := by
  refine ⟨17, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 :
    ∃ k : ℕ, 0 < k ∧ k < 516 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (516 * (516 - k) - 1) ∧ Nat.Prime (516 * (516 + k) - 1) := by
  refine ⟨52, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_517 :
    ∃ k : ℕ, 0 < k ∧ k < 517 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (517 * (517 - k) - 1) ∧ Nat.Prime (517 * (517 + k) - 1) := by
  refine ⟨127, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 :
    ∃ k : ℕ, 0 < k ∧ k < 518 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (518 * (518 - k) - 1) ∧ Nat.Prime (518 * (518 + k) - 1) := by
  refine ⟨28, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_519 :
    ∃ k : ℕ, 0 < k ∧ k < 519 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (519 * (519 - k) - 1) ∧ Nat.Prime (519 * (519 + k) - 1) := by
  refine ⟨113, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 :
    ∃ k : ℕ, 0 < k ∧ k < 520 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (520 * (520 - k) - 1) ∧ Nat.Prime (520 * (520 + k) - 1) := by
  refine ⟨22, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_521 :
    ∃ k : ℕ, 0 < k ∧ k < 521 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (521 * (521 - k) - 1) ∧ Nat.Prime (521 * (521 + k) - 1) := by
  refine ⟨17, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 :
    ∃ k : ℕ, 0 < k ∧ k < 522 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (522 * (522 - k) - 1) ∧ Nat.Prime (522 * (522 + k) - 1) := by
  refine ⟨17, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_523 :
    ∃ k : ℕ, 0 < k ∧ k < 523 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (523 * (523 - k) - 1) ∧ Nat.Prime (523 * (523 + k) - 1) := by
  refine ⟨115, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 :
    ∃ k : ℕ, 0 < k ∧ k < 524 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (524 * (524 - k) - 1) ∧ Nat.Prime (524 * (524 + k) - 1) := by
  refine ⟨22, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_525 :
    ∃ k : ℕ, 0 < k ∧ k < 525 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (525 * (525 - k) - 1) ∧ Nat.Prime (525 * (525 + k) - 1) := by
  refine ⟨35, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 :
    ∃ k : ℕ, 0 < k ∧ k < 526 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (526 * (526 - k) - 1) ∧ Nat.Prime (526 * (526 + k) - 1) := by
  refine ⟨38, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_527 :
    ∃ k : ℕ, 0 < k ∧ k < 527 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (527 * (527 - k) - 1) ∧ Nat.Prime (527 * (527 + k) - 1) := by
  refine ⟨67, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 :
    ∃ k : ℕ, 0 < k ∧ k < 528 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (528 * (528 - k) - 1) ∧ Nat.Prime (528 * (528 + k) - 1) := by
  refine ⟨22, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_529 :
    ∃ k : ℕ, 0 < k ∧ k < 529 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (529 * (529 - k) - 1) ∧ Nat.Prime (529 * (529 + k) - 1) := by
  refine ⟨43, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 :
    ∃ k : ℕ, 0 < k ∧ k < 530 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (530 * (530 - k) - 1) ∧ Nat.Prime (530 * (530 + k) - 1) := by
  refine ⟨10, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_531 :
    ∃ k : ℕ, 0 < k ∧ k < 531 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (531 * (531 - k) - 1) ∧ Nat.Prime (531 * (531 + k) - 1) := by
  refine ⟨17, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 :
    ∃ k : ℕ, 0 < k ∧ k < 532 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (532 * (532 - k) - 1) ∧ Nat.Prime (532 * (532 + k) - 1) := by
  refine ⟨8, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_533 :
    ∃ k : ℕ, 0 < k ∧ k < 533 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (533 * (533 - k) - 1) ∧ Nat.Prime (533 * (533 + k) - 1) := by
  refine ⟨5, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 :
    ∃ k : ℕ, 0 < k ∧ k < 534 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (534 * (534 - k) - 1) ∧ Nat.Prime (534 * (534 + k) - 1) := by
  refine ⟨43, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_535 :
    ∃ k : ℕ, 0 < k ∧ k < 535 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (535 * (535 - k) - 1) ∧ Nat.Prime (535 * (535 + k) - 1) := by
  refine ⟨13, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 :
    ∃ k : ℕ, 0 < k ∧ k < 536 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (536 * (536 - k) - 1) ∧ Nat.Prime (536 * (536 + k) - 1) := by
  refine ⟨4, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_537 :
    ∃ k : ℕ, 0 < k ∧ k < 537 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (537 * (537 - k) - 1) ∧ Nat.Prime (537 * (537 + k) - 1) := by
  refine ⟨25, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 :
    ∃ k : ℕ, 0 < k ∧ k < 538 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (538 * (538 - k) - 1) ∧ Nat.Prime (538 * (538 + k) - 1) := by
  refine ⟨5, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_539 :
    ∃ k : ℕ, 0 < k ∧ k < 539 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (539 * (539 - k) - 1) ∧ Nat.Prime (539 * (539 + k) - 1) := by
  refine ⟨17, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 :
    ∃ k : ℕ, 0 < k ∧ k < 540 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (540 * (540 - k) - 1) ∧ Nat.Prime (540 * (540 + k) - 1) := by
  refine ⟨52, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_541 :
    ∃ k : ℕ, 0 < k ∧ k < 541 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (541 * (541 - k) - 1) ∧ Nat.Prime (541 * (541 + k) - 1) := by
  refine ⟨113, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 :
    ∃ k : ℕ, 0 < k ∧ k < 542 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (542 * (542 - k) - 1) ∧ Nat.Prime (542 * (542 + k) - 1) := by
  refine ⟨52, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_543 :
    ∃ k : ℕ, 0 < k ∧ k < 543 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (543 * (543 - k) - 1) ∧ Nat.Prime (543 * (543 + k) - 1) := by
  refine ⟨13, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 :
    ∃ k : ℕ, 0 < k ∧ k < 544 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (544 * (544 - k) - 1) ∧ Nat.Prime (544 * (544 + k) - 1) := by
  refine ⟨52, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_545 :
    ∃ k : ℕ, 0 < k ∧ k < 545 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (545 * (545 - k) - 1) ∧ Nat.Prime (545 * (545 + k) - 1) := by
  refine ⟨55, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 :
    ∃ k : ℕ, 0 < k ∧ k < 546 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (546 * (546 - k) - 1) ∧ Nat.Prime (546 * (546 + k) - 1) := by
  refine ⟨17, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_547 :
    ∃ k : ℕ, 0 < k ∧ k < 547 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (547 * (547 - k) - 1) ∧ Nat.Prime (547 * (547 + k) - 1) := by
  refine ⟨5, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 :
    ∃ k : ℕ, 0 < k ∧ k < 548 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (548 * (548 - k) - 1) ∧ Nat.Prime (548 * (548 + k) - 1) := by
  refine ⟨32, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_549 :
    ∃ k : ℕ, 0 < k ∧ k < 549 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (549 * (549 - k) - 1) ∧ Nat.Prime (549 * (549 + k) - 1) := by
  refine ⟨167, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 :
    ∃ k : ℕ, 0 < k ∧ k < 550 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (550 * (550 - k) - 1) ∧ Nat.Prime (550 * (550 + k) - 1) := by
  refine ⟨8, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_551 :
    ∃ k : ℕ, 0 < k ∧ k < 551 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (551 * (551 - k) - 1) ∧ Nat.Prime (551 * (551 + k) - 1) := by
  refine ⟨97, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 :
    ∃ k : ℕ, 0 < k ∧ k < 552 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (552 * (552 - k) - 1) ∧ Nat.Prime (552 * (552 + k) - 1) := by
  refine ⟨43, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_553 :
    ∃ k : ℕ, 0 < k ∧ k < 553 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (553 * (553 - k) - 1) ∧ Nat.Prime (553 * (553 + k) - 1) := by
  refine ⟨35, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 :
    ∃ k : ℕ, 0 < k ∧ k < 554 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (554 * (554 - k) - 1) ∧ Nat.Prime (554 * (554 + k) - 1) := by
  refine ⟨8, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_555 :
    ∃ k : ℕ, 0 < k ∧ k < 555 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (555 * (555 - k) - 1) ∧ Nat.Prime (555 * (555 + k) - 1) := by
  refine ⟨17, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 :
    ∃ k : ℕ, 0 < k ∧ k < 556 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (556 * (556 - k) - 1) ∧ Nat.Prime (556 * (556 + k) - 1) := by
  refine ⟨8, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_557 :
    ∃ k : ℕ, 0 < k ∧ k < 557 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (557 * (557 - k) - 1) ∧ Nat.Prime (557 * (557 + k) - 1) := by
  refine ⟨13, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 :
    ∃ k : ℕ, 0 < k ∧ k < 558 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (558 * (558 - k) - 1) ∧ Nat.Prime (558 * (558 + k) - 1) := by
  refine ⟨50, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_559 :
    ∃ k : ℕ, 0 < k ∧ k < 559 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (559 * (559 - k) - 1) ∧ Nat.Prime (559 * (559 + k) - 1) := by
  refine ⟨17, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 :
    ∃ k : ℕ, 0 < k ∧ k < 560 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (560 * (560 - k) - 1) ∧ Nat.Prime (560 * (560 + k) - 1) := by
  refine ⟨20, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_561 :
    ∃ k : ℕ, 0 < k ∧ k < 561 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (561 * (561 - k) - 1) ∧ Nat.Prime (561 * (561 + k) - 1) := by
  refine ⟨127, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 :
    ∃ k : ℕ, 0 < k ∧ k < 562 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (562 * (562 - k) - 1) ∧ Nat.Prime (562 * (562 + k) - 1) := by
  refine ⟨8, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_563 :
    ∃ k : ℕ, 0 < k ∧ k < 563 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (563 * (563 - k) - 1) ∧ Nat.Prime (563 * (563 + k) - 1) := by
  refine ⟨17, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 :
    ∃ k : ℕ, 0 < k ∧ k < 564 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (564 * (564 - k) - 1) ∧ Nat.Prime (564 * (564 + k) - 1) := by
  refine ⟨8, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_565 :
    ∃ k : ℕ, 0 < k ∧ k < 565 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (565 * (565 - k) - 1) ∧ Nat.Prime (565 * (565 + k) - 1) := by
  refine ⟨167, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 :
    ∃ k : ℕ, 0 < k ∧ k < 566 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (566 * (566 - k) - 1) ∧ Nat.Prime (566 * (566 + k) - 1) := by
  refine ⟨17, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_567 :
    ∃ k : ℕ, 0 < k ∧ k < 567 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (567 * (567 - k) - 1) ∧ Nat.Prime (567 * (567 + k) - 1) := by
  refine ⟨35, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 :
    ∃ k : ℕ, 0 < k ∧ k < 568 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (568 * (568 - k) - 1) ∧ Nat.Prime (568 * (568 + k) - 1) := by
  refine ⟨25, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_569 :
    ∃ k : ℕ, 0 < k ∧ k < 569 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (569 * (569 - k) - 1) ∧ Nat.Prime (569 * (569 + k) - 1) := by
  refine ⟨53, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 :
    ∃ k : ℕ, 0 < k ∧ k < 570 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (570 * (570 - k) - 1) ∧ Nat.Prime (570 * (570 + k) - 1) := by
  refine ⟨13, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_571 :
    ∃ k : ℕ, 0 < k ∧ k < 571 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (571 * (571 - k) - 1) ∧ Nat.Prime (571 * (571 + k) - 1) := by
  refine ⟨43, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 :
    ∃ k : ℕ, 0 < k ∧ k < 572 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (572 * (572 - k) - 1) ∧ Nat.Prime (572 * (572 + k) - 1) := by
  refine ⟨13, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 :
    ∃ k : ℕ, 0 < k ∧ k < 573 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (573 * (573 - k) - 1) ∧ Nat.Prime (573 * (573 + k) - 1) := by
  refine ⟨25, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 :
    ∃ k : ℕ, 0 < k ∧ k < 574 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (574 * (574 - k) - 1) ∧ Nat.Prime (574 * (574 + k) - 1) := by
  refine ⟨53, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 :
    ∃ k : ℕ, 0 < k ∧ k < 575 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (575 * (575 - k) - 1) ∧ Nat.Prime (575 * (575 + k) - 1) := by
  refine ⟨157, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 :
    ∃ k : ℕ, 0 < k ∧ k < 576 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (576 * (576 - k) - 1) ∧ Nat.Prime (576 * (576 + k) - 1) := by
  refine ⟨53, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_577 :
    ∃ k : ℕ, 0 < k ∧ k < 577 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (577 * (577 - k) - 1) ∧ Nat.Prime (577 * (577 + k) - 1) := by
  refine ⟨43, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 :
    ∃ k : ℕ, 0 < k ∧ k < 578 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (578 * (578 - k) - 1) ∧ Nat.Prime (578 * (578 + k) - 1) := by
  refine ⟨10, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 :
    ∃ k : ℕ, 0 < k ∧ k < 579 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (579 * (579 - k) - 1) ∧ Nat.Prime (579 * (579 + k) - 1) := by
  refine ⟨127, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 :
    ∃ k : ℕ, 0 < k ∧ k < 580 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (580 * (580 - k) - 1) ∧ Nat.Prime (580 * (580 + k) - 1) := by
  refine ⟨17, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 :
    ∃ k : ℕ, 0 < k ∧ k < 581 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (581 * (581 - k) - 1) ∧ Nat.Prime (581 * (581 + k) - 1) := by
  refine ⟨157, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 :
    ∃ k : ℕ, 0 < k ∧ k < 582 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (582 * (582 - k) - 1) ∧ Nat.Prime (582 * (582 + k) - 1) := by
  refine ⟨10, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 :
    ∃ k : ℕ, 0 < k ∧ k < 583 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (583 * (583 - k) - 1) ∧ Nat.Prime (583 * (583 + k) - 1) := by
  refine ⟨35, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 :
    ∃ k : ℕ, 0 < k ∧ k < 584 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (584 * (584 - k) - 1) ∧ Nat.Prime (584 * (584 + k) - 1) := by
  refine ⟨17, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 :
    ∃ k : ℕ, 0 < k ∧ k < 585 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (585 * (585 - k) - 1) ∧ Nat.Prime (585 * (585 + k) - 1) := by
  refine ⟨13, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 :
    ∃ k : ℕ, 0 < k ∧ k < 586 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (586 * (586 - k) - 1) ∧ Nat.Prime (586 * (586 + k) - 1) := by
  refine ⟨8, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 :
    ∃ k : ℕ, 0 < k ∧ k < 587 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (587 * (587 - k) - 1) ∧ Nat.Prime (587 * (587 + k) - 1) := by
  refine ⟨55, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 :
    ∃ k : ℕ, 0 < k ∧ k < 588 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (588 * (588 - k) - 1) ∧ Nat.Prime (588 * (588 + k) - 1) := by
  refine ⟨67, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 :
    ∃ k : ℕ, 0 < k ∧ k < 589 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (589 * (589 - k) - 1) ∧ Nat.Prime (589 * (589 + k) - 1) := by
  refine ⟨53, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 :
    ∃ k : ℕ, 0 < k ∧ k < 590 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (590 * (590 - k) - 1) ∧ Nat.Prime (590 * (590 + k) - 1) := by
  refine ⟨4, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 :
    ∃ k : ℕ, 0 < k ∧ k < 591 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (591 * (591 - k) - 1) ∧ Nat.Prime (591 * (591 + k) - 1) := by
  refine ⟨377, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 :
    ∃ k : ℕ, 0 < k ∧ k < 592 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (592 * (592 - k) - 1) ∧ Nat.Prime (592 * (592 + k) - 1) := by
  refine ⟨32, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 :
    ∃ k : ℕ, 0 < k ∧ k < 593 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (593 * (593 - k) - 1) ∧ Nat.Prime (593 * (593 + k) - 1) := by
  refine ⟨13, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 :
    ∃ k : ℕ, 0 < k ∧ k < 594 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (594 * (594 - k) - 1) ∧ Nat.Prime (594 * (594 + k) - 1) := by
  refine ⟨4, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 :
    ∃ k : ℕ, 0 < k ∧ k < 595 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (595 * (595 - k) - 1) ∧ Nat.Prime (595 * (595 + k) - 1) := by
  refine ⟨127, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 :
    ∃ k : ℕ, 0 < k ∧ k < 596 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (596 * (596 - k) - 1) ∧ Nat.Prime (596 * (596 + k) - 1) := by
  refine ⟨32, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 :
    ∃ k : ℕ, 0 < k ∧ k < 597 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (597 * (597 - k) - 1) ∧ Nat.Prime (597 * (597 + k) - 1) := by
  refine ⟨85, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 :
    ∃ k : ℕ, 0 < k ∧ k < 598 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (598 * (598 - k) - 1) ∧ Nat.Prime (598 * (598 + k) - 1) := by
  refine ⟨13, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 :
    ∃ k : ℕ, 0 < k ∧ k < 599 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (599 * (599 - k) - 1) ∧ Nat.Prime (599 * (599 + k) - 1) := by
  refine ⟨113, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 :
    ∃ k : ℕ, 0 < k ∧ k < 600 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (600 * (600 - k) - 1) ∧ Nat.Prime (600 * (600 + k) - 1) := by
  refine ⟨50, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_601 :
    ∃ k : ℕ, 0 < k ∧ k < 601 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (601 * (601 - k) - 1) ∧ Nat.Prime (601 * (601 + k) - 1) := by
  refine ⟨17, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 :
    ∃ k : ℕ, 0 < k ∧ k < 602 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (602 * (602 - k) - 1) ∧ Nat.Prime (602 * (602 + k) - 1) := by
  refine ⟨8, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 :
    ∃ k : ℕ, 0 < k ∧ k < 603 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (603 * (603 - k) - 1) ∧ Nat.Prime (603 * (603 + k) - 1) := by
  refine ⟨67, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 :
    ∃ k : ℕ, 0 < k ∧ k < 604 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (604 * (604 - k) - 1) ∧ Nat.Prime (604 * (604 + k) - 1) := by
  refine ⟨32, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 :
    ∃ k : ℕ, 0 < k ∧ k < 605 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (605 * (605 - k) - 1) ∧ Nat.Prime (605 * (605 + k) - 1) := by
  refine ⟨77, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 :
    ∃ k : ℕ, 0 < k ∧ k < 606 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (606 * (606 - k) - 1) ∧ Nat.Prime (606 * (606 + k) - 1) := by
  refine ⟨13, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 :
    ∃ k : ℕ, 0 < k ∧ k < 607 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (607 * (607 - k) - 1) ∧ Nat.Prime (607 * (607 + k) - 1) := by
  refine ⟨43, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 :
    ∃ k : ℕ, 0 < k ∧ k < 608 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (608 * (608 - k) - 1) ∧ Nat.Prime (608 * (608 + k) - 1) := by
  refine ⟨17, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 :
    ∃ k : ℕ, 0 < k ∧ k < 609 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (609 * (609 - k) - 1) ∧ Nat.Prime (609 * (609 + k) - 1) := by
  refine ⟨77, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 :
    ∃ k : ℕ, 0 < k ∧ k < 610 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (610 * (610 - k) - 1) ∧ Nat.Prime (610 * (610 + k) - 1) := by
  refine ⟨32, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 :
    ∃ k : ℕ, 0 < k ∧ k < 611 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (611 * (611 - k) - 1) ∧ Nat.Prime (611 * (611 + k) - 1) := by
  refine ⟨53, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 :
    ∃ k : ℕ, 0 < k ∧ k < 612 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (612 * (612 - k) - 1) ∧ Nat.Prime (612 * (612 + k) - 1) := by
  refine ⟨8, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 :
    ∃ k : ℕ, 0 < k ∧ k < 613 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (613 * (613 - k) - 1) ∧ Nat.Prime (613 * (613 + k) - 1) := by
  refine ⟨35, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 :
    ∃ k : ℕ, 0 < k ∧ k < 614 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (614 * (614 - k) - 1) ∧ Nat.Prime (614 * (614 + k) - 1) := by
  refine ⟨52, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 :
    ∃ k : ℕ, 0 < k ∧ k < 615 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (615 * (615 - k) - 1) ∧ Nat.Prime (615 * (615 + k) - 1) := by
  refine ⟨127, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_616 :
    ∃ k : ℕ, 0 < k ∧ k < 616 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (616 * (616 - k) - 1) ∧ Nat.Prime (616 * (616 + k) - 1) := by
  refine ⟨13, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 :
    ∃ k : ℕ, 0 < k ∧ k < 617 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (617 * (617 - k) - 1) ∧ Nat.Prime (617 * (617 + k) - 1) := by
  refine ⟨17, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 :
    ∃ k : ℕ, 0 < k ∧ k < 618 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (618 * (618 - k) - 1) ∧ Nat.Prime (618 * (618 + k) - 1) := by
  refine ⟨35, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 :
    ∃ k : ℕ, 0 < k ∧ k < 619 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (619 * (619 - k) - 1) ∧ Nat.Prime (619 * (619 + k) - 1) := by
  refine ⟨17, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 :
    ∃ k : ℕ, 0 < k ∧ k < 620 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (620 * (620 - k) - 1) ∧ Nat.Prime (620 * (620 + k) - 1) := by
  refine ⟨22, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 :
    ∃ k : ℕ, 0 < k ∧ k < 621 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (621 * (621 - k) - 1) ∧ Nat.Prime (621 * (621 + k) - 1) := by
  refine ⟨17, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_622 :
    ∃ k : ℕ, 0 < k ∧ k < 622 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (622 * (622 - k) - 1) ∧ Nat.Prime (622 * (622 + k) - 1) := by
  refine ⟨50, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 :
    ∃ k : ℕ, 0 < k ∧ k < 623 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (623 * (623 - k) - 1) ∧ Nat.Prime (623 * (623 + k) - 1) := by
  refine ⟨7, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_624 :
    ∃ k : ℕ, 0 < k ∧ k < 624 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (624 * (624 - k) - 1) ∧ Nat.Prime (624 * (624 + k) - 1) := by
  refine ⟨8, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_625 :
    ∃ k : ℕ, 0 < k ∧ k < 625 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (625 * (625 - k) - 1) ∧ Nat.Prime (625 * (625 + k) - 1) := by
  refine ⟨97, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_626 :
    ∃ k : ℕ, 0 < k ∧ k < 626 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (626 * (626 - k) - 1) ∧ Nat.Prime (626 * (626 + k) - 1) := by
  refine ⟨17, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 :
    ∃ k : ℕ, 0 < k ∧ k < 627 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (627 * (627 - k) - 1) ∧ Nat.Prime (627 * (627 + k) - 1) := by
  refine ⟨133, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 :
    ∃ k : ℕ, 0 < k ∧ k < 628 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (628 * (628 - k) - 1) ∧ Nat.Prime (628 * (628 + k) - 1) := by
  refine ⟨50, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 :
    ∃ k : ℕ, 0 < k ∧ k < 629 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (629 * (629 - k) - 1) ∧ Nat.Prime (629 * (629 + k) - 1) := by
  refine ⟨13, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 :
    ∃ k : ℕ, 0 < k ∧ k < 630 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (630 * (630 - k) - 1) ∧ Nat.Prime (630 * (630 + k) - 1) := by
  refine ⟨7, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 :
    ∃ k : ℕ, 0 < k ∧ k < 631 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (631 * (631 - k) - 1) ∧ Nat.Prime (631 * (631 + k) - 1) := by
  refine ⟨53, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 :
    ∃ k : ℕ, 0 < k ∧ k < 632 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (632 * (632 - k) - 1) ∧ Nat.Prime (632 * (632 + k) - 1) := by
  refine ⟨38, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 :
    ∃ k : ℕ, 0 < k ∧ k < 633 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (633 * (633 - k) - 1) ∧ Nat.Prime (633 * (633 + k) - 1) := by
  refine ⟨17, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_634 :
    ∃ k : ℕ, 0 < k ∧ k < 634 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (634 * (634 - k) - 1) ∧ Nat.Prime (634 * (634 + k) - 1) := by
  refine ⟨113, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 :
    ∃ k : ℕ, 0 < k ∧ k < 635 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (635 * (635 - k) - 1) ∧ Nat.Prime (635 * (635 + k) - 1) := by
  refine ⟨13, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_636 :
    ∃ k : ℕ, 0 < k ∧ k < 636 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (636 * (636 - k) - 1) ∧ Nat.Prime (636 * (636 + k) - 1) := by
  refine ⟨38, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 :
    ∃ k : ℕ, 0 < k ∧ k < 637 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (637 * (637 - k) - 1) ∧ Nat.Prime (637 * (637 + k) - 1) := by
  refine ⟨5, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_638 :
    ∃ k : ℕ, 0 < k ∧ k < 638 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (638 * (638 - k) - 1) ∧ Nat.Prime (638 * (638 + k) - 1) := by
  refine ⟨8, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 :
    ∃ k : ℕ, 0 < k ∧ k < 639 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (639 * (639 - k) - 1) ∧ Nat.Prime (639 * (639 + k) - 1) := by
  refine ⟨97, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_640 :
    ∃ k : ℕ, 0 < k ∧ k < 640 ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (640 * (640 - k) - 1) ∧ Nat.Prime (640 * (640 + k) - 1) := by
  refine ⟨230, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem exists_block_501_520 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 520) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (n * (n - k) - 1) ∧ Nat.Prime (n * (n + k) - 1) := by
  interval_cases n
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
private theorem exists_block_521_540 (n : ℕ) (hlo : 521 ≤ n) (hhi : n ≤ 540) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (n * (n - k) - 1) ∧ Nat.Prime (n * (n + k) - 1) := by
  interval_cases n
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
private theorem exists_block_541_560 (n : ℕ) (hlo : 541 ≤ n) (hhi : n ≤ 560) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (n * (n - k) - 1) ∧ Nat.Prime (n * (n + k) - 1) := by
  interval_cases n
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
private theorem exists_block_561_580 (n : ℕ) (hlo : 561 ≤ n) (hhi : n ≤ 580) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (n * (n - k) - 1) ∧ Nat.Prime (n * (n + k) - 1) := by
  interval_cases n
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
private theorem exists_block_581_600 (n : ℕ) (hlo : 581 ≤ n) (hhi : n ≤ 600) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (n * (n - k) - 1) ∧ Nat.Prime (n * (n + k) - 1) := by
  interval_cases n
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
private theorem exists_block_601_620 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 620) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (n * (n - k) - 1) ∧ Nat.Prime (n * (n + k) - 1) := by
  interval_cases n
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
private theorem exists_block_621_640 (n : ℕ) (hlo : 621 ≤ n) (hhi : n ≤ 640) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (n * (n - k) - 1) ∧ Nat.Prime (n * (n + k) - 1) := by
  interval_cases n
  · exact exists_621
  · exact exists_622
  · exact exists_623
  · exact exists_624
  · exact exists_625
  · exact exists_626
  · exact exists_627
  · exact exists_628
  · exact exists_629
  · exact exists_630
  · exact exists_631
  · exact exists_632
  · exact exists_633
  · exact exists_634
  · exact exists_635
  · exact exists_636
  · exact exists_637
  · exact exists_638
  · exact exists_639
  · exact exists_640

private theorem exists_of_range (n : ℕ) (hn : 500 < n) (hN : n ≤ 640) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧ Nat.Prime (n * (n - k) - 1) ∧ Nat.Prime (n * (n + k) - 1) := by
  have hlo : 501 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 640 := hN
  rcases Nat.lt_or_ge n 521 with hcut521 | hcut521
  · exact exists_block_501_520 n hlo (Nat.lt_succ_iff.mp hcut521)
  rcases Nat.lt_or_ge n 541 with hcut541 | hcut541
  · exact exists_block_521_540 n hcut521 (Nat.lt_succ_iff.mp hcut541)
  rcases Nat.lt_or_ge n 561 with hcut561 | hcut561
  · exact exists_block_541_560 n hcut541 (Nat.lt_succ_iff.mp hcut561)
  rcases Nat.lt_or_ge n 581 with hcut581 | hcut581
  · exact exists_block_561_580 n hcut561 (Nat.lt_succ_iff.mp hcut581)
  rcases Nat.lt_or_ge n 601 with hcut601 | hcut601
  · exact exists_block_581_600 n hcut581 (Nat.lt_succ_iff.mp hcut601)
  rcases Nat.lt_or_ge n 621 with hcut621 | hcut621
  · exact exists_block_601_620 n hcut601 (Nat.lt_succ_iff.mp hcut621)
  exact exists_block_621_640 n hcut621 hhi

def H1 : Prop :=
  (∀ n : ℕ, 500 < n → n ≤ 640 → 0 < a n) ∧
  (∀ n : ℕ, 500 < n → n ≤ 640 → n ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ) →
      ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧
        Nat.Prime (n * (n - k) - 1) ∧ Nat.Prime (n * (n + k) - 1))

def H2 : Prop :=
  (∀ n : ℕ, 640 < n → 0 < a n) ∧
  (∀ n : ℕ, 640 < n → n ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ) →
      ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧
        Nat.Prime (n * (n - k) - 1) ∧ Nat.Prime (n * (n + k) - 1))

theorem H1_holds : H1 := by
  refine ⟨?_, ?_⟩
  · intro n hn hN
    obtain ⟨k, h0, hk, h1, h2, h3, h4⟩ := exists_of_range n hn hN
    exact pos_of_wit h0 hk h1 h2 h3 h4
  · intro n hn hN _hS
    exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a187808_R2.H2 := by
  intro h1 h2
  rcases h1 with ⟨a1, a2⟩
  rcases h2 with ⟨b1, b2⟩
  refine ⟨?_, ?_⟩
  · intro n hn
    rcases Nat.lt_or_ge 640 n with h | h
    · exact b1 n h
    · exact a1 n hn h
  · intro n hn hS
    rcases Nat.lt_or_ge 640 n with h | h
    · exact b2 n h hS
    · exact a2 n hn h hS

end OMA.R_oeis_a187808_R2_H2_R1
