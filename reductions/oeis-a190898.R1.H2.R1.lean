import OMAReductions.R_oeis_a190898_R1
import Mathlib

/-
  Every n with 500 < n ≤ 650 satisfies the leftover claim H2 of oeis-a190898.R1, by explicit witnesses.
  The leftover is every n > 650.
-/

namespace OMA.R_oeis_a190898_R1_H2_R1

theorem legendre_of_pow {p : ℕ} (hp : p.Prime) (hp2 : p % 2 = 1) (n : ℕ)
    (h : n ^ (p / 2) % p = 1) : @legendreSym p ⟨hp⟩ (n : ℤ) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h3 : 2 < p := by
    have := hp.two_le
    rcases Nat.eq_or_lt_of_le this with h | h
    · omega
    · exact h
  have : Fact (2 < p) := ⟨h3⟩
  have hpow : ((n : ℤ) : ZMod p) ^ (p / 2) = 1 := by
    have : ((n ^ (p / 2) % p : ℕ) : ZMod p) = 1 := by rw [h]; simp
    rw [ZMod.natCast_mod] at this
    push_cast at this
    simpa using this
  have e := legendreSym.eq_pow p (n : ℤ)
  rw [hpow] at e
  have hne : ((n : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hpow
    exact zero_ne_one hpow
  rcases legendreSym.eq_one_or_neg_one p hne with h1 | h1
  · exact h1
  · rw [h1] at e
    push_cast at e
    exact absurd e (ZMod.neg_one_ne_one)

private theorem exists_501 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 501 ^ 2 < p ∧ p < (501 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (501 : ℤ) = 1 := by
  refine ⟨251059, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 501 (by decide +kernel)
private theorem exists_502 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 502 ^ 2 < p ∧ p < (502 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (502 : ℤ) = 1 := by
  refine ⟨252017, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 502 (by decide +kernel)
private theorem exists_503 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 503 ^ 2 < p ∧ p < (503 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (503 : ℤ) = 1 := by
  refine ⟨253013, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 503 (by decide +kernel)
private theorem exists_504 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 504 ^ 2 < p ∧ p < (504 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (504 : ℤ) = 1 := by
  refine ⟨254021, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 504 (by decide +kernel)
private theorem exists_505 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 505 ^ 2 < p ∧ p < (505 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (505 : ℤ) = 1 := by
  refine ⟨255043, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 505 (by decide +kernel)
private theorem exists_506 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 506 ^ 2 < p ∧ p < (506 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (506 : ℤ) = 1 := by
  refine ⟨256057, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 506 (by decide +kernel)
private theorem exists_507 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 507 ^ 2 < p ∧ p < (507 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (507 : ℤ) = 1 := by
  refine ⟨257053, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 507 (by decide +kernel)
private theorem exists_508 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 508 ^ 2 < p ∧ p < (508 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (508 : ℤ) = 1 := by
  refine ⟨258067, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 508 (by decide +kernel)
private theorem exists_509 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 509 ^ 2 < p ∧ p < (509 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (509 : ℤ) = 1 := by
  refine ⟨259151, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 509 (by decide +kernel)
private theorem exists_510 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 510 ^ 2 < p ∧ p < (510 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (510 : ℤ) = 1 := by
  refine ⟨260137, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 510 (by decide +kernel)
private theorem exists_511 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 511 ^ 2 < p ∧ p < (511 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (511 : ℤ) = 1 := by
  refine ⟨261127, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 511 (by decide +kernel)
private theorem exists_512 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 512 ^ 2 < p ∧ p < (512 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (512 : ℤ) = 1 := by
  refine ⟨262151, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 512 (by decide +kernel)
private theorem exists_513 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 513 ^ 2 < p ∧ p < (513 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (513 : ℤ) = 1 := by
  refine ⟨263171, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 513 (by decide +kernel)
private theorem exists_514 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 514 ^ 2 < p ∧ p < (514 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (514 : ℤ) = 1 := by
  refine ⟨264263, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 514 (by decide +kernel)
private theorem exists_515 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 515 ^ 2 < p ∧ p < (515 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (515 : ℤ) = 1 := by
  refine ⟨265231, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 515 (by decide +kernel)
private theorem exists_516 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 516 ^ 2 < p ∧ p < (516 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (516 : ℤ) = 1 := by
  refine ⟨266261, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 516 (by decide +kernel)
private theorem exists_517 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 517 ^ 2 < p ∧ p < (517 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (517 : ℤ) = 1 := by
  refine ⟨267299, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 517 (by decide +kernel)
private theorem exists_518 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 518 ^ 2 < p ∧ p < (518 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (518 : ℤ) = 1 := by
  refine ⟨268439, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 518 (by decide +kernel)
private theorem exists_519 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 519 ^ 2 < p ∧ p < (519 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (519 : ℤ) = 1 := by
  refine ⟨269377, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 519 (by decide +kernel)
private theorem exists_520 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 520 ^ 2 < p ∧ p < (520 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (520 : ℤ) = 1 := by
  refine ⟨270407, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 520 (by decide +kernel)
private theorem exists_521 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 521 ^ 2 < p ∧ p < (521 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (521 : ℤ) = 1 := by
  refine ⟨271451, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 521 (by decide +kernel)
private theorem exists_522 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 522 ^ 2 < p ∧ p < (522 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (522 : ℤ) = 1 := by
  refine ⟨272537, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 522 (by decide +kernel)
private theorem exists_523 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 523 ^ 2 < p ∧ p < (523 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (523 : ℤ) = 1 := by
  refine ⟨273551, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 523 (by decide +kernel)
private theorem exists_524 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 524 ^ 2 < p ∧ p < (524 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (524 : ℤ) = 1 := by
  refine ⟨274609, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 524 (by decide +kernel)
private theorem exists_525 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 525 ^ 2 < p ∧ p < (525 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (525 : ℤ) = 1 := by
  refine ⟨275641, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 525 (by decide +kernel)
private theorem exists_526 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 526 ^ 2 < p ∧ p < (526 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (526 : ℤ) = 1 := by
  refine ⟨276707, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 526 (by decide +kernel)
private theorem exists_527 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 527 ^ 2 < p ∧ p < (527 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (527 : ℤ) = 1 := by
  refine ⟨277741, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 527 (by decide +kernel)
private theorem exists_528 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 528 ^ 2 < p ∧ p < (528 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (528 : ℤ) = 1 := by
  refine ⟨278801, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 528 (by decide +kernel)
private theorem exists_529 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 529 ^ 2 < p ∧ p < (529 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (529 : ℤ) = 1 := by
  refine ⟨279847, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 529 (by decide +kernel)
private theorem exists_530 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 530 ^ 2 < p ∧ p < (530 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (530 : ℤ) = 1 := by
  refine ⟨280927, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 530 (by decide +kernel)
private theorem exists_531 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 531 ^ 2 < p ∧ p < (531 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (531 : ℤ) = 1 := by
  refine ⟨281971, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 531 (by decide +kernel)
private theorem exists_532 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 532 ^ 2 < p ∧ p < (532 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (532 : ℤ) = 1 := by
  refine ⟨283027, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 532 (by decide +kernel)
private theorem exists_533 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 533 ^ 2 < p ∧ p < (533 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (533 : ℤ) = 1 := by
  refine ⟨284093, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 533 (by decide +kernel)
private theorem exists_534 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 534 ^ 2 < p ∧ p < (534 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (534 : ℤ) = 1 := by
  refine ⟨285179, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 534 (by decide +kernel)
private theorem exists_535 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 535 ^ 2 < p ∧ p < (535 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (535 : ℤ) = 1 := by
  refine ⟨286289, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 535 (by decide +kernel)
private theorem exists_536 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 536 ^ 2 < p ∧ p < (536 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (536 : ℤ) = 1 := by
  refine ⟨287297, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 536 (by decide +kernel)
private theorem exists_537 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 537 ^ 2 < p ∧ p < (537 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (537 : ℤ) = 1 := by
  refine ⟨288413, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 537 (by decide +kernel)
private theorem exists_538 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 538 ^ 2 < p ∧ p < (538 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (538 : ℤ) = 1 := by
  refine ⟨289477, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 538 (by decide +kernel)
private theorem exists_539 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 539 ^ 2 < p ∧ p < (539 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (539 : ℤ) = 1 := by
  refine ⟨290527, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 539 (by decide +kernel)
private theorem exists_540 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 540 ^ 2 < p ∧ p < (540 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (540 : ℤ) = 1 := by
  refine ⟨291649, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 540 (by decide +kernel)
private theorem exists_541 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 541 ^ 2 < p ∧ p < (541 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (541 : ℤ) = 1 := by
  refine ⟨292693, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 541 (by decide +kernel)
private theorem exists_542 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 542 ^ 2 < p ∧ p < (542 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (542 : ℤ) = 1 := by
  refine ⟨293767, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 542 (by decide +kernel)
private theorem exists_543 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 543 ^ 2 < p ∧ p < (543 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (543 : ℤ) = 1 := by
  refine ⟨294859, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 543 (by decide +kernel)
private theorem exists_544 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 544 ^ 2 < p ∧ p < (544 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (544 : ℤ) = 1 := by
  refine ⟨295937, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 544 (by decide +kernel)
private theorem exists_545 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 545 ^ 2 < p ∧ p < (545 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (545 : ℤ) = 1 := by
  refine ⟨297061, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 545 (by decide +kernel)
private theorem exists_546 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 546 ^ 2 < p ∧ p < (546 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (546 : ℤ) = 1 := by
  refine ⟨298157, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 546 (by decide +kernel)
private theorem exists_547 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 547 ^ 2 < p ∧ p < (547 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (547 : ℤ) = 1 := by
  refine ⟨299213, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 547 (by decide +kernel)
private theorem exists_548 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 548 ^ 2 < p ∧ p < (548 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (548 : ℤ) = 1 := by
  refine ⟨300319, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 548 (by decide +kernel)
private theorem exists_549 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 549 ^ 2 < p ∧ p < (549 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (549 : ℤ) = 1 := by
  refine ⟨301423, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 549 (by decide +kernel)
private theorem exists_550 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 550 ^ 2 < p ∧ p < (550 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (550 : ℤ) = 1 := by
  refine ⟨302551, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 550 (by decide +kernel)
private theorem exists_551 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 551 ^ 2 < p ∧ p < (551 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (551 : ℤ) = 1 := by
  refine ⟨303613, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 551 (by decide +kernel)
private theorem exists_552 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 552 ^ 2 < p ∧ p < (552 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (552 : ℤ) = 1 := by
  refine ⟨304723, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 552 (by decide +kernel)
private theorem exists_553 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 553 ^ 2 < p ∧ p < (553 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (553 : ℤ) = 1 := by
  refine ⟨305821, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 553 (by decide +kernel)
private theorem exists_554 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 554 ^ 2 < p ∧ p < (554 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (554 : ℤ) = 1 := by
  refine ⟨306919, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 554 (by decide +kernel)
private theorem exists_555 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 555 ^ 2 < p ∧ p < (555 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (555 : ℤ) = 1 := by
  refine ⟨308027, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 555 (by decide +kernel)
private theorem exists_556 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 556 ^ 2 < p ∧ p < (556 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (556 : ℤ) = 1 := by
  refine ⟨309137, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 556 (by decide +kernel)
private theorem exists_557 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 557 ^ 2 < p ∧ p < (557 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (557 : ℤ) = 1 := by
  refine ⟨310273, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 557 (by decide +kernel)
private theorem exists_558 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 558 ^ 2 < p ∧ p < (558 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (558 : ℤ) = 1 := by
  refine ⟨311371, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 558 (by decide +kernel)
private theorem exists_559 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 559 ^ 2 < p ∧ p < (559 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (559 : ℤ) = 1 := by
  refine ⟨312509, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 559 (by decide +kernel)
private theorem exists_560 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 560 ^ 2 < p ∧ p < (560 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (560 : ℤ) = 1 := by
  refine ⟨313613, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 560 (by decide +kernel)
private theorem exists_561 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 561 ^ 2 < p ∧ p < (561 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (561 : ℤ) = 1 := by
  refine ⟨314723, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 561 (by decide +kernel)
private theorem exists_562 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 562 ^ 2 < p ∧ p < (562 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (562 : ℤ) = 1 := by
  refine ⟨315899, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 562 (by decide +kernel)
private theorem exists_563 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 563 ^ 2 < p ∧ p < (563 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (563 : ℤ) = 1 := by
  refine ⟨316991, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 563 (by decide +kernel)
private theorem exists_564 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 564 ^ 2 < p ∧ p < (564 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (564 : ℤ) = 1 := by
  refine ⟨318103, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 564 (by decide +kernel)
private theorem exists_565 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 565 ^ 2 < p ∧ p < (565 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (565 : ℤ) = 1 := by
  refine ⟨319237, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 565 (by decide +kernel)
private theorem exists_566 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 566 ^ 2 < p ∧ p < (566 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (566 : ℤ) = 1 := by
  refine ⟨320389, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 566 (by decide +kernel)
private theorem exists_567 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 567 ^ 2 < p ∧ p < (567 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (567 : ℤ) = 1 := by
  refine ⟨321553, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 567 (by decide +kernel)
private theorem exists_568 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 568 ^ 2 < p ∧ p < (568 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (568 : ℤ) = 1 := by
  refine ⟨322627, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 568 (by decide +kernel)
private theorem exists_569 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 569 ^ 2 < p ∧ p < (569 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (569 : ℤ) = 1 := by
  refine ⟨323789, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 569 (by decide +kernel)
private theorem exists_570 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 570 ^ 2 < p ∧ p < (570 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (570 : ℤ) = 1 := by
  refine ⟨324931, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 570 (by decide +kernel)
private theorem exists_571 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 571 ^ 2 < p ∧ p < (571 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (571 : ℤ) = 1 := by
  refine ⟨326057, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 571 (by decide +kernel)
private theorem exists_572 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 572 ^ 2 < p ∧ p < (572 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (572 : ℤ) = 1 := by
  refine ⟨327193, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 572 (by decide +kernel)
private theorem exists_573 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 573 ^ 2 < p ∧ p < (573 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (573 : ℤ) = 1 := by
  refine ⟨328333, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 573 (by decide +kernel)
private theorem exists_574 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 574 ^ 2 < p ∧ p < (574 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (574 : ℤ) = 1 := by
  refine ⟨329489, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 574 (by decide +kernel)
private theorem exists_575 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 575 ^ 2 < p ∧ p < (575 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (575 : ℤ) = 1 := by
  refine ⟨330641, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 575 (by decide +kernel)
private theorem exists_576 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 576 ^ 2 < p ∧ p < (576 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (576 : ℤ) = 1 := by
  refine ⟨331777, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 576 (by decide +kernel)
private theorem exists_577 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 577 ^ 2 < p ∧ p < (577 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (577 : ℤ) = 1 := by
  refine ⟨332933, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 577 (by decide +kernel)
private theorem exists_578 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 578 ^ 2 < p ∧ p < (578 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (578 : ℤ) = 1 := by
  refine ⟨334127, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 578 (by decide +kernel)
private theorem exists_579 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 579 ^ 2 < p ∧ p < (579 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (579 : ℤ) = 1 := by
  refine ⟨335261, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 579 (by decide +kernel)
private theorem exists_580 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 580 ^ 2 < p ∧ p < (580 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (580 : ℤ) = 1 := by
  refine ⟨336403, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 580 (by decide +kernel)
private theorem exists_581 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 581 ^ 2 < p ∧ p < (581 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (581 : ℤ) = 1 := by
  refine ⟨337627, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 581 (by decide +kernel)
private theorem exists_582 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 582 ^ 2 < p ∧ p < (582 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (582 : ℤ) = 1 := by
  refine ⟨338747, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 582 (by decide +kernel)
private theorem exists_583 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 583 ^ 2 < p ∧ p < (583 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (583 : ℤ) = 1 := by
  refine ⟨339943, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 583 (by decide +kernel)
private theorem exists_584 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 584 ^ 2 < p ∧ p < (584 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (584 : ℤ) = 1 := by
  refine ⟨341057, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 584 (by decide +kernel)
private theorem exists_585 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 585 ^ 2 < p ∧ p < (585 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (585 : ℤ) = 1 := by
  refine ⟨342233, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 585 (by decide +kernel)
private theorem exists_586 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 586 ^ 2 < p ∧ p < (586 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (586 : ℤ) = 1 := by
  refine ⟨343433, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 586 (by decide +kernel)
private theorem exists_587 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 587 ^ 2 < p ∧ p < (587 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (587 : ℤ) = 1 := by
  refine ⟨344587, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 587 (by decide +kernel)
private theorem exists_588 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 588 ^ 2 < p ∧ p < (588 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (588 : ℤ) = 1 := by
  refine ⟨345757, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 588 (by decide +kernel)
private theorem exists_589 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 589 ^ 2 < p ∧ p < (589 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (589 : ℤ) = 1 := by
  refine ⟨346933, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 589 (by decide +kernel)
private theorem exists_590 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 590 ^ 2 < p ∧ p < (590 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (590 : ℤ) = 1 := by
  refine ⟨348191, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 590 (by decide +kernel)
private theorem exists_591 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 591 ^ 2 < p ∧ p < (591 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (591 : ℤ) = 1 := by
  refine ⟨349313, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 591 (by decide +kernel)
private theorem exists_592 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 592 ^ 2 < p ∧ p < (592 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (592 : ℤ) = 1 := by
  refine ⟨350549, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 592 (by decide +kernel)
private theorem exists_593 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 593 ^ 2 < p ∧ p < (593 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (593 : ℤ) = 1 := by
  refine ⟨351653, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 593 (by decide +kernel)
private theorem exists_594 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 594 ^ 2 < p ∧ p < (594 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (594 : ℤ) = 1 := by
  refine ⟨352883, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 594 (by decide +kernel)
private theorem exists_595 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 595 ^ 2 < p ∧ p < (595 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (595 : ℤ) = 1 := by
  refine ⟨354041, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 595 (by decide +kernel)
private theorem exists_596 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 596 ^ 2 < p ∧ p < (596 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (596 : ℤ) = 1 := by
  refine ⟨355261, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 596 (by decide +kernel)
private theorem exists_597 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 597 ^ 2 < p ∧ p < (597 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (597 : ℤ) = 1 := by
  refine ⟨356449, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 597 (by decide +kernel)
private theorem exists_598 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 598 ^ 2 < p ∧ p < (598 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (598 : ℤ) = 1 := by
  refine ⟨357611, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 598 (by decide +kernel)
private theorem exists_599 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 599 ^ 2 < p ∧ p < (599 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (599 : ℤ) = 1 := by
  refine ⟨358847, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 599 (by decide +kernel)
private theorem exists_600 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 600 ^ 2 < p ∧ p < (600 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (600 : ℤ) = 1 := by
  refine ⟨360023, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 600 (by decide +kernel)
private theorem exists_601 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 601 ^ 2 < p ∧ p < (601 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (601 : ℤ) = 1 := by
  refine ⟨361211, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 601 (by decide +kernel)
private theorem exists_602 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 602 ^ 2 < p ∧ p < (602 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (602 : ℤ) = 1 := by
  refine ⟨362407, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 602 (by decide +kernel)
private theorem exists_603 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 603 ^ 2 < p ∧ p < (603 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (603 : ℤ) = 1 := by
  refine ⟨363611, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 603 (by decide +kernel)
private theorem exists_604 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 604 ^ 2 < p ∧ p < (604 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (604 : ℤ) = 1 := by
  refine ⟨364853, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 604 (by decide +kernel)
private theorem exists_605 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 605 ^ 2 < p ∧ p < (605 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (605 : ℤ) = 1 := by
  refine ⟨366029, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 605 (by decide +kernel)
private theorem exists_606 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 606 ^ 2 < p ∧ p < (606 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (606 : ℤ) = 1 := by
  refine ⟨367273, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 606 (by decide +kernel)
private theorem exists_607 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 607 ^ 2 < p ∧ p < (607 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (607 : ℤ) = 1 := by
  refine ⟨368453, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 607 (by decide +kernel)
private theorem exists_608 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 608 ^ 2 < p ∧ p < (608 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (608 : ℤ) = 1 := by
  refine ⟨369673, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 608 (by decide +kernel)
private theorem exists_609 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 609 ^ 2 < p ∧ p < (609 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (609 : ℤ) = 1 := by
  refine ⟨370883, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 609 (by decide +kernel)
private theorem exists_610 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 610 ^ 2 < p ∧ p < (610 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (610 : ℤ) = 1 := by
  refine ⟨372131, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 610 (by decide +kernel)
private theorem exists_611 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 611 ^ 2 < p ∧ p < (611 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (611 : ℤ) = 1 := by
  refine ⟨373327, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 611 (by decide +kernel)
private theorem exists_612 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 612 ^ 2 < p ∧ p < (612 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (612 : ℤ) = 1 := by
  refine ⟨374557, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 612 (by decide +kernel)
private theorem exists_613 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 613 ^ 2 < p ∧ p < (613 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (613 : ℤ) = 1 := by
  refine ⟨375773, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 613 (by decide +kernel)
private theorem exists_614 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 614 ^ 2 < p ∧ p < (614 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (614 : ℤ) = 1 := by
  refine ⟨377011, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 614 (by decide +kernel)
private theorem exists_615 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 615 ^ 2 < p ∧ p < (615 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (615 : ℤ) = 1 := by
  refine ⟨378229, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 615 (by decide +kernel)
private theorem exists_616 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 616 ^ 2 < p ∧ p < (616 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (616 : ℤ) = 1 := by
  refine ⟨379459, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 616 (by decide +kernel)
private theorem exists_617 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 617 ^ 2 < p ∧ p < (617 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (617 : ℤ) = 1 := by
  refine ⟨380707, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 617 (by decide +kernel)
private theorem exists_618 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 618 ^ 2 < p ∧ p < (618 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (618 : ℤ) = 1 := by
  refine ⟨381937, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 618 (by decide +kernel)
private theorem exists_619 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 619 ^ 2 < p ∧ p < (619 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (619 : ℤ) = 1 := by
  refine ⟨383171, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 619 (by decide +kernel)
private theorem exists_620 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 620 ^ 2 < p ∧ p < (620 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (620 : ℤ) = 1 := by
  refine ⟨384407, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 620 (by decide +kernel)
private theorem exists_621 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 621 ^ 2 < p ∧ p < (621 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (621 : ℤ) = 1 := by
  refine ⟨385657, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 621 (by decide +kernel)
private theorem exists_622 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 622 ^ 2 < p ∧ p < (622 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (622 : ℤ) = 1 := by
  refine ⟨386891, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 622 (by decide +kernel)
private theorem exists_623 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 623 ^ 2 < p ∧ p < (623 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (623 : ℤ) = 1 := by
  refine ⟨388133, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 623 (by decide +kernel)
private theorem exists_624 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 624 ^ 2 < p ∧ p < (624 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (624 : ℤ) = 1 := by
  refine ⟨389381, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 624 (by decide +kernel)
private theorem exists_625 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 625 ^ 2 < p ∧ p < (625 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (625 : ℤ) = 1 := by
  refine ⟨390647, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 625 (by decide +kernel)
private theorem exists_626 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 626 ^ 2 < p ∧ p < (626 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (626 : ℤ) = 1 := by
  refine ⟨391879, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 626 (by decide +kernel)
private theorem exists_627 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 627 ^ 2 < p ∧ p < (627 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (627 : ℤ) = 1 := by
  refine ⟨393181, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 627 (by decide +kernel)
private theorem exists_628 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 628 ^ 2 < p ∧ p < (628 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (628 : ℤ) = 1 := by
  refine ⟨394393, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 628 (by decide +kernel)
private theorem exists_629 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 629 ^ 2 < p ∧ p < (629 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (629 : ℤ) = 1 := by
  refine ⟨395657, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 629 (by decide +kernel)
private theorem exists_630 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 630 ^ 2 < p ∧ p < (630 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (630 : ℤ) = 1 := by
  refine ⟨396919, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 630 (by decide +kernel)
private theorem exists_631 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 631 ^ 2 < p ∧ p < (631 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (631 : ℤ) = 1 := by
  refine ⟨398261, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 631 (by decide +kernel)
private theorem exists_632 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 632 ^ 2 < p ∧ p < (632 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (632 : ℤ) = 1 := by
  refine ⟨399433, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 632 (by decide +kernel)
private theorem exists_633 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 633 ^ 2 < p ∧ p < (633 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (633 : ℤ) = 1 := by
  refine ⟨400721, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 633 (by decide +kernel)
private theorem exists_634 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 634 ^ 2 < p ∧ p < (634 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (634 : ℤ) = 1 := by
  refine ⟨401993, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 634 (by decide +kernel)
private theorem exists_635 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 635 ^ 2 < p ∧ p < (635 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (635 : ℤ) = 1 := by
  refine ⟨403241, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 635 (by decide +kernel)
private theorem exists_636 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 636 ^ 2 < p ∧ p < (636 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (636 : ℤ) = 1 := by
  refine ⟨404497, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 636 (by decide +kernel)
private theorem exists_637 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 637 ^ 2 < p ∧ p < (637 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (637 : ℤ) = 1 := by
  refine ⟨405781, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 637 (by decide +kernel)
private theorem exists_638 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 638 ^ 2 < p ∧ p < (638 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (638 : ℤ) = 1 := by
  refine ⟨407047, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 638 (by decide +kernel)
private theorem exists_639 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 639 ^ 2 < p ∧ p < (639 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (639 : ℤ) = 1 := by
  refine ⟨408337, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 639 (by decide +kernel)
private theorem exists_640 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 640 ^ 2 < p ∧ p < (640 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (640 : ℤ) = 1 := by
  refine ⟨409609, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 640 (by decide +kernel)
private theorem exists_641 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 641 ^ 2 < p ∧ p < (641 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (641 : ℤ) = 1 := by
  refine ⟨410899, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 641 (by decide +kernel)
private theorem exists_642 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 642 ^ 2 < p ∧ p < (642 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (642 : ℤ) = 1 := by
  refine ⟨412171, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 642 (by decide +kernel)
private theorem exists_643 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 643 ^ 2 < p ∧ p < (643 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (643 : ℤ) = 1 := by
  refine ⟨413477, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 643 (by decide +kernel)
private theorem exists_644 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 644 ^ 2 < p ∧ p < (644 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (644 : ℤ) = 1 := by
  refine ⟨414737, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 644 (by decide +kernel)
private theorem exists_645 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 645 ^ 2 < p ∧ p < (645 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (645 : ℤ) = 1 := by
  refine ⟨416089, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 645 (by decide +kernel)
private theorem exists_646 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 646 ^ 2 < p ∧ p < (646 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (646 : ℤ) = 1 := by
  refine ⟨417371, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 646 (by decide +kernel)
private theorem exists_647 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 647 ^ 2 < p ∧ p < (647 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (647 : ℤ) = 1 := by
  refine ⟨418631, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 647 (by decide +kernel)
private theorem exists_648 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 648 ^ 2 < p ∧ p < (648 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (648 : ℤ) = 1 := by
  refine ⟨419921, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 648 (by decide +kernel)
private theorem exists_649 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 649 ^ 2 < p ∧ p < (649 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (649 : ℤ) = 1 := by
  refine ⟨421207, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 649 (by decide +kernel)
private theorem exists_650 :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ 650 ^ 2 < p ∧ p < (650 + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (650 : ℤ) = 1 := by
  refine ⟨422551, by norm_num, by decide, by norm_num, by norm_num, ?_⟩
  exact legendre_of_pow (by norm_num) (by norm_num) 650 (by decide +kernel)
private theorem exists_block_501_520 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 520) :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (n : ℤ) = 1 := by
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
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (n : ℤ) = 1 := by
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
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (n : ℤ) = 1 := by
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
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (n : ℤ) = 1 := by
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
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (n : ℤ) = 1 := by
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
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (n : ℤ) = 1 := by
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
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (n : ℤ) = 1 := by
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
private theorem exists_block_641_650 (n : ℕ) (hlo : 641 ≤ n) (hhi : n ≤ 650) :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (n : ℤ) = 1 := by
  interval_cases n
  · exact exists_641
  · exact exists_642
  · exact exists_643
  · exact exists_644
  · exact exists_645
  · exact exists_646
  · exact exists_647
  · exact exists_648
  · exact exists_649
  · exact exists_650

private theorem exists_of_range (n : ℕ) (hn : 500 < n) (hN : n ≤ 650) :
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (n : ℤ) = 1 := by
  rcases Nat.lt_or_ge n 521 with h521 | h521
  · exact exists_block_501_520 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h521)
  rcases Nat.lt_or_ge n 541 with h541 | h541
  · exact exists_block_521_540 n h521 (Nat.lt_succ_iff.mp h541)
  rcases Nat.lt_or_ge n 561 with h561 | h561
  · exact exists_block_541_560 n h541 (Nat.lt_succ_iff.mp h561)
  rcases Nat.lt_or_ge n 581 with h581 | h581
  · exact exists_block_561_580 n h561 (Nat.lt_succ_iff.mp h581)
  rcases Nat.lt_or_ge n 601 with h601 | h601
  · exact exists_block_581_600 n h581 (Nat.lt_succ_iff.mp h601)
  rcases Nat.lt_or_ge n 621 with h621 | h621
  · exact exists_block_601_620 n h601 (Nat.lt_succ_iff.mp h621)
  rcases Nat.lt_or_ge n 641 with h641 | h641
  · exact exists_block_621_640 n h621 (Nat.lt_succ_iff.mp h641)
  exact exists_block_641_650 n h641 hN

def H1 : Prop :=
  ∀ n : ℕ, 500 < n → n ≤ 650 →
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (n : ℤ) = 1

def H2 : Prop :=
  ∀ n : ℕ, 650 < n →
    ∃ (p : ℕ) (hp : p.Prime), Odd p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧
      @legendreSym p ⟨hp⟩ (n : ℤ) = 1

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a190898_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 650 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a190898_R1_H2_R1
