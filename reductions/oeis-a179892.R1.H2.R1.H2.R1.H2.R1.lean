import OMAReductions.R_oeis_a179892_R1_H2_R1_H2_R1
import Mathlib

/-
  Every odd n with 471 ≤ n ≤ 770 satisfies oeis-a179892.
  The leftover is every odd n > 770.
-/

namespace OMA.R_oeis_a179892_R1_H2_R1_H2_R1_H2_R1

private theorem exists_471 (_ : Odd 471) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 471 :=
  ⟨3, 5, 463, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 (hodd : Odd 472) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 472 :=
  absurd hodd (by decide)
private theorem exists_473 (_ : Odd 473) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 473 :=
  ⟨3, 7, 463, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 (hodd : Odd 474) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 474 :=
  absurd hodd (by decide)
private theorem exists_475 (_ : Odd 475) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 475 :=
  ⟨3, 11, 461, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 (hodd : Odd 476) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 476 :=
  absurd hodd (by decide)
private theorem exists_477 (_ : Odd 477) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 477 :=
  ⟨3, 11, 463, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 (hodd : Odd 478) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 478 :=
  absurd hodd (by decide)
private theorem exists_479 (_ : Odd 479) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 479 :=
  ⟨3, 13, 463, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 (hodd : Odd 480) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 480 :=
  absurd hodd (by decide)
private theorem exists_481 (_ : Odd 481) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 481 :=
  ⟨3, 17, 461, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 (hodd : Odd 482) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 482 :=
  absurd hodd (by decide)
private theorem exists_483 (_ : Odd 483) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 483 :=
  ⟨3, 17, 463, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 (hodd : Odd 484) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 484 :=
  absurd hodd (by decide)
private theorem exists_485 (_ : Odd 485) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 485 :=
  ⟨3, 19, 463, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 (hodd : Odd 486) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 486 :=
  absurd hodd (by decide)
private theorem exists_487 (_ : Odd 487) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 487 :=
  ⟨3, 137, 347, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 (hodd : Odd 488) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 488 :=
  absurd hodd (by decide)
private theorem exists_489 (_ : Odd 489) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 489 :=
  ⟨3, 137, 349, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 (hodd : Odd 490) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 490 :=
  absurd hodd (by decide)
private theorem exists_491 (_ : Odd 491) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 491 :=
  ⟨3, 139, 349, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 (hodd : Odd 492) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 492 :=
  absurd hodd (by decide)
private theorem exists_493 (_ : Odd 493) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 493 :=
  ⟨3, 29, 461, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 (hodd : Odd 494) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 494 :=
  absurd hodd (by decide)
private theorem exists_495 (_ : Odd 495) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 495 :=
  ⟨3, 29, 463, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 (hodd : Odd 496) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 496 :=
  absurd hodd (by decide)
private theorem exists_497 (_ : Odd 497) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 497 :=
  ⟨3, 31, 463, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 (hodd : Odd 498) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 498 :=
  absurd hodd (by decide)
private theorem exists_499 (_ : Odd 499) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 499 :=
  ⟨3, 149, 347, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 (hodd : Odd 500) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 500 :=
  absurd hodd (by decide)
private theorem exists_501 (_ : Odd 501) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 501 :=
  ⟨3, 149, 349, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_502 (hodd : Odd 502) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 502 :=
  absurd hodd (by decide)
private theorem exists_503 (_ : Odd 503) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 503 :=
  ⟨3, 151, 349, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 (hodd : Odd 504) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 504 :=
  absurd hodd (by decide)
private theorem exists_505 (_ : Odd 505) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 505 :=
  ⟨3, 41, 461, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_506 (hodd : Odd 506) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 506 :=
  absurd hodd (by decide)
private theorem exists_507 (_ : Odd 507) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 507 :=
  ⟨3, 41, 463, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_508 (hodd : Odd 508) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 508 :=
  absurd hodd (by decide)
private theorem exists_509 (_ : Odd 509) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 509 :=
  ⟨3, 43, 463, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_510 (hodd : Odd 510) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 510 :=
  absurd hodd (by decide)
private theorem exists_511 (_ : Odd 511) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 511 :=
  ⟨3, 197, 311, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_512 (hodd : Odd 512) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 512 :=
  absurd hodd (by decide)
private theorem exists_513 (_ : Odd 513) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 513 :=
  ⟨3, 197, 313, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_514 (hodd : Odd 514) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 514 :=
  absurd hodd (by decide)
private theorem exists_515 (_ : Odd 515) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 515 :=
  ⟨3, 199, 313, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_516 (hodd : Odd 516) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 516 :=
  absurd hodd (by decide)
private theorem exists_517 (_ : Odd 517) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 517 :=
  ⟨5, 199, 313, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_518 (hodd : Odd 518) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 518 :=
  absurd hodd (by decide)
private theorem exists_519 (_ : Odd 519) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 519 :=
  ⟨7, 199, 313, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_520 (hodd : Odd 520) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 520 :=
  absurd hodd (by decide)
private theorem exists_521 (_ : Odd 521) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 521 :=
  ⟨11, 197, 313, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_522 (hodd : Odd 522) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 522 :=
  absurd hodd (by decide)
private theorem exists_523 (_ : Odd 523) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 523 :=
  ⟨3, 59, 461, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 (hodd : Odd 524) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 524 :=
  absurd hodd (by decide)
private theorem exists_525 (_ : Odd 525) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 525 :=
  ⟨3, 59, 463, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_526 (hodd : Odd 526) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 526 :=
  absurd hodd (by decide)
private theorem exists_527 (_ : Odd 527) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 527 :=
  ⟨3, 61, 463, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_528 (hodd : Odd 528) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 528 :=
  absurd hodd (by decide)
private theorem exists_529 (_ : Odd 529) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 529 :=
  ⟨3, 5, 521, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_530 (hodd : Odd 530) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 530 :=
  absurd hodd (by decide)
private theorem exists_531 (_ : Odd 531) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 531 :=
  ⟨3, 5, 523, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_532 (hodd : Odd 532) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 532 :=
  absurd hodd (by decide)
private theorem exists_533 (_ : Odd 533) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 533 :=
  ⟨3, 7, 523, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_534 (hodd : Odd 534) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 534 :=
  absurd hodd (by decide)
private theorem exists_535 (_ : Odd 535) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 535 :=
  ⟨3, 11, 521, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_536 (hodd : Odd 536) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 536 :=
  absurd hodd (by decide)
private theorem exists_537 (_ : Odd 537) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 537 :=
  ⟨3, 11, 523, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_538 (hodd : Odd 538) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 538 :=
  absurd hodd (by decide)
private theorem exists_539 (_ : Odd 539) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 539 :=
  ⟨3, 13, 523, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_540 (hodd : Odd 540) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 540 :=
  absurd hodd (by decide)
private theorem exists_541 (_ : Odd 541) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 541 :=
  ⟨3, 17, 521, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_542 (hodd : Odd 542) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 542 :=
  absurd hodd (by decide)
private theorem exists_543 (_ : Odd 543) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 543 :=
  ⟨3, 17, 523, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_544 (hodd : Odd 544) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 544 :=
  absurd hodd (by decide)
private theorem exists_545 (_ : Odd 545) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 545 :=
  ⟨3, 19, 523, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_546 (hodd : Odd 546) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 546 :=
  absurd hodd (by decide)
private theorem exists_547 (_ : Odd 547) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 547 :=
  ⟨3, 197, 347, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 (hodd : Odd 548) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 548 :=
  absurd hodd (by decide)
private theorem exists_549 (_ : Odd 549) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 549 :=
  ⟨3, 197, 349, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_550 (hodd : Odd 550) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 550 :=
  absurd hodd (by decide)
private theorem exists_551 (_ : Odd 551) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 551 :=
  ⟨3, 199, 349, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_552 (hodd : Odd 552) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 552 :=
  absurd hodd (by decide)
private theorem exists_553 (_ : Odd 553) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 553 :=
  ⟨3, 29, 521, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_554 (hodd : Odd 554) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 554 :=
  absurd hodd (by decide)
private theorem exists_555 (_ : Odd 555) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 555 :=
  ⟨3, 29, 523, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_556 (hodd : Odd 556) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 556 :=
  absurd hodd (by decide)
private theorem exists_557 (_ : Odd 557) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 557 :=
  ⟨3, 31, 523, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_558 (hodd : Odd 558) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 558 :=
  absurd hodd (by decide)
private theorem exists_559 (_ : Odd 559) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 559 :=
  ⟨3, 137, 419, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_560 (hodd : Odd 560) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 560 :=
  absurd hodd (by decide)
private theorem exists_561 (_ : Odd 561) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 561 :=
  ⟨3, 137, 421, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_562 (hodd : Odd 562) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 562 :=
  absurd hodd (by decide)
private theorem exists_563 (_ : Odd 563) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 563 :=
  ⟨3, 139, 421, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 (hodd : Odd 564) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 564 :=
  absurd hodd (by decide)
private theorem exists_565 (_ : Odd 565) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 565 :=
  ⟨3, 41, 521, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_566 (hodd : Odd 566) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 566 :=
  absurd hodd (by decide)
private theorem exists_567 (_ : Odd 567) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 567 :=
  ⟨3, 41, 523, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_568 (hodd : Odd 568) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 568 :=
  absurd hodd (by decide)
private theorem exists_569 (_ : Odd 569) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 569 :=
  ⟨3, 43, 523, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_570 (hodd : Odd 570) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 570 :=
  absurd hodd (by decide)
private theorem exists_571 (_ : Odd 571) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 571 :=
  ⟨3, 107, 461, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 (hodd : Odd 572) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 572 :=
  absurd hodd (by decide)
private theorem exists_573 (_ : Odd 573) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 573 :=
  ⟨3, 107, 463, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 (hodd : Odd 574) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 574 :=
  absurd hodd (by decide)
private theorem exists_575 (_ : Odd 575) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 575 :=
  ⟨3, 109, 463, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 (hodd : Odd 576) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 576 :=
  absurd hodd (by decide)
private theorem exists_577 (_ : Odd 577) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 577 :=
  ⟨3, 5, 569, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 (hodd : Odd 578) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 578 :=
  absurd hodd (by decide)
private theorem exists_579 (_ : Odd 579) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 579 :=
  ⟨3, 5, 571, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 (hodd : Odd 580) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 580 :=
  absurd hodd (by decide)
private theorem exists_581 (_ : Odd 581) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 581 :=
  ⟨3, 7, 571, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 (hodd : Odd 582) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 582 :=
  absurd hodd (by decide)
private theorem exists_583 (_ : Odd 583) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 583 :=
  ⟨3, 11, 569, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 (hodd : Odd 584) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 584 :=
  absurd hodd (by decide)
private theorem exists_585 (_ : Odd 585) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 585 :=
  ⟨3, 11, 571, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 (hodd : Odd 586) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 586 :=
  absurd hodd (by decide)
private theorem exists_587 (_ : Odd 587) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 587 :=
  ⟨3, 13, 571, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 (hodd : Odd 588) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 588 :=
  absurd hodd (by decide)
private theorem exists_589 (_ : Odd 589) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 589 :=
  ⟨3, 17, 569, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 (hodd : Odd 590) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 590 :=
  absurd hodd (by decide)
private theorem exists_591 (_ : Odd 591) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 591 :=
  ⟨3, 17, 571, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 (hodd : Odd 592) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 592 :=
  absurd hodd (by decide)
private theorem exists_593 (_ : Odd 593) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 593 :=
  ⟨3, 19, 571, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 (hodd : Odd 594) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 594 :=
  absurd hodd (by decide)
private theorem exists_595 (_ : Odd 595) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 595 :=
  ⟨3, 71, 521, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 (hodd : Odd 596) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 596 :=
  absurd hodd (by decide)
private theorem exists_597 (_ : Odd 597) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 597 :=
  ⟨3, 71, 523, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 (hodd : Odd 598) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 598 :=
  absurd hodd (by decide)
private theorem exists_599 (_ : Odd 599) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 599 :=
  ⟨3, 73, 523, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 (hodd : Odd 600) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 600 :=
  absurd hodd (by decide)
private theorem exists_601 (_ : Odd 601) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 601 :=
  ⟨3, 29, 569, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 (hodd : Odd 602) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 602 :=
  absurd hodd (by decide)
private theorem exists_603 (_ : Odd 603) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 603 :=
  ⟨3, 29, 571, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 (hodd : Odd 604) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 604 :=
  absurd hodd (by decide)
private theorem exists_605 (_ : Odd 605) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 605 :=
  ⟨3, 31, 571, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 (hodd : Odd 606) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 606 :=
  absurd hodd (by decide)
private theorem exists_607 (_ : Odd 607) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 607 :=
  ⟨3, 5, 599, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 (hodd : Odd 608) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 608 :=
  absurd hodd (by decide)
private theorem exists_609 (_ : Odd 609) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 609 :=
  ⟨3, 5, 601, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 (hodd : Odd 610) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 610 :=
  absurd hodd (by decide)
private theorem exists_611 (_ : Odd 611) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 611 :=
  ⟨3, 7, 601, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 (hodd : Odd 612) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 612 :=
  absurd hodd (by decide)
private theorem exists_613 (_ : Odd 613) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 613 :=
  ⟨3, 11, 599, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 (hodd : Odd 614) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 614 :=
  absurd hodd (by decide)
private theorem exists_615 (_ : Odd 615) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 615 :=
  ⟨3, 11, 601, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_616 (hodd : Odd 616) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 616 :=
  absurd hodd (by decide)
private theorem exists_617 (_ : Odd 617) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 617 :=
  ⟨3, 13, 601, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 (hodd : Odd 618) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 618 :=
  absurd hodd (by decide)
private theorem exists_619 (_ : Odd 619) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 619 :=
  ⟨3, 17, 599, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 (hodd : Odd 620) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 620 :=
  absurd hodd (by decide)
private theorem exists_621 (_ : Odd 621) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 621 :=
  ⟨3, 17, 601, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_622 (hodd : Odd 622) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 622 :=
  absurd hodd (by decide)
private theorem exists_623 (_ : Odd 623) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 623 :=
  ⟨3, 19, 601, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_624 (hodd : Odd 624) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 624 :=
  absurd hodd (by decide)
private theorem exists_625 (_ : Odd 625) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 625 :=
  ⟨3, 5, 617, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_626 (hodd : Odd 626) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 626 :=
  absurd hodd (by decide)
private theorem exists_627 (_ : Odd 627) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 627 :=
  ⟨3, 5, 619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 (hodd : Odd 628) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 628 :=
  absurd hodd (by decide)
private theorem exists_629 (_ : Odd 629) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 629 :=
  ⟨3, 7, 619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 (hodd : Odd 630) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 630 :=
  absurd hodd (by decide)
private theorem exists_631 (_ : Odd 631) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 631 :=
  ⟨3, 11, 617, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 (hodd : Odd 632) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 632 :=
  absurd hodd (by decide)
private theorem exists_633 (_ : Odd 633) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 633 :=
  ⟨3, 11, 619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_634 (hodd : Odd 634) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 634 :=
  absurd hodd (by decide)
private theorem exists_635 (_ : Odd 635) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 635 :=
  ⟨3, 13, 619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_636 (hodd : Odd 636) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 636 :=
  absurd hodd (by decide)
private theorem exists_637 (_ : Odd 637) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 637 :=
  ⟨3, 17, 617, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_638 (hodd : Odd 638) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 638 :=
  absurd hodd (by decide)
private theorem exists_639 (_ : Odd 639) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 639 :=
  ⟨3, 17, 619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_640 (hodd : Odd 640) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 640 :=
  absurd hodd (by decide)
private theorem exists_641 (_ : Odd 641) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 641 :=
  ⟨3, 19, 619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 (hodd : Odd 642) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 642 :=
  absurd hodd (by decide)
private theorem exists_643 (_ : Odd 643) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 643 :=
  ⟨3, 41, 599, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 (hodd : Odd 644) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 644 :=
  absurd hodd (by decide)
private theorem exists_645 (_ : Odd 645) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 645 :=
  ⟨3, 41, 601, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_646 (hodd : Odd 646) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 646 :=
  absurd hodd (by decide)
private theorem exists_647 (_ : Odd 647) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 647 :=
  ⟨3, 43, 601, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 (hodd : Odd 648) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 648 :=
  absurd hodd (by decide)
private theorem exists_649 (_ : Odd 649) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 649 :=
  ⟨3, 5, 641, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_650 (hodd : Odd 650) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 650 :=
  absurd hodd (by decide)
private theorem exists_651 (_ : Odd 651) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 651 :=
  ⟨3, 5, 643, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_652 (hodd : Odd 652) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 652 :=
  absurd hodd (by decide)
private theorem exists_653 (_ : Odd 653) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 653 :=
  ⟨3, 7, 643, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 (hodd : Odd 654) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 654 :=
  absurd hodd (by decide)
private theorem exists_655 (_ : Odd 655) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 655 :=
  ⟨3, 11, 641, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_656 (hodd : Odd 656) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 656 :=
  absurd hodd (by decide)
private theorem exists_657 (_ : Odd 657) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 657 :=
  ⟨3, 11, 643, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_658 (hodd : Odd 658) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 658 :=
  absurd hodd (by decide)
private theorem exists_659 (_ : Odd 659) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 659 :=
  ⟨3, 13, 643, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 (hodd : Odd 660) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 660 :=
  absurd hodd (by decide)
private theorem exists_661 (_ : Odd 661) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 661 :=
  ⟨3, 17, 641, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_662 (hodd : Odd 662) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 662 :=
  absurd hodd (by decide)
private theorem exists_663 (_ : Odd 663) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 663 :=
  ⟨3, 17, 643, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_664 (hodd : Odd 664) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 664 :=
  absurd hodd (by decide)
private theorem exists_665 (_ : Odd 665) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 665 :=
  ⟨3, 19, 643, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_666 (hodd : Odd 666) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 666 :=
  absurd hodd (by decide)
private theorem exists_667 (_ : Odd 667) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 667 :=
  ⟨3, 5, 659, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_668 (hodd : Odd 668) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 668 :=
  absurd hodd (by decide)
private theorem exists_669 (_ : Odd 669) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 669 :=
  ⟨3, 5, 661, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_670 (hodd : Odd 670) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 670 :=
  absurd hodd (by decide)
private theorem exists_671 (_ : Odd 671) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 671 :=
  ⟨3, 7, 661, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_672 (hodd : Odd 672) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 672 :=
  absurd hodd (by decide)
private theorem exists_673 (_ : Odd 673) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 673 :=
  ⟨3, 11, 659, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_674 (hodd : Odd 674) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 674 :=
  absurd hodd (by decide)
private theorem exists_675 (_ : Odd 675) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 675 :=
  ⟨3, 11, 661, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_676 (hodd : Odd 676) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 676 :=
  absurd hodd (by decide)
private theorem exists_677 (_ : Odd 677) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 677 :=
  ⟨3, 13, 661, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 (hodd : Odd 678) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 678 :=
  absurd hodd (by decide)
private theorem exists_679 (_ : Odd 679) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 679 :=
  ⟨3, 17, 659, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_680 (hodd : Odd 680) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 680 :=
  absurd hodd (by decide)
private theorem exists_681 (_ : Odd 681) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 681 :=
  ⟨3, 17, 661, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_682 (hodd : Odd 682) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 682 :=
  absurd hodd (by decide)
private theorem exists_683 (_ : Odd 683) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 683 :=
  ⟨3, 19, 661, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_684 (hodd : Odd 684) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 684 :=
  absurd hodd (by decide)
private theorem exists_685 (_ : Odd 685) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 685 :=
  ⟨3, 41, 641, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_686 (hodd : Odd 686) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 686 :=
  absurd hodd (by decide)
private theorem exists_687 (_ : Odd 687) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 687 :=
  ⟨3, 41, 643, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_688 (hodd : Odd 688) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 688 :=
  absurd hodd (by decide)
private theorem exists_689 (_ : Odd 689) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 689 :=
  ⟨3, 43, 643, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_690 (hodd : Odd 690) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 690 :=
  absurd hodd (by decide)
private theorem exists_691 (_ : Odd 691) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 691 :=
  ⟨3, 29, 659, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_692 (hodd : Odd 692) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 692 :=
  absurd hodd (by decide)
private theorem exists_693 (_ : Odd 693) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 693 :=
  ⟨3, 29, 661, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_694 (hodd : Odd 694) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 694 :=
  absurd hodd (by decide)
private theorem exists_695 (_ : Odd 695) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 695 :=
  ⟨3, 31, 661, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_696 (hodd : Odd 696) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 696 :=
  absurd hodd (by decide)
private theorem exists_697 (_ : Odd 697) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 697 :=
  ⟨5, 31, 661, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_698 (hodd : Odd 698) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 698 :=
  absurd hodd (by decide)
private theorem exists_699 (_ : Odd 699) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 699 :=
  ⟨3, 347, 349, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_700 (hodd : Odd 700) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 700 :=
  absurd hodd (by decide)
private theorem exists_701 (_ : Odd 701) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 701 :=
  ⟨5, 347, 349, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_702 (hodd : Odd 702) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 702 :=
  absurd hodd (by decide)
private theorem exists_703 (_ : Odd 703) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 703 :=
  ⟨3, 41, 659, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_704 (hodd : Odd 704) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 704 :=
  absurd hodd (by decide)
private theorem exists_705 (_ : Odd 705) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 705 :=
  ⟨3, 41, 661, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_706 (hodd : Odd 706) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 706 :=
  absurd hodd (by decide)
private theorem exists_707 (_ : Odd 707) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 707 :=
  ⟨3, 43, 661, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_708 (hodd : Odd 708) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 708 :=
  absurd hodd (by decide)
private theorem exists_709 (_ : Odd 709) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 709 :=
  ⟨3, 107, 599, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_710 (hodd : Odd 710) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 710 :=
  absurd hodd (by decide)
private theorem exists_711 (_ : Odd 711) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 711 :=
  ⟨3, 107, 601, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_712 (hodd : Odd 712) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 712 :=
  absurd hodd (by decide)
private theorem exists_713 (_ : Odd 713) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 713 :=
  ⟨3, 109, 601, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_714 (hodd : Odd 714) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 714 :=
  absurd hodd (by decide)
private theorem exists_715 (_ : Odd 715) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 715 :=
  ⟨3, 71, 641, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_716 (hodd : Odd 716) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 716 :=
  absurd hodd (by decide)
private theorem exists_717 (_ : Odd 717) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 717 :=
  ⟨3, 71, 643, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_718 (hodd : Odd 718) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 718 :=
  absurd hodd (by decide)
private theorem exists_719 (_ : Odd 719) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 719 :=
  ⟨3, 73, 643, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 (hodd : Odd 720) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 720 :=
  absurd hodd (by decide)
private theorem exists_721 (_ : Odd 721) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 721 :=
  ⟨3, 59, 659, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_722 (hodd : Odd 722) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 722 :=
  absurd hodd (by decide)
private theorem exists_723 (_ : Odd 723) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 723 :=
  ⟨3, 59, 661, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_724 (hodd : Odd 724) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 724 :=
  absurd hodd (by decide)
private theorem exists_725 (_ : Odd 725) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 725 :=
  ⟨3, 61, 661, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_726 (hodd : Odd 726) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 726 :=
  absurd hodd (by decide)
private theorem exists_727 (_ : Odd 727) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 727 :=
  ⟨3, 107, 617, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_728 (hodd : Odd 728) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 728 :=
  absurd hodd (by decide)
private theorem exists_729 (_ : Odd 729) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 729 :=
  ⟨3, 107, 619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_730 (hodd : Odd 730) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 730 :=
  absurd hodd (by decide)
private theorem exists_731 (_ : Odd 731) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 731 :=
  ⟨3, 109, 619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_732 (hodd : Odd 732) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 732 :=
  absurd hodd (by decide)
private theorem exists_733 (_ : Odd 733) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 733 :=
  ⟨3, 71, 659, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_734 (hodd : Odd 734) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 734 :=
  absurd hodd (by decide)
private theorem exists_735 (_ : Odd 735) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 735 :=
  ⟨3, 71, 661, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_736 (hodd : Odd 736) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 736 :=
  absurd hodd (by decide)
private theorem exists_737 (_ : Odd 737) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 737 :=
  ⟨3, 73, 661, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_738 (hodd : Odd 738) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 738 :=
  absurd hodd (by decide)
private theorem exists_739 (_ : Odd 739) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 739 :=
  ⟨3, 137, 599, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_740 (hodd : Odd 740) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 740 :=
  absurd hodd (by decide)
private theorem exists_741 (_ : Odd 741) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 741 :=
  ⟨3, 137, 601, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_742 (hodd : Odd 742) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 742 :=
  absurd hodd (by decide)
private theorem exists_743 (_ : Odd 743) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 743 :=
  ⟨3, 139, 601, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_744 (hodd : Odd 744) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 744 :=
  absurd hodd (by decide)
private theorem exists_745 (_ : Odd 745) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 745 :=
  ⟨3, 101, 641, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_746 (hodd : Odd 746) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 746 :=
  absurd hodd (by decide)
private theorem exists_747 (_ : Odd 747) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 747 :=
  ⟨3, 101, 643, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_748 (hodd : Odd 748) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 748 :=
  absurd hodd (by decide)
private theorem exists_749 (_ : Odd 749) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 749 :=
  ⟨3, 103, 643, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_750 (hodd : Odd 750) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 750 :=
  absurd hodd (by decide)
private theorem exists_751 (_ : Odd 751) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 751 :=
  ⟨3, 107, 641, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_752 (hodd : Odd 752) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 752 :=
  absurd hodd (by decide)
private theorem exists_753 (_ : Odd 753) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 753 :=
  ⟨3, 107, 643, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_754 (hodd : Odd 754) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 754 :=
  absurd hodd (by decide)
private theorem exists_755 (_ : Odd 755) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 755 :=
  ⟨3, 109, 643, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_756 (hodd : Odd 756) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 756 :=
  absurd hodd (by decide)
private theorem exists_757 (_ : Odd 757) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 757 :=
  ⟨3, 137, 617, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_758 (hodd : Odd 758) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 758 :=
  absurd hodd (by decide)
private theorem exists_759 (_ : Odd 759) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 759 :=
  ⟨3, 137, 619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_760 (hodd : Odd 760) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 760 :=
  absurd hodd (by decide)
private theorem exists_761 (_ : Odd 761) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 761 :=
  ⟨3, 139, 619, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_762 (hodd : Odd 762) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 762 :=
  absurd hodd (by decide)
private theorem exists_763 (_ : Odd 763) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 763 :=
  ⟨3, 101, 659, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_764 (hodd : Odd 764) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 764 :=
  absurd hodd (by decide)
private theorem exists_765 (_ : Odd 765) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 765 :=
  ⟨3, 101, 661, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_766 (hodd : Odd 766) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 766 :=
  absurd hodd (by decide)
private theorem exists_767 (_ : Odd 767) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 767 :=
  ⟨3, 103, 661, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, ⟨by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_768 (hodd : Odd 768) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 768 :=
  absurd hodd (by decide)
private theorem exists_769 (_ : Odd 769) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 769 :=
  ⟨3, 107, 659, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, ⟨by norm_num, Or.inl (by norm_num)⟩, by norm_num, by norm_num, by norm_num⟩
private theorem exists_770 (hodd : Odd 770) : ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = 770 :=
  absurd hodd (by decide)
private theorem exists_block_471_490 (n : ℕ) (hlo : 471 ≤ n) (hhi : n ≤ 490) (hodd : Odd n) :
    ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_471 hodd
  · exact exists_472 hodd
  · exact exists_473 hodd
  · exact exists_474 hodd
  · exact exists_475 hodd
  · exact exists_476 hodd
  · exact exists_477 hodd
  · exact exists_478 hodd
  · exact exists_479 hodd
  · exact exists_480 hodd
  · exact exists_481 hodd
  · exact exists_482 hodd
  · exact exists_483 hodd
  · exact exists_484 hodd
  · exact exists_485 hodd
  · exact exists_486 hodd
  · exact exists_487 hodd
  · exact exists_488 hodd
  · exact exists_489 hodd
  · exact exists_490 hodd
private theorem exists_block_491_510 (n : ℕ) (hlo : 491 ≤ n) (hhi : n ≤ 510) (hodd : Odd n) :
    ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_491 hodd
  · exact exists_492 hodd
  · exact exists_493 hodd
  · exact exists_494 hodd
  · exact exists_495 hodd
  · exact exists_496 hodd
  · exact exists_497 hodd
  · exact exists_498 hodd
  · exact exists_499 hodd
  · exact exists_500 hodd
  · exact exists_501 hodd
  · exact exists_502 hodd
  · exact exists_503 hodd
  · exact exists_504 hodd
  · exact exists_505 hodd
  · exact exists_506 hodd
  · exact exists_507 hodd
  · exact exists_508 hodd
  · exact exists_509 hodd
  · exact exists_510 hodd
private theorem exists_block_511_530 (n : ℕ) (hlo : 511 ≤ n) (hhi : n ≤ 530) (hodd : Odd n) :
    ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_511 hodd
  · exact exists_512 hodd
  · exact exists_513 hodd
  · exact exists_514 hodd
  · exact exists_515 hodd
  · exact exists_516 hodd
  · exact exists_517 hodd
  · exact exists_518 hodd
  · exact exists_519 hodd
  · exact exists_520 hodd
  · exact exists_521 hodd
  · exact exists_522 hodd
  · exact exists_523 hodd
  · exact exists_524 hodd
  · exact exists_525 hodd
  · exact exists_526 hodd
  · exact exists_527 hodd
  · exact exists_528 hodd
  · exact exists_529 hodd
  · exact exists_530 hodd
private theorem exists_block_531_550 (n : ℕ) (hlo : 531 ≤ n) (hhi : n ≤ 550) (hodd : Odd n) :
    ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_531 hodd
  · exact exists_532 hodd
  · exact exists_533 hodd
  · exact exists_534 hodd
  · exact exists_535 hodd
  · exact exists_536 hodd
  · exact exists_537 hodd
  · exact exists_538 hodd
  · exact exists_539 hodd
  · exact exists_540 hodd
  · exact exists_541 hodd
  · exact exists_542 hodd
  · exact exists_543 hodd
  · exact exists_544 hodd
  · exact exists_545 hodd
  · exact exists_546 hodd
  · exact exists_547 hodd
  · exact exists_548 hodd
  · exact exists_549 hodd
  · exact exists_550 hodd
private theorem exists_block_551_570 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 570) (hodd : Odd n) :
    ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_551 hodd
  · exact exists_552 hodd
  · exact exists_553 hodd
  · exact exists_554 hodd
  · exact exists_555 hodd
  · exact exists_556 hodd
  · exact exists_557 hodd
  · exact exists_558 hodd
  · exact exists_559 hodd
  · exact exists_560 hodd
  · exact exists_561 hodd
  · exact exists_562 hodd
  · exact exists_563 hodd
  · exact exists_564 hodd
  · exact exists_565 hodd
  · exact exists_566 hodd
  · exact exists_567 hodd
  · exact exists_568 hodd
  · exact exists_569 hodd
  · exact exists_570 hodd
private theorem exists_block_571_590 (n : ℕ) (hlo : 571 ≤ n) (hhi : n ≤ 590) (hodd : Odd n) :
    ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_571 hodd
  · exact exists_572 hodd
  · exact exists_573 hodd
  · exact exists_574 hodd
  · exact exists_575 hodd
  · exact exists_576 hodd
  · exact exists_577 hodd
  · exact exists_578 hodd
  · exact exists_579 hodd
  · exact exists_580 hodd
  · exact exists_581 hodd
  · exact exists_582 hodd
  · exact exists_583 hodd
  · exact exists_584 hodd
  · exact exists_585 hodd
  · exact exists_586 hodd
  · exact exists_587 hodd
  · exact exists_588 hodd
  · exact exists_589 hodd
  · exact exists_590 hodd
private theorem exists_block_591_610 (n : ℕ) (hlo : 591 ≤ n) (hhi : n ≤ 610) (hodd : Odd n) :
    ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_591 hodd
  · exact exists_592 hodd
  · exact exists_593 hodd
  · exact exists_594 hodd
  · exact exists_595 hodd
  · exact exists_596 hodd
  · exact exists_597 hodd
  · exact exists_598 hodd
  · exact exists_599 hodd
  · exact exists_600 hodd
  · exact exists_601 hodd
  · exact exists_602 hodd
  · exact exists_603 hodd
  · exact exists_604 hodd
  · exact exists_605 hodd
  · exact exists_606 hodd
  · exact exists_607 hodd
  · exact exists_608 hodd
  · exact exists_609 hodd
  · exact exists_610 hodd
private theorem exists_block_611_630 (n : ℕ) (hlo : 611 ≤ n) (hhi : n ≤ 630) (hodd : Odd n) :
    ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_611 hodd
  · exact exists_612 hodd
  · exact exists_613 hodd
  · exact exists_614 hodd
  · exact exists_615 hodd
  · exact exists_616 hodd
  · exact exists_617 hodd
  · exact exists_618 hodd
  · exact exists_619 hodd
  · exact exists_620 hodd
  · exact exists_621 hodd
  · exact exists_622 hodd
  · exact exists_623 hodd
  · exact exists_624 hodd
  · exact exists_625 hodd
  · exact exists_626 hodd
  · exact exists_627 hodd
  · exact exists_628 hodd
  · exact exists_629 hodd
  · exact exists_630 hodd
private theorem exists_block_631_650 (n : ℕ) (hlo : 631 ≤ n) (hhi : n ≤ 650) (hodd : Odd n) :
    ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_631 hodd
  · exact exists_632 hodd
  · exact exists_633 hodd
  · exact exists_634 hodd
  · exact exists_635 hodd
  · exact exists_636 hodd
  · exact exists_637 hodd
  · exact exists_638 hodd
  · exact exists_639 hodd
  · exact exists_640 hodd
  · exact exists_641 hodd
  · exact exists_642 hodd
  · exact exists_643 hodd
  · exact exists_644 hodd
  · exact exists_645 hodd
  · exact exists_646 hodd
  · exact exists_647 hodd
  · exact exists_648 hodd
  · exact exists_649 hodd
  · exact exists_650 hodd
private theorem exists_block_651_670 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 670) (hodd : Odd n) :
    ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_651 hodd
  · exact exists_652 hodd
  · exact exists_653 hodd
  · exact exists_654 hodd
  · exact exists_655 hodd
  · exact exists_656 hodd
  · exact exists_657 hodd
  · exact exists_658 hodd
  · exact exists_659 hodd
  · exact exists_660 hodd
  · exact exists_661 hodd
  · exact exists_662 hodd
  · exact exists_663 hodd
  · exact exists_664 hodd
  · exact exists_665 hodd
  · exact exists_666 hodd
  · exact exists_667 hodd
  · exact exists_668 hodd
  · exact exists_669 hodd
  · exact exists_670 hodd
private theorem exists_block_671_690 (n : ℕ) (hlo : 671 ≤ n) (hhi : n ≤ 690) (hodd : Odd n) :
    ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_671 hodd
  · exact exists_672 hodd
  · exact exists_673 hodd
  · exact exists_674 hodd
  · exact exists_675 hodd
  · exact exists_676 hodd
  · exact exists_677 hodd
  · exact exists_678 hodd
  · exact exists_679 hodd
  · exact exists_680 hodd
  · exact exists_681 hodd
  · exact exists_682 hodd
  · exact exists_683 hodd
  · exact exists_684 hodd
  · exact exists_685 hodd
  · exact exists_686 hodd
  · exact exists_687 hodd
  · exact exists_688 hodd
  · exact exists_689 hodd
  · exact exists_690 hodd
private theorem exists_block_691_710 (n : ℕ) (hlo : 691 ≤ n) (hhi : n ≤ 710) (hodd : Odd n) :
    ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_691 hodd
  · exact exists_692 hodd
  · exact exists_693 hodd
  · exact exists_694 hodd
  · exact exists_695 hodd
  · exact exists_696 hodd
  · exact exists_697 hodd
  · exact exists_698 hodd
  · exact exists_699 hodd
  · exact exists_700 hodd
  · exact exists_701 hodd
  · exact exists_702 hodd
  · exact exists_703 hodd
  · exact exists_704 hodd
  · exact exists_705 hodd
  · exact exists_706 hodd
  · exact exists_707 hodd
  · exact exists_708 hodd
  · exact exists_709 hodd
  · exact exists_710 hodd
private theorem exists_block_711_730 (n : ℕ) (hlo : 711 ≤ n) (hhi : n ≤ 730) (hodd : Odd n) :
    ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_711 hodd
  · exact exists_712 hodd
  · exact exists_713 hodd
  · exact exists_714 hodd
  · exact exists_715 hodd
  · exact exists_716 hodd
  · exact exists_717 hodd
  · exact exists_718 hodd
  · exact exists_719 hodd
  · exact exists_720 hodd
  · exact exists_721 hodd
  · exact exists_722 hodd
  · exact exists_723 hodd
  · exact exists_724 hodd
  · exact exists_725 hodd
  · exact exists_726 hodd
  · exact exists_727 hodd
  · exact exists_728 hodd
  · exact exists_729 hodd
  · exact exists_730 hodd
private theorem exists_block_731_750 (n : ℕ) (hlo : 731 ≤ n) (hhi : n ≤ 750) (hodd : Odd n) :
    ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_731 hodd
  · exact exists_732 hodd
  · exact exists_733 hodd
  · exact exists_734 hodd
  · exact exists_735 hodd
  · exact exists_736 hodd
  · exact exists_737 hodd
  · exact exists_738 hodd
  · exact exists_739 hodd
  · exact exists_740 hodd
  · exact exists_741 hodd
  · exact exists_742 hodd
  · exact exists_743 hodd
  · exact exists_744 hodd
  · exact exists_745 hodd
  · exact exists_746 hodd
  · exact exists_747 hodd
  · exact exists_748 hodd
  · exact exists_749 hodd
  · exact exists_750 hodd
private theorem exists_block_751_770 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 770) (hodd : Odd n) :
    ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_751 hodd
  · exact exists_752 hodd
  · exact exists_753 hodd
  · exact exists_754 hodd
  · exact exists_755 hodd
  · exact exists_756 hodd
  · exact exists_757 hodd
  · exact exists_758 hodd
  · exact exists_759 hodd
  · exact exists_760 hodd
  · exact exists_761 hodd
  · exact exists_762 hodd
  · exact exists_763 hodd
  · exact exists_764 hodd
  · exact exists_765 hodd
  · exact exists_766 hodd
  · exact exists_767 hodd
  · exact exists_768 hodd
  · exact exists_769 hodd
  · exact exists_770 hodd

private theorem exists_of_range (n : ℕ) (hn : 470 < n) (hN : n ≤ 770) (hodd : Odd n) :
    ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = n := by
  rcases Nat.lt_or_ge n 491 with h491 | h491
  · exact exists_block_471_490 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h491) hodd
  rcases Nat.lt_or_ge n 511 with h511 | h511
  · exact exists_block_491_510 n h491 (Nat.lt_succ_iff.mp h511) hodd
  rcases Nat.lt_or_ge n 531 with h531 | h531
  · exact exists_block_511_530 n h511 (Nat.lt_succ_iff.mp h531) hodd
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact exists_block_531_550 n h531 (Nat.lt_succ_iff.mp h551) hodd
  rcases Nat.lt_or_ge n 571 with h571 | h571
  · exact exists_block_551_570 n h551 (Nat.lt_succ_iff.mp h571) hodd
  rcases Nat.lt_or_ge n 591 with h591 | h591
  · exact exists_block_571_590 n h571 (Nat.lt_succ_iff.mp h591) hodd
  rcases Nat.lt_or_ge n 611 with h611 | h611
  · exact exists_block_591_610 n h591 (Nat.lt_succ_iff.mp h611) hodd
  rcases Nat.lt_or_ge n 631 with h631 | h631
  · exact exists_block_611_630 n h611 (Nat.lt_succ_iff.mp h631) hodd
  rcases Nat.lt_or_ge n 651 with h651 | h651
  · exact exists_block_631_650 n h631 (Nat.lt_succ_iff.mp h651) hodd
  rcases Nat.lt_or_ge n 671 with h671 | h671
  · exact exists_block_651_670 n h651 (Nat.lt_succ_iff.mp h671) hodd
  rcases Nat.lt_or_ge n 691 with h691 | h691
  · exact exists_block_671_690 n h671 (Nat.lt_succ_iff.mp h691) hodd
  rcases Nat.lt_or_ge n 711 with h711 | h711
  · exact exists_block_691_710 n h691 (Nat.lt_succ_iff.mp h711) hodd
  rcases Nat.lt_or_ge n 731 with h731 | h731
  · exact exists_block_711_730 n h711 (Nat.lt_succ_iff.mp h731) hodd
  rcases Nat.lt_or_ge n 751 with h751 | h751
  · exact exists_block_731_750 n h731 (Nat.lt_succ_iff.mp h751) hodd
  exact exists_block_751_770 n h751 hN hodd

def H1 : Prop :=
  ∀ n : ℕ, 470 < n → n ≤ 770 → Odd n → ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = n

def H2 : Prop :=
  ∀ n : ℕ, 770 < n → 19 ≤ n → Odd n → ∃ p q r : ℕ, OMA.S_oeis_a179892.IsTwinPrimeMember p ∧ OMA.S_oeis_a179892.IsTwinPrimeMember q ∧ OMA.S_oeis_a179892.IsTwinPrimeMember r ∧ p < q ∧ q < r ∧ p + q + r = n

theorem H1_holds : H1 := by
  intro n hn hN hodd
  exact exists_of_range n hn hN hodd

theorem main : H1 → H2 → OMA.R_oeis_a179892_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn h19 hodd
  rcases Nat.lt_or_ge 770 n with h | h
  · exact h2 n h h19 hodd
  · exact h1 n hn h hodd

end OMA.R_oeis_a179892_R1_H2_R1_H2_R1_H2_R1
