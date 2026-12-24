import OMAReductions.R_oeis_a228428_R1_H2_R1
import Mathlib

/-
  Every n with 450 < n ≤ 600 satisfies the leftover claim H2 of oeis-a228428.R1.H2.R1, by explicit witnesses.
  The leftover is every n > 600.
-/

namespace OMA.R_oeis_a228428_R1_H2_R1_H2_R1

open OMA.S_oeis_a228428
private theorem exists_451 (h1 : 1 < 451) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 451 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 443, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 443 = 9597661 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_452 (h1 : 1 < 452) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 452 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 445, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 445 = 9683909 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_453 (h1 : 1 < 453) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 453 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 449, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 449 = 9857483 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_454 (h1 : 1 < 454) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 454 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨15, 439, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 15 + polygonal 100 439 = 9432457 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_455 (h1 : 1 < 455) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 455 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 451, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 451 = 9945587 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_456 (h1 : 1 < 456) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 456 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 445, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 445 = 9687211 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_457 (h1 : 1 < 457) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 457 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 453, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 453 = 10034083 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_458 (h1 : 1 < 458) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 458 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 452, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 452 = 9990661 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_459 (h1 : 1 < 459) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 459 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 458, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 458 = 10256453 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_460 (h1 : 1 < 460) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 460 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 457, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 457 = 10211959 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_461 (h1 : 1 < 461) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 461 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 449, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 449 = 9863311 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_462 (h1 : 1 < 462) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 462 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨38, 424, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 38 + polygonal 100 424 = 8856901 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_463 (h1 : 1 < 463) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 463 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 462, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 462 = 10436581 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_464 (h1 : 1 < 464) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 464 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨27, 437, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 27 + polygonal 100 437 = 9370579 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_465 (h1 : 1 < 465) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 465 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 449, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 449 = 9868553 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_466 (h1 : 1 < 466) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 466 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 463, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 463 = 10482151 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_467 (h1 : 1 < 467) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 467 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 463, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 463 = 10482443 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_468 (h1 : 1 < 468) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 468 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 458, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 458 = 10260827 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_469 (h1 : 1 < 469) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 469 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 457, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 457 = 10218079 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_470 (h1 : 1 < 470) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 470 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 451, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 451 = 9961607 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_471 (h1 : 1 < 471) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 471 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 470, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 470 = 10801541 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_472 (h1 : 1 < 472) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 472 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 470, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 470 = 10801639 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_473 (h1 : 1 < 473) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 473 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨25, 448, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 25 + polygonal 100 448 = 9842117 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_474 (h1 : 1 < 474) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 474 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 463, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 463 = 10487203 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_475 (h1 : 1 < 475) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 475 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 466, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 466 = 10621777 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_476 (h1 : 1 < 476) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 476 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨54, 422, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 54 + polygonal 100 422 = 8844721 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_477 (h1 : 1 < 477) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 477 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 476, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 476 = 11079377 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_478 (h1 : 1 < 478) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 478 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 472, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 472 = 10895221 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_479 (h1 : 1 < 479) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 479 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 475, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 475 = 11033411 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_480 (h1 : 1 < 480) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 480 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 466, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 466 = 10627117 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_481 (h1 : 1 < 481) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 481 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 480, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 480 = 11266561 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_482 (h1 : 1 < 482) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 482 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 476, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 476 = 11080837 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_483 (h1 : 1 < 483) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 483 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 467, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 467 = 10675601 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_484 (h1 : 1 < 484) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 484 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 477, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 477 = 11128069 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_485 (h1 : 1 < 485) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 485 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨13, 472, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 13 + polygonal 100 472 = 10901339 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_486 (h1 : 1 < 486) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 486 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 464, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 464 = 10549661 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_487 (h1 : 1 < 487) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 487 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 471, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 471 = 10859257 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_488 (h1 : 1 < 488) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 488 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 485, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 485 = 11503039 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_489 (h1 : 1 < 489) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 489 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 473, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 473 = 10951673 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_490 (h1 : 1 < 490) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 490 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨27, 463, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 27 + polygonal 100 463 = 10515931 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_491 (h1 : 1 < 491) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 491 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 490, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 490 = 11741381 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_492 (h1 : 1 < 492) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 492 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 490, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 490 = 11741479 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_493 (h1 : 1 < 493) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 493 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 484, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 484 = 11458813 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_494 (h1 : 1 < 494) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 494 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 472, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 472 = 10916189 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_495 (h1 : 1 < 495) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 495 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 487, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 487 = 11600629 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_496 (h1 : 1 < 496) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 496 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 486, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 486 = 11554651 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_497 (h1 : 1 < 497) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 497 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 485, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 485 = 11509159 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_498 (h1 : 1 < 498) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 498 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 484, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 484 = 11464153 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_499 (h1 : 1 < 499) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 499 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 483, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 483 = 11419633 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_500 (h1 : 1 < 500) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 500 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 493, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 493 = 11887781 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_501 (h1 : 1 < 501) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 501 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 497, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 497 = 12080171 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_502 (h1 : 1 < 502) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 502 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 488, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 488 = 11654473 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_503 (h1 : 1 < 503) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 503 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨24, 479, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 24 + polygonal 100 479 = 11246413 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_504 (h1 : 1 < 504) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 504 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 494, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 494 = 11938427 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_505 (h1 : 1 < 505) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 505 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 501, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 501 = 12275587 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_506 (h1 : 1 < 506) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 506 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 503, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 503 = 12373591 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_507 (h1 : 1 < 507) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 507 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 499, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 499 = 12179821 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_508 (h1 : 1 < 508) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 508 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 498, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 498 = 12132667 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_509 (h1 : 1 < 509) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 509 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 497, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 497 = 12085999 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_510 (h1 : 1 < 510) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 510 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨26, 484, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 26 + polygonal 100 484 = 11486863 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_511 (h1 : 1 < 511) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 511 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 507, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 507 = 12571651 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_512 (h1 : 1 < 512) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 512 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 505, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 505 = 12474029 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_513 (h1 : 1 < 513) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 513 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 512, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 512 = 12820481 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_514 (h1 : 1 < 514) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 514 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨42, 472, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 42 + polygonal 100 472 = 10977319 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_515 (h1 : 1 < 515) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 515 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 514, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 514 = 12920933 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_516 (h1 : 1 < 516) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 516 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 505, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 505 = 12477331 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_517 (h1 : 1 < 517) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 517 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 516, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 516 = 13021777 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_518 (h1 : 1 < 518) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 518 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 515, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 515 = 12971599 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_519 (h1 : 1 < 519) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 519 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 515, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 515 = 12971891 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_520 (h1 : 1 < 520) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 520 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 518, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 518 = 13123111 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_521 (h1 : 1 < 521) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 521 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 520, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 520 = 13224641 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_522 (h1 : 1 < 522) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 522 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 503, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 503 = 12389903 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_523 (h1 : 1 < 523) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 523 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 519, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 519 = 13174363 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_524 (h1 : 1 < 524) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 524 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨15, 509, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 15 + polygonal 100 509 = 12680737 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_525 (h1 : 1 < 525) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 525 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨17, 508, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 17 + polygonal 100 508 = 12633961 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_526 (h1 : 1 < 526) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 526 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨15, 511, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 15 + polygonal 100 511 = 12780601 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_527 (h1 : 1 < 527) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 527 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 523, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 523 = 13378403 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_528 (h1 : 1 < 528) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 528 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨50, 478, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 50 + polygonal 100 478 = 11291647 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_529 (h1 : 1 < 529) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 529 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 520, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 520 = 13228141 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_530 (h1 : 1 < 530) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 530 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 527, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 527 = 13583719 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_531 (h1 : 1 < 531) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 531 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨56, 475, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 56 + polygonal 100 475 = 11182261 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_532 (h1 : 1 < 532) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 532 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 529, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 529 = 13687111 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_533 (h1 : 1 < 533) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 533 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 529, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 529 = 13687403 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_534 (h1 : 1 < 534) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 534 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 532, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 532 = 13842739 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_535 (h1 : 1 < 535) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 535 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨29, 506, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 29 + polygonal 100 506 = 12560887 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_536 (h1 : 1 < 536) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 536 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 533, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 533 = 13895071 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_537 (h1 : 1 < 537) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 537 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 533, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 533 = 13895363 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_538 (h1 : 1 < 538) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 538 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨38, 500, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 38 + polygonal 100 500 = 12294229 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_539 (h1 : 1 < 539) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 539 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨40, 499, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 40 + polygonal 100 499 = 12252797 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_540 (h1 : 1 < 540) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 540 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 533, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 533 = 13896821 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_541 (h1 : 1 < 541) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 541 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 537, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 537 = 14104891 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_542 (h1 : 1 < 542) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 542 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 535, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 535 = 14001389 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_543 (h1 : 1 < 543) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 543 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 539, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 539 = 14210243 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_544 (h1 : 1 < 544) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 544 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 538, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 538 = 14158393 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_545 (h1 : 1 < 545) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 545 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 533, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 533 = 13901191 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_546 (h1 : 1 < 546) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 546 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨38, 508, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 38 + polygonal 100 508 = 12688981 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_547 (h1 : 1 < 547) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 547 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 535, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 535 = 14005759 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_548 (h1 : 1 < 548) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 548 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 545, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 545 = 14528359 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_549 (h1 : 1 < 549) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 549 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 545, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 545 = 14528651 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_550 (h1 : 1 < 550) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 550 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 536, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 536 = 14060617 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_551 (h1 : 1 < 551) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 551 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 550, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 550 = 14796101 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_552 (h1 : 1 < 552) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 552 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 533, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 533 = 13911383 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_553 (h1 : 1 < 553) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 553 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 549, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 549 = 14742883 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_554 (h1 : 1 < 554) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 554 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 535, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 535 = 14015951 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_555 (h1 : 1 < 555) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 555 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 551, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 551 = 14850587 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_556 (h1 : 1 < 556) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 556 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 542, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 542 = 14377261 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_557 (h1 : 1 < 557) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 557 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 545, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 545 = 14534479 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_558 (h1 : 1 < 558) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 558 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨23, 535, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 23 + polygonal 100 535 = 14023909 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_559 (h1 : 1 < 559) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 559 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 550, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 550 = 14799601 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_560 (h1 : 1 < 560) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 560 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 542, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 542 = 14383279 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_561 (h1 : 1 < 561) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 561 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 553, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 553 = 14960821 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_562 (h1 : 1 < 562) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 562 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 544, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 544 = 14489611 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_563 (h1 : 1 < 563) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 563 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 562, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 562 = 15449381 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_564 (h1 : 1 < 564) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 564 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 557, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 557 = 15177509 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_565 (h1 : 1 < 565) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 565 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 564, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 564 = 15559633 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_566 (h1 : 1 < 566) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 566 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 559, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 559 = 15286781 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_567 (h1 : 1 < 567) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 567 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 563, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 563 = 15505043 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_568 (h1 : 1 < 568) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 568 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨26, 542, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 26 + polygonal 100 542 = 14399971 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_569 (h1 : 1 < 569) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 569 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 568, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 568 = 15781313 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_570 (h1 : 1 < 570) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 570 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 563, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 563 = 15506501 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_571 (h1 : 1 < 571) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 571 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨5, 566, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 5 + polygonal 100 566 = 15671251 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_572 (h1 : 1 < 572) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 572 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 565, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 565 = 15616949 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_573 (h1 : 1 < 573) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 573 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨41, 532, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 41 + polygonal 100 532 = 13922221 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_574 (h1 : 1 < 574) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 574 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 564, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 564 = 15564007 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_575 (h1 : 1 < 575) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 575 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨49, 526, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 49 + polygonal 100 526 = 13645997 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_576 (h1 : 1 < 576) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 576 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 562, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 562 = 15458221 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_577 (h1 : 1 < 577) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 577 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨28, 549, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 28 + polygonal 100 549 = 14778991 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_578 (h1 : 1 < 578) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 578 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 575, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 575 = 16173319 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_579 (h1 : 1 < 579) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 579 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨17, 562, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 17 + polygonal 100 562 = 15462589 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_580 (h1 : 1 < 580) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 580 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 578, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 578 = 16342471 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_581 (h1 : 1 < 581) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 581 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 577, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 577 = 16286411 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_582 (h1 : 1 < 582) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 582 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 563, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 563 = 15521063 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_583 (h1 : 1 < 583) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 583 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨5, 578, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 5 + polygonal 100 578 = 16343347 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_584 (h1 : 1 < 584) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 584 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨27, 557, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 27 + polygonal 100 557 = 15209539 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_585 (h1 : 1 < 585) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 585 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 577, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 577 = 16288549 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_586 (h1 : 1 < 586) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 586 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 584, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 584 = 16683811 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_587 (h1 : 1 < 587) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 587 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 586, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 586 = 16798277 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_588 (h1 : 1 < 588) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 588 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 578, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 578 = 16346747 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_589 (h1 : 1 < 589) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 589 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨5, 584, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 5 + polygonal 100 584 = 16684687 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_590 (h1 : 1 < 590) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 590 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 587, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 587 = 16855999 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_591 (h1 : 1 < 591) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 591 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 575, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 575 = 16184681 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_592 (h1 : 1 < 592) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 592 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 570, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 570 = 15915169 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_593 (h1 : 1 < 593) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 593 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 592, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 592 = 17144321 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_594 (h1 : 1 < 594) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 594 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 592, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 592 = 17144419 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_595 (h1 : 1 < 595) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 595 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 591, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 591 = 17086987 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_596 (h1 : 1 < 596) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 596 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨78, 518, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 78 + polygonal 100 518 = 13414381 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_597 (h1 : 1 < 597) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 597 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 596, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 596 = 17376977 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_598 (h1 : 1 < 598) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 598 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 592, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 592 = 17145781 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_599 (h1 : 1 < 599) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 599 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 598, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 598 = 17493893 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_600 (h1 : 1 < 600) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 600 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 593, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 593 = 17204381 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_block_451_470 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 470) (h1 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
  · exact exists_451 h1
  · exact exists_452 h1
  · exact exists_453 h1
  · exact exists_454 h1
  · exact exists_455 h1
  · exact exists_456 h1
  · exact exists_457 h1
  · exact exists_458 h1
  · exact exists_459 h1
  · exact exists_460 h1
  · exact exists_461 h1
  · exact exists_462 h1
  · exact exists_463 h1
  · exact exists_464 h1
  · exact exists_465 h1
  · exact exists_466 h1
  · exact exists_467 h1
  · exact exists_468 h1
  · exact exists_469 h1
  · exact exists_470 h1
private theorem exists_block_471_490 (n : ℕ) (hlo : 471 ≤ n) (hhi : n ≤ 490) (h1 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
  · exact exists_471 h1
  · exact exists_472 h1
  · exact exists_473 h1
  · exact exists_474 h1
  · exact exists_475 h1
  · exact exists_476 h1
  · exact exists_477 h1
  · exact exists_478 h1
  · exact exists_479 h1
  · exact exists_480 h1
  · exact exists_481 h1
  · exact exists_482 h1
  · exact exists_483 h1
  · exact exists_484 h1
  · exact exists_485 h1
  · exact exists_486 h1
  · exact exists_487 h1
  · exact exists_488 h1
  · exact exists_489 h1
  · exact exists_490 h1
private theorem exists_block_491_510 (n : ℕ) (hlo : 491 ≤ n) (hhi : n ≤ 510) (h1 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
  · exact exists_491 h1
  · exact exists_492 h1
  · exact exists_493 h1
  · exact exists_494 h1
  · exact exists_495 h1
  · exact exists_496 h1
  · exact exists_497 h1
  · exact exists_498 h1
  · exact exists_499 h1
  · exact exists_500 h1
  · exact exists_501 h1
  · exact exists_502 h1
  · exact exists_503 h1
  · exact exists_504 h1
  · exact exists_505 h1
  · exact exists_506 h1
  · exact exists_507 h1
  · exact exists_508 h1
  · exact exists_509 h1
  · exact exists_510 h1
private theorem exists_block_511_530 (n : ℕ) (hlo : 511 ≤ n) (hhi : n ≤ 530) (h1 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
  · exact exists_511 h1
  · exact exists_512 h1
  · exact exists_513 h1
  · exact exists_514 h1
  · exact exists_515 h1
  · exact exists_516 h1
  · exact exists_517 h1
  · exact exists_518 h1
  · exact exists_519 h1
  · exact exists_520 h1
  · exact exists_521 h1
  · exact exists_522 h1
  · exact exists_523 h1
  · exact exists_524 h1
  · exact exists_525 h1
  · exact exists_526 h1
  · exact exists_527 h1
  · exact exists_528 h1
  · exact exists_529 h1
  · exact exists_530 h1
private theorem exists_block_531_550 (n : ℕ) (hlo : 531 ≤ n) (hhi : n ≤ 550) (h1 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
  · exact exists_531 h1
  · exact exists_532 h1
  · exact exists_533 h1
  · exact exists_534 h1
  · exact exists_535 h1
  · exact exists_536 h1
  · exact exists_537 h1
  · exact exists_538 h1
  · exact exists_539 h1
  · exact exists_540 h1
  · exact exists_541 h1
  · exact exists_542 h1
  · exact exists_543 h1
  · exact exists_544 h1
  · exact exists_545 h1
  · exact exists_546 h1
  · exact exists_547 h1
  · exact exists_548 h1
  · exact exists_549 h1
  · exact exists_550 h1
private theorem exists_block_551_570 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 570) (h1 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
  · exact exists_551 h1
  · exact exists_552 h1
  · exact exists_553 h1
  · exact exists_554 h1
  · exact exists_555 h1
  · exact exists_556 h1
  · exact exists_557 h1
  · exact exists_558 h1
  · exact exists_559 h1
  · exact exists_560 h1
  · exact exists_561 h1
  · exact exists_562 h1
  · exact exists_563 h1
  · exact exists_564 h1
  · exact exists_565 h1
  · exact exists_566 h1
  · exact exists_567 h1
  · exact exists_568 h1
  · exact exists_569 h1
  · exact exists_570 h1
private theorem exists_block_571_590 (n : ℕ) (hlo : 571 ≤ n) (hhi : n ≤ 590) (h1 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
  · exact exists_571 h1
  · exact exists_572 h1
  · exact exists_573 h1
  · exact exists_574 h1
  · exact exists_575 h1
  · exact exists_576 h1
  · exact exists_577 h1
  · exact exists_578 h1
  · exact exists_579 h1
  · exact exists_580 h1
  · exact exists_581 h1
  · exact exists_582 h1
  · exact exists_583 h1
  · exact exists_584 h1
  · exact exists_585 h1
  · exact exists_586 h1
  · exact exists_587 h1
  · exact exists_588 h1
  · exact exists_589 h1
  · exact exists_590 h1
private theorem exists_block_591_600 (n : ℕ) (hlo : 591 ≤ n) (hhi : n ≤ 600) (h1 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  interval_cases n
  · exact exists_591 h1
  · exact exists_592 h1
  · exact exists_593 h1
  · exact exists_594 h1
  · exact exists_595 h1
  · exact exists_596 h1
  · exact exists_597 h1
  · exact exists_598 h1
  · exact exists_599 h1
  · exact exists_600 h1

private theorem exists_of_range (n : ℕ) (hn : 450 < n) (hN : n ≤ 600) (h1 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  rcases Nat.lt_or_ge n 471 with h471 | h471
  · exact exists_block_451_470 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h471) h1
  rcases Nat.lt_or_ge n 491 with h491 | h491
  · exact exists_block_471_490 n h471 (Nat.lt_succ_iff.mp h491) h1
  rcases Nat.lt_or_ge n 511 with h511 | h511
  · exact exists_block_491_510 n h491 (Nat.lt_succ_iff.mp h511) h1
  rcases Nat.lt_or_ge n 531 with h531 | h531
  · exact exists_block_511_530 n h511 (Nat.lt_succ_iff.mp h531) h1
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact exists_block_531_550 n h531 (Nat.lt_succ_iff.mp h551) h1
  rcases Nat.lt_or_ge n 571 with h571 | h571
  · exact exists_block_551_570 n h551 (Nat.lt_succ_iff.mp h571) h1
  rcases Nat.lt_or_ge n 591 with h591 | h591
  · exact exists_block_571_590 n h571 (Nat.lt_succ_iff.mp h591) h1
  exact exists_block_591_600 n h591 hN h1

def H1 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 600 → 1 < n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → 1 < n →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime

theorem H1_holds : H1 := by
  intro n hn hN h1
  exact exists_of_range n hn hN h1

theorem main : H1 → H2 → OMA.R_oeis_a228428_R1_H2_R1.H2 := by
  intro h1 h2 n hn h1n
  rcases Nat.lt_or_ge 600 n with h | h
  · exact h2 n h h1n
  · exact h1 n hn h h1n

end OMA.R_oeis_a228428_R1_H2_R1_H2_R1
