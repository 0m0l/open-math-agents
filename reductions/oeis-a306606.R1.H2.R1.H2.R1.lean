import OMAReductions.R_oeis_a306606_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a306606.R1.H2.R1 at n = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a306606_R1_H2_R1_H2_R1

open OMA.S_oeis_a306606

private theorem exists_451 (h0 : 0 < 451) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (451 : ℤ) :=
  ⟨1, 0, (0 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_452 (h0 : 0 < 452) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (452 : ℤ) :=
  ⟨1, 0, (1 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_453 (h0 : 0 < 453) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (453 : ℤ) :=
  ⟨1, 1, (1 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_454 (h0 : 0 < 454) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (454 : ℤ) :=
  ⟨1, 6, (-1 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_455 (h0 : 0 < 455) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (455 : ℤ) :=
  ⟨1, 0, (-1 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_456 (h0 : 0 < 456) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (456 : ℤ) :=
  ⟨1, 1, (-1 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_457 (h0 : 0 < 457) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (457 : ℤ) :=
  ⟨2, 6, (-1 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_458 (h0 : 0 < 458) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (458 : ℤ) :=
  ⟨2, 0, (-1 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_459 (h0 : 0 < 459) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (459 : ℤ) :=
  ⟨1, 5, (-3 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_460 (h0 : 0 < 460) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (460 : ℤ) :=
  ⟨1, 2, (0 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_461 (h0 : 0 < 461) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (461 : ℤ) :=
  ⟨1, 2, (1 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_462 (h0 : 0 < 462) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (462 : ℤ) :=
  ⟨2, 5, (-3 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_463 (h0 : 0 < 463) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (463 : ℤ) :=
  ⟨2, 2, (0 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_464 (h0 : 0 < 464) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (464 : ℤ) :=
  ⟨1, 2, (-1 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_465 (h0 : 0 < 465) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (465 : ℤ) :=
  ⟨4, 6, (0 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_466 (h0 : 0 < 466) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (466 : ℤ) :=
  ⟨4, 0, (0 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_467 (h0 : 0 < 467) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (467 : ℤ) :=
  ⟨1, 6, (2 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_468 (h0 : 0 < 468) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (468 : ℤ) :=
  ⟨1, 5, (3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_469 (h0 : 0 < 469) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (469 : ℤ) :=
  ⟨1, 3, (3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_470 (h0 : 0 < 470) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (470 : ℤ) :=
  ⟨2, 6, (2 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_471 (h0 : 0 < 471) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (471 : ℤ) :=
  ⟨2, 5, (3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_472 (h0 : 0 < 472) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (472 : ℤ) :=
  ⟨2, 3, (3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_473 (h0 : 0 < 473) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (473 : ℤ) :=
  ⟨6, 4, (-2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_474 (h0 : 0 < 474) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (474 : ℤ) :=
  ⟨4, 5, (-3 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_475 (h0 : 0 < 475) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (475 : ℤ) :=
  ⟨1, 6, (2 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_476 (h0 : 0 < 476) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (476 : ℤ) :=
  ⟨1, 0, (2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_477 (h0 : 0 < 477) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (477 : ℤ) :=
  ⟨1, 1, (2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_478 (h0 : 0 < 478) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (478 : ℤ) :=
  ⟨2, 6, (2 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_479 (h0 : 0 < 479) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (479 : ℤ) :=
  ⟨2, 0, (2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_480 (h0 : 0 < 480) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (480 : ℤ) :=
  ⟨2, 1, (2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_481 (h0 : 0 < 481) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (481 : ℤ) :=
  ⟨6, 6, (-1 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_482 (h0 : 0 < 482) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (482 : ℤ) :=
  ⟨4, 6, (2 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_483 (h0 : 0 < 483) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (483 : ℤ) :=
  ⟨3, 6, (2 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_484 (h0 : 0 < 484) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (484 : ℤ) :=
  ⟨3, 0, (2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_485 (h0 : 0 < 485) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (485 : ℤ) :=
  ⟨1, 0, (4 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_486 (h0 : 0 < 486) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (486 : ℤ) :=
  ⟨1, 1, (4 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_487 (h0 : 0 < 487) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (487 : ℤ) :=
  ⟨1, 0, (4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_488 (h0 : 0 < 488) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (488 : ℤ) :=
  ⟨1, 1, (4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_489 (h0 : 0 < 489) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (489 : ℤ) :=
  ⟨2, 1, (4 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_490 (h0 : 0 < 490) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (490 : ℤ) :=
  ⟨2, 0, (4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_491 (h0 : 0 < 491) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (491 : ℤ) :=
  ⟨1, 3, (-1 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_492 (h0 : 0 < 492) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (492 : ℤ) :=
  ⟨1, 6, (0 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_493 (h0 : 0 < 493) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (493 : ℤ) :=
  ⟨1, 0, (4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_494 (h0 : 0 < 494) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (494 : ℤ) :=
  ⟨1, 1, (4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_495 (h0 : 0 < 495) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (495 : ℤ) :=
  ⟨2, 6, (0 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_496 (h0 : 0 < 496) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (496 : ℤ) :=
  ⟨1, 2, (4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_497 (h0 : 0 < 497) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (497 : ℤ) :=
  ⟨2, 1, (4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_498 (h0 : 0 < 498) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (498 : ℤ) :=
  ⟨7, 6, (0 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_499 (h0 : 0 < 499) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (499 : ℤ) :=
  ⟨1, 6, (-2 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_500 (h0 : 0 < 500) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (500 : ℤ) :=
  ⟨1, 0, (-2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_501 (h0 : 0 < 501) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (501 : ℤ) :=
  ⟨1, 1, (-2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_502 (h0 : 0 < 502) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (502 : ℤ) :=
  ⟨1, 2, (4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_503 (h0 : 0 < 503) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (503 : ℤ) :=
  ⟨2, 0, (-2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_504 (h0 : 0 < 504) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (504 : ℤ) :=
  ⟨2, 1, (-2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_505 (h0 : 0 < 505) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (505 : ℤ) :=
  ⟨2, 2, (4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_506 (h0 : 0 < 506) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (506 : ℤ) :=
  ⟨4, 3, (-1 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_507 (h0 : 0 < 507) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (507 : ℤ) :=
  ⟨3, 6, (-2 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_508 (h0 : 0 < 508) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (508 : ℤ) :=
  ⟨3, 0, (-2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_509 (h0 : 0 < 509) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (509 : ℤ) :=
  ⟨1, 2, (-2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_510 (h0 : 0 < 510) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (510 : ℤ) :=
  ⟨3, 2, (4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_511 (h0 : 0 < 511) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (511 : ℤ) :=
  ⟨4, 2, (4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_512 (h0 : 0 < 512) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (512 : ℤ) :=
  ⟨1, 3, (2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_513 (h0 : 0 < 513) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (513 : ℤ) :=
  ⟨8, 6, (0 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_514 (h0 : 0 < 514) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (514 : ℤ) :=
  ⟨1, 0, (-3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_515 (h0 : 0 < 515) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (515 : ℤ) :=
  ⟨1, 1, (-3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_516 (h0 : 0 < 516) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (516 : ℤ) :=
  ⟨4, 1, (-2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_517 (h0 : 0 < 517) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (517 : ℤ) :=
  ⟨1, 6, (2 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_518 (h0 : 0 < 518) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (518 : ℤ) :=
  ⟨1, 5, (-1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_519 (h0 : 0 < 519) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (519 : ℤ) :=
  ⟨8, 1, (-1 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_520 (h0 : 0 < 520) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (520 : ℤ) :=
  ⟨2, 6, (2 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_521 (h0 : 0 < 521) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (521 : ℤ) :=
  ⟨1, 3, (4 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_522 (h0 : 0 < 522) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (522 : ℤ) :=
  ⟨3, 0, (-3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_523 (h0 : 0 < 523) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (523 : ℤ) :=
  ⟨1, 2, (-3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_524 (h0 : 0 < 524) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (524 : ℤ) :=
  ⟨2, 3, (4 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_525 (h0 : 0 < 525) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (525 : ℤ) :=
  ⟨3, 6, (2 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_526 (h0 : 0 < 526) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (526 : ℤ) :=
  ⟨2, 2, (-3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_527 (h0 : 0 < 527) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (527 : ℤ) :=
  ⟨4, 3, (2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_528 (h0 : 0 < 528) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (528 : ℤ) :=
  ⟨6, 0, (4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_529 (h0 : 0 < 529) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (529 : ℤ) :=
  ⟨1, 3, (4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_530 (h0 : 0 < 530) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (530 : ℤ) :=
  ⟨4, 1, (-3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_531 (h0 : 0 < 531) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (531 : ℤ) :=
  ⟨3, 2, (-3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_532 (h0 : 0 < 532) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (532 : ℤ) :=
  ⟨2, 3, (4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_533 (h0 : 0 < 533) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (533 : ℤ) :=
  ⟨1, 4, (3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_534 (h0 : 0 < 534) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (534 : ℤ) :=
  ⟨6, 6, (-2 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_535 (h0 : 0 < 535) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (535 : ℤ) :=
  ⟨1, 0, (4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_536 (h0 : 0 < 536) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (536 : ℤ) :=
  ⟨1, 1, (4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_537 (h0 : 0 < 537) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (537 : ℤ) :=
  ⟨3, 3, (4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_538 (h0 : 0 < 538) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (538 : ℤ) :=
  ⟨2, 0, (4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_539 (h0 : 0 < 539) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (539 : ℤ) :=
  ⟨1, 5, (2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_540 (h0 : 0 < 540) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (540 : ℤ) :=
  ⟨1, 6, (0 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_541 (h0 : 0 < 541) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (541 : ℤ) :=
  ⟨1, 6, (-2 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_542 (h0 : 0 < 542) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (542 : ℤ) :=
  ⟨2, 5, (2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_543 (h0 : 0 < 543) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (543 : ℤ) :=
  ⟨2, 6, (0 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_544 (h0 : 0 < 544) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (544 : ℤ) :=
  ⟨1, 2, (4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_545 (h0 : 0 < 545) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (545 : ℤ) :=
  ⟨5, 3, (4 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_546 (h0 : 0 < 546) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (546 : ℤ) :=
  ⟨13, 5, (3 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_547 (h0 : 0 < 547) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (547 : ℤ) :=
  ⟨2, 2, (4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_548 (h0 : 0 < 548) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (548 : ℤ) :=
  ⟨3, 6, (0 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_549 (h0 : 0 < 549) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (549 : ℤ) :=
  ⟨1, 5, (-3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_550 (h0 : 0 < 550) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (550 : ℤ) :=
  ⟨1, 3, (-3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_551 (h0 : 0 < 551) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (551 : ℤ) :=
  ⟨1, 4, (0 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_552 (h0 : 0 < 552) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (552 : ℤ) :=
  ⟨1, 4, (1 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_553 (h0 : 0 < 553) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (553 : ℤ) :=
  ⟨2, 3, (-3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_554 (h0 : 0 < 554) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (554 : ℤ) :=
  ⟨2, 4, (0 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_555 (h0 : 0 < 555) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (555 : ℤ) :=
  ⟨1, 4, (-1 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_556 (h0 : 0 < 556) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (556 : ℤ) :=
  ⟨4, 6, (-2 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_557 (h0 : 0 < 557) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (557 : ℤ) :=
  ⟨3, 5, (-3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_558 (h0 : 0 < 558) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (558 : ℤ) :=
  ⟨2, 4, (-1 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_559 (h0 : 0 < 559) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (559 : ℤ) :=
  ⟨3, 4, (0 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_560 (h0 : 0 < 560) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (560 : ℤ) :=
  ⟨3, 4, (1 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_561 (h0 : 0 < 561) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (561 : ℤ) :=
  ⟨13, 4, (-1 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_562 (h0 : 0 < 562) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (562 : ℤ) :=
  ⟨7, 0, (-3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_563 (h0 : 0 < 563) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (563 : ℤ) :=
  ⟨1, 5, (-2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_564 (h0 : 0 < 564) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (564 : ℤ) :=
  ⟨4, 5, (-3 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_565 (h0 : 0 < 565) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (565 : ℤ) :=
  ⟨1, 6, (2 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_566 (h0 : 0 < 566) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (566 : ℤ) :=
  ⟨2, 5, (-2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_567 (h0 : 0 < 567) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (567 : ℤ) :=
  ⟨4, 4, (1 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_568 (h0 : 0 < 568) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (568 : ℤ) :=
  ⟨2, 6, (2 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_569 (h0 : 0 < 569) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (569 : ℤ) :=
  ⟨7, 3, (4 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_570 (h0 : 0 < 570) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (570 : ℤ) :=
  ⟨4, 4, (-1 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_571 (h0 : 0 < 571) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (571 : ℤ) :=
  ⟨1, 3, (4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_572 (h0 : 0 < 572) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (572 : ℤ) :=
  ⟨8, 2, (-2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_573 (h0 : 0 < 573) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (573 : ℤ) :=
  ⟨3, 6, (2 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_574 (h0 : 0 < 574) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (574 : ℤ) :=
  ⟨2, 3, (4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_575 (h0 : 0 < 575) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (575 : ℤ) :=
  ⟨5, 4, (0 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_576 (h0 : 0 < 576) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (576 : ℤ) :=
  ⟨1, 4, (2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_577 (h0 : 0 < 577) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (577 : ℤ) :=
  ⟨7, 3, (4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_578 (h0 : 0 < 578) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (578 : ℤ) :=
  ⟨4, 5, (-2 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_579 (h0 : 0 < 579) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (579 : ℤ) :=
  ⟨2, 4, (2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_580 (h0 : 0 < 580) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (580 : ℤ) :=
  ⟨4, 6, (2 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_581 (h0 : 0 < 581) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (581 : ℤ) :=
  ⟨7, 4, (3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_582 (h0 : 0 < 582) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (582 : ℤ) :=
  ⟨9, 2, (4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_583 (h0 : 0 < 583) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (583 : ℤ) :=
  ⟨1, 0, (4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_584 (h0 : 0 < 584) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (584 : ℤ) :=
  ⟨1, 1, (4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_585 (h0 : 0 < 585) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (585 : ℤ) :=
  ⟨1, 4, (4 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_586 (h0 : 0 < 586) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (586 : ℤ) :=
  ⟨1, 6, (3 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_587 (h0 : 0 < 587) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (587 : ℤ) :=
  ⟨1, 4, (4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_588 (h0 : 0 < 588) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (588 : ℤ) :=
  ⟨1, 6, (3 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_589 (h0 : 0 < 589) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (589 : ℤ) :=
  ⟨1, 6, (-2 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_590 (h0 : 0 < 590) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (590 : ℤ) :=
  ⟨2, 4, (4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_591 (h0 : 0 < 591) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (591 : ℤ) :=
  ⟨2, 6, (3 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_592 (h0 : 0 < 592) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (592 : ℤ) :=
  ⟨1, 2, (4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_593 (h0 : 0 < 593) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (593 : ℤ) :=
  ⟨1, 4, (4 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_594 (h0 : 0 < 594) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (594 : ℤ) :=
  ⟨1, 6, (3 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_595 (h0 : 0 < 595) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (595 : ℤ) :=
  ⟨1, 0, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_596 (h0 : 0 < 596) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (596 : ℤ) :=
  ⟨1, 1, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_597 (h0 : 0 < 597) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (597 : ℤ) :=
  ⟨2, 6, (3 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_598 (h0 : 0 < 598) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (598 : ℤ) :=
  ⟨2, 0, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_599 (h0 : 0 < 599) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (599 : ℤ) :=
  ⟨2, 1, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_600 (h0 : 0 < 600) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (600 : ℤ) :=
  ⟨1, 4, (-2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩

private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
  interval_cases n
  · exact exists_451 h0
  · exact exists_452 h0
  · exact exists_453 h0
  · exact exists_454 h0
  · exact exists_455 h0
  · exact exists_456 h0
  · exact exists_457 h0
  · exact exists_458 h0
  · exact exists_459 h0
  · exact exists_460 h0
  · exact exists_461 h0
  · exact exists_462 h0
  · exact exists_463 h0
  · exact exists_464 h0
  · exact exists_465 h0
  · exact exists_466 h0
  · exact exists_467 h0
  · exact exists_468 h0
  · exact exists_469 h0
  · exact exists_470 h0
  · exact exists_471 h0
  · exact exists_472 h0
  · exact exists_473 h0
  · exact exists_474 h0
  · exact exists_475 h0
private theorem block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
  interval_cases n
  · exact exists_476 h0
  · exact exists_477 h0
  · exact exists_478 h0
  · exact exists_479 h0
  · exact exists_480 h0
  · exact exists_481 h0
  · exact exists_482 h0
  · exact exists_483 h0
  · exact exists_484 h0
  · exact exists_485 h0
  · exact exists_486 h0
  · exact exists_487 h0
  · exact exists_488 h0
  · exact exists_489 h0
  · exact exists_490 h0
  · exact exists_491 h0
  · exact exists_492 h0
  · exact exists_493 h0
  · exact exists_494 h0
  · exact exists_495 h0
  · exact exists_496 h0
  · exact exists_497 h0
  · exact exists_498 h0
  · exact exists_499 h0
  · exact exists_500 h0
private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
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
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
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
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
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
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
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

private theorem of_range (n : ℕ) (hlo : 451 ≤ n) (hN : n ≤ 600) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
  rcases Nat.lt_or_ge n 476 with h476 | h476
  · exact block_451_475 n hlo (Nat.lt_succ_iff.mp h476) h0
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact block_476_500 n h476 (Nat.lt_succ_iff.mp h501) h0
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact block_501_525 n h501 (Nat.lt_succ_iff.mp h526) h0
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact block_526_550 n h526 (Nat.lt_succ_iff.mp h551) h0
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n h551 (Nat.lt_succ_iff.mp h576) h0
  exact block_576_600 n h576 hN h0

def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 600 → 0 < n → ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ)

def H2 : Prop := ∀ n : ℕ, 600 < n → 0 < n → ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 451 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a306606_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a306606_R1_H2_R1_H2_R1
