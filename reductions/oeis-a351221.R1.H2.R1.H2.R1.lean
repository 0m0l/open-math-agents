import OMAReductions.R_oeis_a351221_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a351221.R1.H2.R1 at n = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a351221_R1_H2_R1_H2_R1

private theorem exists_451 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 451 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨12, 14, 647, 32685, by norm_num, by norm_num⟩
private theorem exists_452 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 452 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 3, 19, by norm_num, by norm_num⟩
private theorem exists_453 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 453 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 13, 94, 6902, by norm_num, by norm_num⟩
private theorem exists_454 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 454 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 5, 11, 110, by norm_num, by norm_num⟩
private theorem exists_455 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 455 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 9, 5, 15533, by norm_num, by norm_num⟩
private theorem exists_456 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 456 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 7, 7, by norm_num, by norm_num⟩
private theorem exists_457 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 457 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 3, 27, 94, by norm_num, by norm_num⟩
private theorem exists_458 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 458 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 2, 465, by norm_num, by norm_num⟩
private theorem exists_459 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 459 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 3, 41, 2665, by norm_num, by norm_num⟩
private theorem exists_460 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 460 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 4, 35, 537, by norm_num, by norm_num⟩
private theorem exists_461 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 461 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 3, 190, 586, by norm_num, by norm_num⟩
private theorem exists_462 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 462 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 5, 468, by norm_num, by norm_num⟩
private theorem exists_463 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 463 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 4, 167, 1604, by norm_num, by norm_num⟩
private theorem exists_464 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 464 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 4, 20, by norm_num, by norm_num⟩
private theorem exists_465 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 465 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 4, 20, by norm_num, by norm_num⟩
private theorem exists_466 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 466 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 68, 159, by norm_num, by norm_num⟩
private theorem exists_467 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 467 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨11, 21, 905, 579, by norm_num, by norm_num⟩
private theorem exists_468 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 468 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 3, 21, by norm_num, by norm_num⟩
private theorem exists_469 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 469 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 3, 21, by norm_num, by norm_num⟩
private theorem exists_470 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 470 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 31, 17, by norm_num, by norm_num⟩
private theorem exists_471 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 471 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 7, 8, by norm_num, by norm_num⟩
private theorem exists_472 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 472 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 6, 16, by norm_num, by norm_num⟩
private theorem exists_473 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 473 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 6, 16, by norm_num, by norm_num⟩
private theorem exists_474 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 474 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 2, 7, 173, by norm_num, by norm_num⟩
private theorem exists_475 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 475 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 8, 43, 68, by norm_num, by norm_num⟩
private theorem exists_476 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 476 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 6, 14, by norm_num, by norm_num⟩
private theorem exists_477 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 477 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 4, 17, 582, by norm_num, by norm_num⟩
private theorem exists_478 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 478 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 5, 17, by norm_num, by norm_num⟩
private theorem exists_479 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 479 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 3, 7, 172, by norm_num, by norm_num⟩
private theorem exists_480 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 480 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 6, 47, 2711, by norm_num, by norm_num⟩
private theorem exists_481 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 481 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 7, 263, 15405, by norm_num, by norm_num⟩
private theorem exists_482 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 482 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 53, 450, by norm_num, by norm_num⟩
private theorem exists_483 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 483 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 0, 251, 6404, by norm_num, by norm_num⟩
private theorem exists_484 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 484 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 0, 22, by norm_num, by norm_num⟩
private theorem exists_485 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 485 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 1, 22, by norm_num, by norm_num⟩
private theorem exists_486 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 486 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 5, 19, by norm_num, by norm_num⟩
private theorem exists_487 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 487 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 12, by norm_num, by norm_num⟩
private theorem exists_488 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 488 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 7, 12, by norm_num, by norm_num⟩
private theorem exists_489 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 489 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 4, 19, by norm_num, by norm_num⟩
private theorem exists_490 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 490 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 40, 419, by norm_num, by norm_num⟩
private theorem exists_491 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 491 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 3, 20, by norm_num, by norm_num⟩
private theorem exists_492 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 492 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 2, 22, by norm_num, by norm_num⟩
private theorem exists_493 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 493 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 2, 22, by norm_num, by norm_num⟩
private theorem exists_494 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 494 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 5, 600, by norm_num, by norm_num⟩
private theorem exists_495 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 495 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨23, 63, 1941, 58665, by norm_num, by norm_num⟩
private theorem exists_496 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 496 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨11, 18, 247, 28803, by norm_num, by norm_num⟩
private theorem exists_497 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 497 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 6, 68, 35, by norm_num, by norm_num⟩
private theorem exists_498 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 498 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 3, 125, 2414, by norm_num, by norm_num⟩
private theorem exists_499 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 499 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 15, 169, by norm_num, by norm_num⟩
private theorem exists_500 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 500 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 31, 47, by norm_num, by norm_num⟩
private theorem exists_501 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 501 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 2, 31, 47, by norm_num, by norm_num⟩
private theorem exists_502 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 502 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨13, 18, 1197, 25961, by norm_num, by norm_num⟩
private theorem exists_503 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 503 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 31, 49, by norm_num, by norm_num⟩
private theorem exists_504 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 504 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 2, 31, 49, by norm_num, by norm_num⟩
private theorem exists_505 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 505 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 4, 21, by norm_num, by norm_num⟩
private theorem exists_506 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 506 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 4, 21, by norm_num, by norm_num⟩
private theorem exists_507 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 507 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 7, 10, by norm_num, by norm_num⟩
private theorem exists_508 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 508 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 3, 27, 110, by norm_num, by norm_num⟩
private theorem exists_509 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 509 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 0, 127, 191, by norm_num, by norm_num⟩
private theorem exists_510 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 510 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 5, 29, 576, by norm_num, by norm_num⟩
private theorem exists_511 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 511 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 3, 22, by norm_num, by norm_num⟩
private theorem exists_512 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 512 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 13, by norm_num, by norm_num⟩
private theorem exists_513 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 513 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 8, 1, by norm_num, by norm_num⟩
private theorem exists_514 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 514 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 8, 1, by norm_num, by norm_num⟩
private theorem exists_515 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 515 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 1, 15, 172, by norm_num, by norm_num⟩
private theorem exists_516 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 516 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 8, 2, by norm_num, by norm_num⟩
private theorem exists_517 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 517 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 8, 2, by norm_num, by norm_num⟩
private theorem exists_518 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 518 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 1, 3, 182, by norm_num, by norm_num⟩
private theorem exists_519 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 519 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 5, 615, by norm_num, by norm_num⟩
private theorem exists_520 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 520 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 50, 504, by norm_num, by norm_num⟩
private theorem exists_521 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 521 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 8, 3, by norm_num, by norm_num⟩
private theorem exists_522 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 522 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 8, 3, by norm_num, by norm_num⟩
private theorem exists_523 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 523 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 3, 7, 180, by norm_num, by norm_num⟩
private theorem exists_524 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 524 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 2, 618, by norm_num, by norm_num⟩
private theorem exists_525 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 525 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 5, 20, by norm_num, by norm_num⟩
private theorem exists_526 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 526 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 5, 20, by norm_num, by norm_num⟩
private theorem exists_527 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 527 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 9, 115, 326, by norm_num, by norm_num⟩
private theorem exists_528 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 528 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 8, 4, by norm_num, by norm_num⟩
private theorem exists_529 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 529 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 0, 23, by norm_num, by norm_num⟩
private theorem exists_530 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 530 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 1, 23, by norm_num, by norm_num⟩
private theorem exists_531 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 531 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 1, 23, by norm_num, by norm_num⟩
private theorem exists_532 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 532 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 3, 21, by norm_num, by norm_num⟩
private theorem exists_533 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 533 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 4, 31, 15, by norm_num, by norm_num⟩
private theorem exists_534 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 534 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 4, 31, 17, by norm_num, by norm_num⟩
private theorem exists_535 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 535 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨16, 9, 1407, 78676, by norm_num, by norm_num⟩
private theorem exists_536 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 536 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 6, 16, by norm_num, by norm_num⟩
private theorem exists_537 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 537 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 2, 23, by norm_num, by norm_num⟩
private theorem exists_538 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 538 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 2, 23, by norm_num, by norm_num⟩
private theorem exists_539 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 539 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 14, by norm_num, by norm_num⟩
private theorem exists_540 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 540 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 6, 18, by norm_num, by norm_num⟩
private theorem exists_541 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 541 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 6, 18, by norm_num, by norm_num⟩
private theorem exists_542 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 542 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨8, 10, 519, 1133, by norm_num, by norm_num⟩
private theorem exists_543 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 543 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 3, 53, 2887, by norm_num, by norm_num⟩
private theorem exists_544 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 544 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨11, 22, 791, 18853, by norm_num, by norm_num⟩
private theorem exists_545 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 545 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 4, 44, 555, by norm_num, by norm_num⟩
private theorem exists_546 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 546 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 34, 491, by norm_num, by norm_num⟩
private theorem exists_547 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 547 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 55, 482, by norm_num, by norm_num⟩
private theorem exists_548 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 548 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 4, 22, by norm_num, by norm_num⟩
private theorem exists_549 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 549 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 4, 22, by norm_num, by norm_num⟩
private theorem exists_550 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 550 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 5, 19, by norm_num, by norm_num⟩
private theorem exists_551 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 551 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 7, 12, by norm_num, by norm_num⟩
private theorem exists_552 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 552 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 4, 71, 201, by norm_num, by norm_num⟩
private theorem exists_553 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 553 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 14, 31, 4271, by norm_num, by norm_num⟩
private theorem exists_554 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 554 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 14, 321, 4957, by norm_num, by norm_num⟩
private theorem exists_555 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 555 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 65, 111, by norm_num, by norm_num⟩
private theorem exists_556 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 556 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 3, 23, by norm_num, by norm_num⟩
private theorem exists_557 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 557 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 3, 23, by norm_num, by norm_num⟩
private theorem exists_558 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 558 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨10, 10, 679, 15619, by norm_num, by norm_num⟩
private theorem exists_559 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 559 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 1, 15, 180, by norm_num, by norm_num⟩
private theorem exists_560 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 560 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 0, 31, 2953, by norm_num, by norm_num⟩
private theorem exists_561 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 561 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 8, 7, by norm_num, by norm_num⟩
private theorem exists_562 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 562 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 8, 7, by norm_num, by norm_num⟩
private theorem exists_563 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 563 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 31, 79, by norm_num, by norm_num⟩
private theorem exists_564 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 564 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 2, 31, 79, by norm_num, by norm_num⟩
private theorem exists_565 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 565 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨14, 37, 395, 40334, by norm_num, by norm_num⟩
private theorem exists_566 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 566 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 5, 21, by norm_num, by norm_num⟩
private theorem exists_567 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 567 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 5, 21, by norm_num, by norm_num⟩
private theorem exists_568 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 568 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 15, by norm_num, by norm_num⟩
private theorem exists_569 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 569 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 7, 15, by norm_num, by norm_num⟩
private theorem exists_570 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 570 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 4, 7, 179, by norm_num, by norm_num⟩
private theorem exists_571 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 571 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 6, 207, 74, by norm_num, by norm_num⟩
private theorem exists_572 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 572 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 8, 14, 390, by norm_num, by norm_num⟩
private theorem exists_573 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 573 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 8, 127, 191, by norm_num, by norm_num⟩
private theorem exists_574 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 574 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 0, 87, 1301, by norm_num, by norm_num⟩
private theorem exists_575 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 575 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 3, 22, by norm_num, by norm_num⟩
private theorem exists_576 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 576 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 0, 24, by norm_num, by norm_num⟩
private theorem exists_577 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 577 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 1, 24, by norm_num, by norm_num⟩
private theorem exists_578 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 578 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 1, 24, by norm_num, by norm_num⟩
private theorem exists_579 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 579 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 10, 7, 1171, by norm_num, by norm_num⟩
private theorem exists_580 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 580 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 8, 2, by norm_num, by norm_num⟩
private theorem exists_581 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 581 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨15, 6, 1025, 74438, by norm_num, by norm_num⟩
private theorem exists_582 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 582 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 7, 79, 5152, by norm_num, by norm_num⟩
private theorem exists_583 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 583 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 3, 27, 130, by norm_num, by norm_num⟩
private theorem exists_584 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 584 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 2, 24, by norm_num, by norm_num⟩
private theorem exists_585 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 585 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 2, 24, by norm_num, by norm_num⟩
private theorem exists_586 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 586 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 29, 534, by norm_num, by norm_num⟩
private theorem exists_587 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 587 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨12, 33, 767, 3176, by norm_num, by norm_num⟩
private theorem exists_588 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 588 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 14, 271, 41, by norm_num, by norm_num⟩
private theorem exists_589 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 589 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 5, 20, by norm_num, by norm_num⟩
private theorem exists_590 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 590 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 37, 616, by norm_num, by norm_num⟩
private theorem exists_591 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 591 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 53, 531, by norm_num, by norm_num⟩
private theorem exists_592 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 592 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 8, 4, by norm_num, by norm_num⟩
private theorem exists_593 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 593 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 4, 23, by norm_num, by norm_num⟩
private theorem exists_594 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 594 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 4, 23, by norm_num, by norm_num⟩
private theorem exists_595 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 595 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 7, 83, 1322, by norm_num, by norm_num⟩
private theorem exists_596 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 596 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 13, 103, 1842, by norm_num, by norm_num⟩
private theorem exists_597 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 597 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 58, 490, by norm_num, by norm_num⟩
private theorem exists_598 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 598 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 5, 11, 146, by norm_num, by norm_num⟩
private theorem exists_599 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 599 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 16, by norm_num, by norm_num⟩
private theorem exists_600 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 600 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 7, 16, by norm_num, by norm_num⟩

private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  interval_cases n
  · exact exists_451
  · exact exists_452
  · exact exists_453
  · exact exists_454
  · exact exists_455
  · exact exists_456
  · exact exists_457
  · exact exists_458
  · exact exists_459
  · exact exists_460
  · exact exists_461
  · exact exists_462
  · exact exists_463
  · exact exists_464
  · exact exists_465
  · exact exists_466
  · exact exists_467
  · exact exists_468
  · exact exists_469
  · exact exists_470
  · exact exists_471
  · exact exists_472
  · exact exists_473
  · exact exists_474
  · exact exists_475
private theorem block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  interval_cases n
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
private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
  · exact exists_521
  · exact exists_522
  · exact exists_523
  · exact exists_524
  · exact exists_525
private theorem block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  interval_cases n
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
private theorem block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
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
  · exact exists_571
  · exact exists_572
  · exact exists_573
  · exact exists_574
  · exact exists_575
private theorem block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  interval_cases n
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

private theorem of_range (n : ℕ) (hlo : 451 ≤ n) (hN : n ≤ 600) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  rcases Nat.lt_or_ge n 476 with h476 | h476
  · exact block_451_475 n hlo (Nat.lt_succ_iff.mp h476)
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact block_476_500 n h476 (Nat.lt_succ_iff.mp h501)
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact block_501_525 n h501 (Nat.lt_succ_iff.mp h526)
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact block_526_550 n h526 (Nat.lt_succ_iff.mp h551)
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact block_551_575 n h551 (Nat.lt_succ_iff.mp h576)
  exact block_576_600 n h576 hN

def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 600 → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2

def H2 : Prop := ∀ n : ℕ, 600 < n → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 451 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a351221_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a351221_R1_H2_R1_H2_R1
