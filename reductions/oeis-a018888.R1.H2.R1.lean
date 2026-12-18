import OMAReductions.R_oeis_a018888_R1
import Mathlib

/-
  Every n with 454 < n ≤ 604 not divisible by 8 is a sum of seven cubes.
  The leftover is every such n > 604.
-/

namespace OMA.R_oeis_a018888_R1_H2_R1

open OMA.S_oeis_a018888

private theorem exists_455 (h8 : ¬ 8 ∣ 455) : SumSevenCubes 455 :=
  ⟨![5, 5, 5, 4, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_456 (h8 : ¬ 8 ∣ 456) : SumSevenCubes 456 :=
  absurd (by norm_num) h8
private theorem exists_457 (h8 : ¬ 8 ∣ 457) : SumSevenCubes 457 :=
  ⟨![6, 6, 2, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_458 (h8 : ¬ 8 ∣ 458) : SumSevenCubes 458 :=
  ⟨![7, 4, 3, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_459 (h8 : ¬ 8 ∣ 459) : SumSevenCubes 459 :=
  ⟨![7, 4, 3, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_460 (h8 : ¬ 8 ∣ 460) : SumSevenCubes 460 :=
  ⟨![7, 3, 3, 3, 3, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_461 (h8 : ¬ 8 ∣ 461) : SumSevenCubes 461 :=
  ⟨![7, 4, 3, 3, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_462 (h8 : ¬ 8 ∣ 462) : SumSevenCubes 462 :=
  ⟨![7, 4, 3, 3, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_463 (h8 : ¬ 8 ∣ 463) : SumSevenCubes 463 :=
  ⟨![7, 4, 3, 3, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_464 (h8 : ¬ 8 ∣ 464) : SumSevenCubes 464 :=
  absurd (by norm_num) h8
private theorem exists_465 (h8 : ¬ 8 ∣ 465) : SumSevenCubes 465 :=
  ⟨![6, 6, 2, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_466 (h8 : ¬ 8 ∣ 466) : SumSevenCubes 466 :=
  ⟨![7, 4, 3, 2, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_467 (h8 : ¬ 8 ∣ 467) : SumSevenCubes 467 :=
  ⟨![7, 3, 3, 3, 3, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_468 (h8 : ¬ 8 ∣ 468) : SumSevenCubes 468 :=
  ⟨![7, 5, 0, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_469 (h8 : ¬ 8 ∣ 469) : SumSevenCubes 469 :=
  ⟨![7, 5, 1, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_470 (h8 : ¬ 8 ∣ 470) : SumSevenCubes 470 :=
  ⟨![7, 5, 1, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_471 (h8 : ¬ 8 ∣ 471) : SumSevenCubes 471 :=
  ⟨![7, 5, 1, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_472 (h8 : ¬ 8 ∣ 472) : SumSevenCubes 472 :=
  absurd (by norm_num) h8
private theorem exists_473 (h8 : ¬ 8 ∣ 473) : SumSevenCubes 473 :=
  ⟨![7, 5, 1, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_474 (h8 : ¬ 8 ∣ 474) : SumSevenCubes 474 :=
  ⟨![7, 4, 4, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_475 (h8 : ¬ 8 ∣ 475) : SumSevenCubes 475 :=
  ⟨![7, 4, 4, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_476 (h8 : ¬ 8 ∣ 476) : SumSevenCubes 476 :=
  ⟨![7, 5, 2, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_477 (h8 : ¬ 8 ∣ 477) : SumSevenCubes 477 :=
  ⟨![7, 5, 2, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_478 (h8 : ¬ 8 ∣ 478) : SumSevenCubes 478 :=
  ⟨![7, 5, 2, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_479 (h8 : ¬ 8 ∣ 479) : SumSevenCubes 479 :=
  ⟨![7, 5, 2, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_480 (h8 : ¬ 8 ∣ 480) : SumSevenCubes 480 :=
  absurd (by norm_num) h8
private theorem exists_481 (h8 : ¬ 8 ∣ 481) : SumSevenCubes 481 :=
  ⟨![7, 4, 4, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_482 (h8 : ¬ 8 ∣ 482) : SumSevenCubes 482 :=
  ⟨![7, 4, 4, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_483 (h8 : ¬ 8 ∣ 483) : SumSevenCubes 483 :=
  ⟨![6, 6, 3, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_484 (h8 : ¬ 8 ∣ 484) : SumSevenCubes 484 :=
  ⟨![7, 5, 2, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_485 (h8 : ¬ 8 ∣ 485) : SumSevenCubes 485 :=
  ⟨![7, 5, 2, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_486 (h8 : ¬ 8 ∣ 486) : SumSevenCubes 486 :=
  ⟨![7, 5, 2, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_487 (h8 : ¬ 8 ∣ 487) : SumSevenCubes 487 :=
  ⟨![7, 5, 2, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_488 (h8 : ¬ 8 ∣ 488) : SumSevenCubes 488 :=
  absurd (by norm_num) h8
private theorem exists_489 (h8 : ¬ 8 ∣ 489) : SumSevenCubes 489 :=
  ⟨![7, 4, 4, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_490 (h8 : ¬ 8 ∣ 490) : SumSevenCubes 490 :=
  ⟨![7, 4, 3, 3, 3, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_491 (h8 : ¬ 8 ∣ 491) : SumSevenCubes 491 :=
  ⟨![6, 6, 3, 2, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_492 (h8 : ¬ 8 ∣ 492) : SumSevenCubes 492 :=
  ⟨![7, 5, 2, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_493 (h8 : ¬ 8 ∣ 493) : SumSevenCubes 493 :=
  ⟨![7, 5, 2, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_494 (h8 : ¬ 8 ∣ 494) : SumSevenCubes 494 :=
  ⟨![7, 5, 2, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_495 (h8 : ¬ 8 ∣ 495) : SumSevenCubes 495 :=
  ⟨![7, 5, 3, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_496 (h8 : ¬ 8 ∣ 496) : SumSevenCubes 496 :=
  absurd (by norm_num) h8
private theorem exists_497 (h8 : ¬ 8 ∣ 497) : SumSevenCubes 497 :=
  ⟨![7, 5, 3, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_498 (h8 : ¬ 8 ∣ 498) : SumSevenCubes 498 :=
  ⟨![7, 5, 3, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_499 (h8 : ¬ 8 ∣ 499) : SumSevenCubes 499 :=
  ⟨![7, 5, 3, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_500 (h8 : ¬ 8 ∣ 500) : SumSevenCubes 500 :=
  ⟨![7, 5, 2, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_501 (h8 : ¬ 8 ∣ 501) : SumSevenCubes 501 :=
  ⟨![7, 5, 2, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_502 (h8 : ¬ 8 ∣ 502) : SumSevenCubes 502 :=
  ⟨![6, 6, 3, 3, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_503 (h8 : ¬ 8 ∣ 503) : SumSevenCubes 503 :=
  ⟨![7, 5, 3, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_504 (h8 : ¬ 8 ∣ 504) : SumSevenCubes 504 :=
  absurd (by norm_num) h8
private theorem exists_505 (h8 : ¬ 8 ∣ 505) : SumSevenCubes 505 :=
  ⟨![7, 5, 3, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_506 (h8 : ¬ 8 ∣ 506) : SumSevenCubes 506 :=
  ⟨![7, 5, 3, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_507 (h8 : ¬ 8 ∣ 507) : SumSevenCubes 507 :=
  ⟨![7, 4, 4, 3, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_508 (h8 : ¬ 8 ∣ 508) : SumSevenCubes 508 :=
  ⟨![7, 5, 2, 2, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_509 (h8 : ¬ 8 ∣ 509) : SumSevenCubes 509 :=
  ⟨![6, 5, 5, 3, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_510 (h8 : ¬ 8 ∣ 510) : SumSevenCubes 510 :=
  ⟨![6, 6, 3, 3, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_511 (h8 : ¬ 8 ∣ 511) : SumSevenCubes 511 :=
  ⟨![7, 5, 3, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_512 (h8 : ¬ 8 ∣ 512) : SumSevenCubes 512 :=
  absurd (by norm_num) h8
private theorem exists_513 (h8 : ¬ 8 ∣ 513) : SumSevenCubes 513 :=
  ⟨![8, 1, 0, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_514 (h8 : ¬ 8 ∣ 514) : SumSevenCubes 514 :=
  ⟨![8, 1, 1, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_515 (h8 : ¬ 8 ∣ 515) : SumSevenCubes 515 :=
  ⟨![8, 1, 1, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_516 (h8 : ¬ 8 ∣ 516) : SumSevenCubes 516 :=
  ⟨![8, 1, 1, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_517 (h8 : ¬ 8 ∣ 517) : SumSevenCubes 517 :=
  ⟨![8, 1, 1, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_518 (h8 : ¬ 8 ∣ 518) : SumSevenCubes 518 :=
  ⟨![8, 1, 1, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_519 (h8 : ¬ 8 ∣ 519) : SumSevenCubes 519 :=
  ⟨![7, 5, 3, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_520 (h8 : ¬ 8 ∣ 520) : SumSevenCubes 520 :=
  absurd (by norm_num) h8
private theorem exists_521 (h8 : ¬ 8 ∣ 521) : SumSevenCubes 521 :=
  ⟨![8, 2, 1, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_522 (h8 : ¬ 8 ∣ 522) : SumSevenCubes 522 :=
  ⟨![8, 2, 1, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_523 (h8 : ¬ 8 ∣ 523) : SumSevenCubes 523 :=
  ⟨![8, 2, 1, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_524 (h8 : ¬ 8 ∣ 524) : SumSevenCubes 524 :=
  ⟨![8, 2, 1, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_525 (h8 : ¬ 8 ∣ 525) : SumSevenCubes 525 :=
  ⟨![8, 2, 1, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_526 (h8 : ¬ 8 ∣ 526) : SumSevenCubes 526 :=
  ⟨![7, 4, 4, 3, 3, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_527 (h8 : ¬ 8 ∣ 527) : SumSevenCubes 527 :=
  ⟨![7, 5, 3, 2, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_528 (h8 : ¬ 8 ∣ 528) : SumSevenCubes 528 :=
  absurd (by norm_num) h8
private theorem exists_529 (h8 : ¬ 8 ∣ 529) : SumSevenCubes 529 :=
  ⟨![8, 2, 2, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_530 (h8 : ¬ 8 ∣ 530) : SumSevenCubes 530 :=
  ⟨![8, 2, 2, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_531 (h8 : ¬ 8 ∣ 531) : SumSevenCubes 531 :=
  ⟨![8, 2, 2, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_532 (h8 : ¬ 8 ∣ 532) : SumSevenCubes 532 :=
  ⟨![8, 2, 2, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_533 (h8 : ¬ 8 ∣ 533) : SumSevenCubes 533 :=
  ⟨![7, 5, 4, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_534 (h8 : ¬ 8 ∣ 534) : SumSevenCubes 534 :=
  ⟨![7, 5, 4, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_535 (h8 : ¬ 8 ∣ 535) : SumSevenCubes 535 :=
  ⟨![7, 5, 4, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_536 (h8 : ¬ 8 ∣ 536) : SumSevenCubes 536 :=
  absurd (by norm_num) h8
private theorem exists_537 (h8 : ¬ 8 ∣ 537) : SumSevenCubes 537 :=
  ⟨![8, 2, 2, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_538 (h8 : ¬ 8 ∣ 538) : SumSevenCubes 538 :=
  ⟨![8, 2, 2, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_539 (h8 : ¬ 8 ∣ 539) : SumSevenCubes 539 :=
  ⟨![8, 3, 0, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_540 (h8 : ¬ 8 ∣ 540) : SumSevenCubes 540 :=
  ⟨![8, 3, 1, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_541 (h8 : ¬ 8 ∣ 541) : SumSevenCubes 541 :=
  ⟨![8, 3, 1, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_542 (h8 : ¬ 8 ∣ 542) : SumSevenCubes 542 :=
  ⟨![8, 3, 1, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_543 (h8 : ¬ 8 ∣ 543) : SumSevenCubes 543 :=
  ⟨![8, 3, 1, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_544 (h8 : ¬ 8 ∣ 544) : SumSevenCubes 544 :=
  absurd (by norm_num) h8
private theorem exists_545 (h8 : ¬ 8 ∣ 545) : SumSevenCubes 545 :=
  ⟨![8, 2, 2, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_546 (h8 : ¬ 8 ∣ 546) : SumSevenCubes 546 :=
  ⟨![8, 2, 2, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_547 (h8 : ¬ 8 ∣ 547) : SumSevenCubes 547 :=
  ⟨![8, 3, 2, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_548 (h8 : ¬ 8 ∣ 548) : SumSevenCubes 548 :=
  ⟨![8, 3, 2, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_549 (h8 : ¬ 8 ∣ 549) : SumSevenCubes 549 :=
  ⟨![8, 3, 2, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_550 (h8 : ¬ 8 ∣ 550) : SumSevenCubes 550 :=
  ⟨![8, 3, 2, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_551 (h8 : ¬ 8 ∣ 551) : SumSevenCubes 551 :=
  ⟨![8, 3, 2, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_552 (h8 : ¬ 8 ∣ 552) : SumSevenCubes 552 :=
  absurd (by norm_num) h8
private theorem exists_553 (h8 : ¬ 8 ∣ 553) : SumSevenCubes 553 :=
  ⟨![8, 2, 2, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_554 (h8 : ¬ 8 ∣ 554) : SumSevenCubes 554 :=
  ⟨![6, 5, 5, 4, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_555 (h8 : ¬ 8 ∣ 555) : SumSevenCubes 555 :=
  ⟨![8, 3, 2, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_556 (h8 : ¬ 8 ∣ 556) : SumSevenCubes 556 :=
  ⟨![8, 3, 2, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_557 (h8 : ¬ 8 ∣ 557) : SumSevenCubes 557 :=
  ⟨![8, 3, 2, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_558 (h8 : ¬ 8 ∣ 558) : SumSevenCubes 558 :=
  ⟨![8, 3, 2, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_559 (h8 : ¬ 8 ∣ 559) : SumSevenCubes 559 :=
  ⟨![7, 6, 0, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_560 (h8 : ¬ 8 ∣ 560) : SumSevenCubes 560 :=
  absurd (by norm_num) h8
private theorem exists_561 (h8 : ¬ 8 ∣ 561) : SumSevenCubes 561 :=
  ⟨![7, 6, 1, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_562 (h8 : ¬ 8 ∣ 562) : SumSevenCubes 562 :=
  ⟨![7, 6, 1, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_563 (h8 : ¬ 8 ∣ 563) : SumSevenCubes 563 :=
  ⟨![8, 3, 2, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_564 (h8 : ¬ 8 ∣ 564) : SumSevenCubes 564 :=
  ⟨![8, 3, 2, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_565 (h8 : ¬ 8 ∣ 565) : SumSevenCubes 565 :=
  ⟨![8, 3, 2, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_566 (h8 : ¬ 8 ∣ 566) : SumSevenCubes 566 :=
  ⟨![8, 3, 3, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_567 (h8 : ¬ 8 ∣ 567) : SumSevenCubes 567 :=
  ⟨![8, 3, 3, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_568 (h8 : ¬ 8 ∣ 568) : SumSevenCubes 568 :=
  absurd (by norm_num) h8
private theorem exists_569 (h8 : ¬ 8 ∣ 569) : SumSevenCubes 569 :=
  ⟨![8, 3, 3, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_570 (h8 : ¬ 8 ∣ 570) : SumSevenCubes 570 :=
  ⟨![8, 3, 3, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_571 (h8 : ¬ 8 ∣ 571) : SumSevenCubes 571 :=
  ⟨![8, 3, 2, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_572 (h8 : ¬ 8 ∣ 572) : SumSevenCubes 572 :=
  ⟨![8, 3, 2, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_573 (h8 : ¬ 8 ∣ 573) : SumSevenCubes 573 :=
  ⟨![6, 6, 5, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_574 (h8 : ¬ 8 ∣ 574) : SumSevenCubes 574 :=
  ⟨![8, 3, 3, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_575 (h8 : ¬ 8 ∣ 575) : SumSevenCubes 575 :=
  ⟨![8, 3, 3, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_576 (h8 : ¬ 8 ∣ 576) : SumSevenCubes 576 :=
  absurd (by norm_num) h8
private theorem exists_577 (h8 : ¬ 8 ∣ 577) : SumSevenCubes 577 :=
  ⟨![8, 4, 1, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_578 (h8 : ¬ 8 ∣ 578) : SumSevenCubes 578 :=
  ⟨![8, 4, 1, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_579 (h8 : ¬ 8 ∣ 579) : SumSevenCubes 579 :=
  ⟨![8, 4, 1, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_580 (h8 : ¬ 8 ∣ 580) : SumSevenCubes 580 :=
  ⟨![8, 4, 1, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_581 (h8 : ¬ 8 ∣ 581) : SumSevenCubes 581 :=
  ⟨![8, 4, 1, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_582 (h8 : ¬ 8 ∣ 582) : SumSevenCubes 582 :=
  ⟨![8, 3, 3, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_583 (h8 : ¬ 8 ∣ 583) : SumSevenCubes 583 :=
  ⟨![8, 3, 3, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_584 (h8 : ¬ 8 ∣ 584) : SumSevenCubes 584 :=
  absurd (by norm_num) h8
private theorem exists_585 (h8 : ¬ 8 ∣ 585) : SumSevenCubes 585 :=
  ⟨![8, 4, 2, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_586 (h8 : ¬ 8 ∣ 586) : SumSevenCubes 586 :=
  ⟨![8, 4, 2, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_587 (h8 : ¬ 8 ∣ 587) : SumSevenCubes 587 :=
  ⟨![8, 4, 2, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_588 (h8 : ¬ 8 ∣ 588) : SumSevenCubes 588 :=
  ⟨![8, 4, 2, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_589 (h8 : ¬ 8 ∣ 589) : SumSevenCubes 589 :=
  ⟨![7, 6, 3, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_590 (h8 : ¬ 8 ∣ 590) : SumSevenCubes 590 :=
  ⟨![8, 3, 3, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_591 (h8 : ¬ 8 ∣ 591) : SumSevenCubes 591 :=
  ⟨![8, 3, 3, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_592 (h8 : ¬ 8 ∣ 592) : SumSevenCubes 592 :=
  absurd (by norm_num) h8
private theorem exists_593 (h8 : ¬ 8 ∣ 593) : SumSevenCubes 593 :=
  ⟨![8, 4, 2, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_594 (h8 : ¬ 8 ∣ 594) : SumSevenCubes 594 :=
  ⟨![8, 4, 2, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_595 (h8 : ¬ 8 ∣ 595) : SumSevenCubes 595 :=
  ⟨![8, 4, 2, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_596 (h8 : ¬ 8 ∣ 596) : SumSevenCubes 596 :=
  ⟨![8, 3, 3, 3, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_597 (h8 : ¬ 8 ∣ 597) : SumSevenCubes 597 :=
  ⟨![7, 6, 3, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_598 (h8 : ¬ 8 ∣ 598) : SumSevenCubes 598 :=
  ⟨![8, 3, 3, 2, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_599 (h8 : ¬ 8 ∣ 599) : SumSevenCubes 599 :=
  ⟨![7, 6, 2, 2, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_600 (h8 : ¬ 8 ∣ 600) : SumSevenCubes 600 :=
  absurd (by norm_num) h8
private theorem exists_601 (h8 : ¬ 8 ∣ 601) : SumSevenCubes 601 :=
  ⟨![8, 4, 2, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_602 (h8 : ¬ 8 ∣ 602) : SumSevenCubes 602 :=
  ⟨![8, 4, 2, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_603 (h8 : ¬ 8 ∣ 603) : SumSevenCubes 603 :=
  ⟨![8, 4, 3, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_604 (h8 : ¬ 8 ∣ 604) : SumSevenCubes 604 :=
  ⟨![8, 4, 3, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_block_455_474 (n : ℕ) (hlo : 455 ≤ n) (hhi : n ≤ 474) (h8 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
  · exact exists_455 h8
  · exact exists_456 h8
  · exact exists_457 h8
  · exact exists_458 h8
  · exact exists_459 h8
  · exact exists_460 h8
  · exact exists_461 h8
  · exact exists_462 h8
  · exact exists_463 h8
  · exact exists_464 h8
  · exact exists_465 h8
  · exact exists_466 h8
  · exact exists_467 h8
  · exact exists_468 h8
  · exact exists_469 h8
  · exact exists_470 h8
  · exact exists_471 h8
  · exact exists_472 h8
  · exact exists_473 h8
  · exact exists_474 h8
private theorem exists_block_475_494 (n : ℕ) (hlo : 475 ≤ n) (hhi : n ≤ 494) (h8 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
  · exact exists_475 h8
  · exact exists_476 h8
  · exact exists_477 h8
  · exact exists_478 h8
  · exact exists_479 h8
  · exact exists_480 h8
  · exact exists_481 h8
  · exact exists_482 h8
  · exact exists_483 h8
  · exact exists_484 h8
  · exact exists_485 h8
  · exact exists_486 h8
  · exact exists_487 h8
  · exact exists_488 h8
  · exact exists_489 h8
  · exact exists_490 h8
  · exact exists_491 h8
  · exact exists_492 h8
  · exact exists_493 h8
  · exact exists_494 h8
private theorem exists_block_495_514 (n : ℕ) (hlo : 495 ≤ n) (hhi : n ≤ 514) (h8 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
  · exact exists_495 h8
  · exact exists_496 h8
  · exact exists_497 h8
  · exact exists_498 h8
  · exact exists_499 h8
  · exact exists_500 h8
  · exact exists_501 h8
  · exact exists_502 h8
  · exact exists_503 h8
  · exact exists_504 h8
  · exact exists_505 h8
  · exact exists_506 h8
  · exact exists_507 h8
  · exact exists_508 h8
  · exact exists_509 h8
  · exact exists_510 h8
  · exact exists_511 h8
  · exact exists_512 h8
  · exact exists_513 h8
  · exact exists_514 h8
private theorem exists_block_515_534 (n : ℕ) (hlo : 515 ≤ n) (hhi : n ≤ 534) (h8 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
  · exact exists_515 h8
  · exact exists_516 h8
  · exact exists_517 h8
  · exact exists_518 h8
  · exact exists_519 h8
  · exact exists_520 h8
  · exact exists_521 h8
  · exact exists_522 h8
  · exact exists_523 h8
  · exact exists_524 h8
  · exact exists_525 h8
  · exact exists_526 h8
  · exact exists_527 h8
  · exact exists_528 h8
  · exact exists_529 h8
  · exact exists_530 h8
  · exact exists_531 h8
  · exact exists_532 h8
  · exact exists_533 h8
  · exact exists_534 h8
private theorem exists_block_535_554 (n : ℕ) (hlo : 535 ≤ n) (hhi : n ≤ 554) (h8 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
  · exact exists_535 h8
  · exact exists_536 h8
  · exact exists_537 h8
  · exact exists_538 h8
  · exact exists_539 h8
  · exact exists_540 h8
  · exact exists_541 h8
  · exact exists_542 h8
  · exact exists_543 h8
  · exact exists_544 h8
  · exact exists_545 h8
  · exact exists_546 h8
  · exact exists_547 h8
  · exact exists_548 h8
  · exact exists_549 h8
  · exact exists_550 h8
  · exact exists_551 h8
  · exact exists_552 h8
  · exact exists_553 h8
  · exact exists_554 h8
private theorem exists_block_555_574 (n : ℕ) (hlo : 555 ≤ n) (hhi : n ≤ 574) (h8 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
  · exact exists_555 h8
  · exact exists_556 h8
  · exact exists_557 h8
  · exact exists_558 h8
  · exact exists_559 h8
  · exact exists_560 h8
  · exact exists_561 h8
  · exact exists_562 h8
  · exact exists_563 h8
  · exact exists_564 h8
  · exact exists_565 h8
  · exact exists_566 h8
  · exact exists_567 h8
  · exact exists_568 h8
  · exact exists_569 h8
  · exact exists_570 h8
  · exact exists_571 h8
  · exact exists_572 h8
  · exact exists_573 h8
  · exact exists_574 h8
private theorem exists_block_575_594 (n : ℕ) (hlo : 575 ≤ n) (hhi : n ≤ 594) (h8 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
  · exact exists_575 h8
  · exact exists_576 h8
  · exact exists_577 h8
  · exact exists_578 h8
  · exact exists_579 h8
  · exact exists_580 h8
  · exact exists_581 h8
  · exact exists_582 h8
  · exact exists_583 h8
  · exact exists_584 h8
  · exact exists_585 h8
  · exact exists_586 h8
  · exact exists_587 h8
  · exact exists_588 h8
  · exact exists_589 h8
  · exact exists_590 h8
  · exact exists_591 h8
  · exact exists_592 h8
  · exact exists_593 h8
  · exact exists_594 h8
private theorem exists_block_595_604 (n : ℕ) (hlo : 595 ≤ n) (hhi : n ≤ 604) (h8 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
  · exact exists_595 h8
  · exact exists_596 h8
  · exact exists_597 h8
  · exact exists_598 h8
  · exact exists_599 h8
  · exact exists_600 h8
  · exact exists_601 h8
  · exact exists_602 h8
  · exact exists_603 h8
  · exact exists_604 h8

private theorem exists_of_range (n : ℕ) (hn : 454 < n) (hN : n ≤ 604) (h8 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  rcases Nat.lt_or_ge n 475 with h475 | h475
  · exact exists_block_455_474 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h475) h8
  rcases Nat.lt_or_ge n 495 with h495 | h495
  · exact exists_block_475_494 n h475 (Nat.lt_succ_iff.mp h495) h8
  rcases Nat.lt_or_ge n 515 with h515 | h515
  · exact exists_block_495_514 n h495 (Nat.lt_succ_iff.mp h515) h8
  rcases Nat.lt_or_ge n 535 with h535 | h535
  · exact exists_block_515_534 n h515 (Nat.lt_succ_iff.mp h535) h8
  rcases Nat.lt_or_ge n 555 with h555 | h555
  · exact exists_block_535_554 n h535 (Nat.lt_succ_iff.mp h555) h8
  rcases Nat.lt_or_ge n 575 with h575 | h575
  · exact exists_block_555_574 n h555 (Nat.lt_succ_iff.mp h575) h8
  rcases Nat.lt_or_ge n 595 with h595 | h595
  · exact exists_block_575_594 n h575 (Nat.lt_succ_iff.mp h595) h8
  exact exists_block_595_604 n h595 hN h8

def H1 : Prop :=
  ∀ n : ℕ, 454 < n → n ≤ 604 → ¬ 8 ∣ n → SumSevenCubes n

def H2 : Prop :=
  ∀ n : ℕ, 604 < n → ¬ 8 ∣ n → SumSevenCubes n

theorem H1_holds : H1 := by
  intro n hn hN h8
  exact exists_of_range n hn hN h8

theorem main : H1 → H2 → OMA.R_oeis_a018888_R1.H2 := by
  intro h1 h2 n hn h8
  rcases Nat.lt_or_ge 604 n with h | h
  · exact h2 n h h8
  · exact h1 n hn h h8

end OMA.R_oeis_a018888_R1_H2_R1
