import OMAReductions.R_oeis_a282172_R1_H2_R1_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a282172.R1.H2.R1.H1.R1 at n = 600 (cases in [451, 600]). -/

namespace OMA.R_oeis_a282172_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a282172

private theorem exists_451 (he : Even 451) : ∃ a b c d e : ℕ, 451 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_452 (he : Even 452) : ∃ a b c d e : ℕ, 452 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 9, 11, by norm_num [tet]⟩
private theorem exists_453 (he : Even 453) : ∃ a b c d e : ℕ, 453 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_454 (he : Even 454) : ∃ a b c d e : ℕ, 454 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 7, 7, 11, by norm_num [tet]⟩
private theorem exists_455 (he : Even 455) : ∃ a b c d e : ℕ, 455 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_456 (he : Even 456) : ∃ a b c d e : ℕ, 456 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 1, 13, by norm_num [tet]⟩
private theorem exists_457 (he : Even 457) : ∃ a b c d e : ℕ, 457 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_458 (he : Even 458) : ∃ a b c d e : ℕ, 458 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 7, 12, by norm_num [tet]⟩
private theorem exists_459 (he : Even 459) : ∃ a b c d e : ℕ, 459 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_460 (he : Even 460) : ∃ a b c d e : ℕ, 460 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 2, 13, by norm_num [tet]⟩
private theorem exists_461 (he : Even 461) : ∃ a b c d e : ℕ, 461 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_462 (he : Even 462) : ∃ a b c d e : ℕ, 462 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 6, 8, 11, by norm_num [tet]⟩
private theorem exists_463 (he : Even 463) : ∃ a b c d e : ℕ, 463 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_464 (he : Even 464) : ∃ a b c d e : ℕ, 464 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 2, 13, by norm_num [tet]⟩
private theorem exists_465 (he : Even 465) : ∃ a b c d e : ℕ, 465 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_466 (he : Even 466) : ∃ a b c d e : ℕ, 466 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 3, 13, by norm_num [tet]⟩
private theorem exists_467 (he : Even 467) : ∃ a b c d e : ℕ, 467 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_468 (he : Even 468) : ∃ a b c d e : ℕ, 468 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 7, 12, by norm_num [tet]⟩
private theorem exists_469 (he : Even 469) : ∃ a b c d e : ℕ, 469 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_470 (he : Even 470) : ∃ a b c d e : ℕ, 470 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 3, 13, by norm_num [tet]⟩
private theorem exists_471 (he : Even 471) : ∃ a b c d e : ℕ, 471 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_472 (he : Even 472) : ∃ a b c d e : ℕ, 472 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 4, 9, 11, by norm_num [tet]⟩
private theorem exists_473 (he : Even 473) : ∃ a b c d e : ℕ, 473 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_474 (he : Even 474) : ∃ a b c d e : ℕ, 474 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 4, 7, 7, 11, by norm_num [tet]⟩
private theorem exists_475 (he : Even 475) : ∃ a b c d e : ℕ, 475 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_476 (he : Even 476) : ∃ a b c d e : ℕ, 476 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 4, 13, by norm_num [tet]⟩
private theorem exists_477 (he : Even 477) : ∃ a b c d e : ℕ, 477 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_478 (he : Even 478) : ∃ a b c d e : ℕ, 478 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 3, 4, 7, 12, by norm_num [tet]⟩
private theorem exists_479 (he : Even 479) : ∃ a b c d e : ℕ, 479 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_480 (he : Even 480) : ∃ a b c d e : ℕ, 480 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 4, 13, by norm_num [tet]⟩
private theorem exists_481 (he : Even 481) : ∃ a b c d e : ℕ, 481 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_482 (he : Even 482) : ∃ a b c d e : ℕ, 482 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 4, 6, 8, 11, by norm_num [tet]⟩
private theorem exists_483 (he : Even 483) : ∃ a b c d e : ℕ, 483 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_484 (he : Even 484) : ∃ a b c d e : ℕ, 484 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 8, 12, by norm_num [tet]⟩
private theorem exists_485 (he : Even 485) : ∃ a b c d e : ℕ, 485 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_486 (he : Even 486) : ∃ a b c d e : ℕ, 486 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 9, 11, by norm_num [tet]⟩
private theorem exists_487 (he : Even 487) : ∃ a b c d e : ℕ, 487 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_488 (he : Even 488) : ∃ a b c d e : ℕ, 488 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 8, 12, by norm_num [tet]⟩
private theorem exists_489 (he : Even 489) : ∃ a b c d e : ℕ, 489 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_490 (he : Even 490) : ∃ a b c d e : ℕ, 490 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 5, 13, by norm_num [tet]⟩
private theorem exists_491 (he : Even 491) : ∃ a b c d e : ℕ, 491 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_492 (he : Even 492) : ∃ a b c d e : ℕ, 492 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 5, 13, by norm_num [tet]⟩
private theorem exists_493 (he : Even 493) : ∃ a b c d e : ℕ, 493 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_494 (he : Even 494) : ∃ a b c d e : ℕ, 494 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 5, 13, by norm_num [tet]⟩
private theorem exists_495 (he : Even 495) : ∃ a b c d e : ℕ, 495 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_496 (he : Even 496) : ∃ a b c d e : ℕ, 496 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 6, 10, 10, by norm_num [tet]⟩
private theorem exists_497 (he : Even 497) : ∃ a b c d e : ℕ, 497 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_498 (he : Even 498) : ∃ a b c d e : ℕ, 498 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 2, 5, 13, by norm_num [tet]⟩
private theorem exists_499 (he : Even 499) : ∃ a b c d e : ℕ, 499 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_500 (he : Even 500) : ∃ a b c d e : ℕ, 500 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 5, 13, by norm_num [tet]⟩
private theorem exists_501 (he : Even 501) : ∃ a b c d e : ℕ, 501 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_502 (he : Even 502) : ∃ a b c d e : ℕ, 502 = tet a + tet b + tet c + tet d + tet e :=
  ⟨1, 1, 3, 5, 13, by norm_num [tet]⟩
private theorem exists_503 (he : Even 503) : ∃ a b c d e : ℕ, 503 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_504 (he : Even 504) : ∃ a b c d e : ℕ, 504 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 8, 12, by norm_num [tet]⟩
private theorem exists_505 (he : Even 505) : ∃ a b c d e : ℕ, 505 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_506 (he : Even 506) : ∃ a b c d e : ℕ, 506 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 10, 11, by norm_num [tet]⟩
private theorem exists_507 (he : Even 507) : ∃ a b c d e : ℕ, 507 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_508 (he : Even 508) : ∃ a b c d e : ℕ, 508 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 10, 11, by norm_num [tet]⟩
private theorem exists_509 (he : Even 509) : ∃ a b c d e : ℕ, 509 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_510 (he : Even 510) : ∃ a b c d e : ℕ, 510 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 10, 11, by norm_num [tet]⟩
private theorem exists_511 (he : Even 511) : ∃ a b c d e : ℕ, 511 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_512 (he : Even 512) : ∃ a b c d e : ℕ, 512 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 6, 13, by norm_num [tet]⟩
private theorem exists_513 (he : Even 513) : ∃ a b c d e : ℕ, 513 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_514 (he : Even 514) : ∃ a b c d e : ℕ, 514 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 2, 10, 11, by norm_num [tet]⟩
private theorem exists_515 (he : Even 515) : ∃ a b c d e : ℕ, 515 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_516 (he : Even 516) : ∃ a b c d e : ℕ, 516 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 10, 11, by norm_num [tet]⟩
private theorem exists_517 (he : Even 517) : ∃ a b c d e : ℕ, 517 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_518 (he : Even 518) : ∃ a b c d e : ℕ, 518 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 5, 5, 7, 12, by norm_num [tet]⟩
private theorem exists_519 (he : Even 519) : ∃ a b c d e : ℕ, 519 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_520 (he : Even 520) : ∃ a b c d e : ℕ, 520 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 5, 8, 12, by norm_num [tet]⟩
private theorem exists_521 (he : Even 521) : ∃ a b c d e : ℕ, 521 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_522 (he : Even 522) : ∃ a b c d e : ℕ, 522 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 3, 6, 13, by norm_num [tet]⟩
private theorem exists_523 (he : Even 523) : ∃ a b c d e : ℕ, 523 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_524 (he : Even 524) : ∃ a b c d e : ℕ, 524 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 7, 10, 10, by norm_num [tet]⟩
private theorem exists_525 (he : Even 525) : ∃ a b c d e : ℕ, 525 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_526 (he : Even 526) : ∃ a b c d e : ℕ, 526 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 10, 11, by norm_num [tet]⟩
private theorem exists_527 (he : Even 527) : ∃ a b c d e : ℕ, 527 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_528 (he : Even 528) : ∃ a b c d e : ℕ, 528 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 7, 10, 10, by norm_num [tet]⟩
private theorem exists_529 (he : Even 529) : ∃ a b c d e : ℕ, 529 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_530 (he : Even 530) : ∃ a b c d e : ℕ, 530 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 9, 12, by norm_num [tet]⟩
private theorem exists_531 (he : Even 531) : ∃ a b c d e : ℕ, 531 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_532 (he : Even 532) : ∃ a b c d e : ℕ, 532 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 7, 7, 12, by norm_num [tet]⟩
private theorem exists_533 (he : Even 533) : ∃ a b c d e : ℕ, 533 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_534 (he : Even 534) : ∃ a b c d e : ℕ, 534 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 9, 12, by norm_num [tet]⟩
private theorem exists_535 (he : Even 535) : ∃ a b c d e : ℕ, 535 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_536 (he : Even 536) : ∃ a b c d e : ℕ, 536 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 7, 9, 11, by norm_num [tet]⟩
private theorem exists_537 (he : Even 537) : ∃ a b c d e : ℕ, 537 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_538 (he : Even 538) : ∃ a b c d e : ℕ, 538 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 7, 7, 7, 11, by norm_num [tet]⟩
private theorem exists_539 (he : Even 539) : ∃ a b c d e : ℕ, 539 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_540 (he : Even 540) : ∃ a b c d e : ℕ, 540 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 7, 13, by norm_num [tet]⟩
private theorem exists_541 (he : Even 541) : ∃ a b c d e : ℕ, 541 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_542 (he : Even 542) : ∃ a b c d e : ℕ, 542 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 5, 10, 11, by norm_num [tet]⟩
private theorem exists_543 (he : Even 543) : ∃ a b c d e : ℕ, 543 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_544 (he : Even 544) : ∃ a b c d e : ℕ, 544 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 7, 13, by norm_num [tet]⟩
private theorem exists_545 (he : Even 545) : ∃ a b c d e : ℕ, 545 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_546 (he : Even 546) : ∃ a b c d e : ℕ, 546 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 6, 13, by norm_num [tet]⟩
private theorem exists_547 (he : Even 547) : ∃ a b c d e : ℕ, 547 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_548 (he : Even 548) : ∃ a b c d e : ℕ, 548 = tet a + tet b + tet c + tet d + tet e :=
  ⟨1, 1, 5, 6, 13, by norm_num [tet]⟩
private theorem exists_549 (he : Even 549) : ∃ a b c d e : ℕ, 549 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_550 (he : Even 550) : ∃ a b c d e : ℕ, 550 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 9, 9, 10, by norm_num [tet]⟩
private theorem exists_551 (he : Even 551) : ∃ a b c d e : ℕ, 551 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_552 (he : Even 552) : ∃ a b c d e : ℕ, 552 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 4, 7, 7, 12, by norm_num [tet]⟩
private theorem exists_553 (he : Even 553) : ∃ a b c d e : ℕ, 553 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_554 (he : Even 554) : ∃ a b c d e : ℕ, 554 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 9, 9, 10, by norm_num [tet]⟩
private theorem exists_555 (he : Even 555) : ∃ a b c d e : ℕ, 555 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_556 (he : Even 556) : ∃ a b c d e : ℕ, 556 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 3, 5, 6, 13, by norm_num [tet]⟩
private theorem exists_557 (he : Even 557) : ∃ a b c d e : ℕ, 557 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_558 (he : Even 558) : ∃ a b c d e : ℕ, 558 = tet a + tet b + tet c + tet d + tet e :=
  ⟨2, 2, 9, 9, 10, by norm_num [tet]⟩
private theorem exists_559 (he : Even 559) : ∃ a b c d e : ℕ, 559 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_560 (he : Even 560) : ∃ a b c d e : ℕ, 560 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 0, 14, by norm_num [tet]⟩
private theorem exists_561 (he : Even 561) : ∃ a b c d e : ℕ, 561 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_562 (he : Even 562) : ∃ a b c d e : ℕ, 562 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 1, 14, by norm_num [tet]⟩
private theorem exists_563 (he : Even 563) : ∃ a b c d e : ℕ, 563 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_564 (he : Even 564) : ∃ a b c d e : ℕ, 564 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 2, 14, by norm_num [tet]⟩
private theorem exists_565 (he : Even 565) : ∃ a b c d e : ℕ, 565 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_566 (he : Even 566) : ∃ a b c d e : ℕ, 566 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 2, 14, by norm_num [tet]⟩
private theorem exists_567 (he : Even 567) : ∃ a b c d e : ℕ, 567 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_568 (he : Even 568) : ∃ a b c d e : ℕ, 568 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 2, 14, by norm_num [tet]⟩
private theorem exists_569 (he : Even 569) : ∃ a b c d e : ℕ, 569 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_570 (he : Even 570) : ∃ a b c d e : ℕ, 570 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 3, 14, by norm_num [tet]⟩
private theorem exists_571 (he : Even 571) : ∃ a b c d e : ℕ, 571 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_572 (he : Even 572) : ∃ a b c d e : ℕ, 572 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 11, 11, by norm_num [tet]⟩
private theorem exists_573 (he : Even 573) : ∃ a b c d e : ℕ, 573 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_574 (he : Even 574) : ∃ a b c d e : ℕ, 574 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 3, 14, by norm_num [tet]⟩
private theorem exists_575 (he : Even 575) : ∃ a b c d e : ℕ, 575 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_576 (he : Even 576) : ∃ a b c d e : ℕ, 576 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 8, 13, by norm_num [tet]⟩
private theorem exists_577 (he : Even 577) : ∃ a b c d e : ℕ, 577 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_578 (he : Even 578) : ∃ a b c d e : ℕ, 578 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 2, 3, 14, by norm_num [tet]⟩
private theorem exists_579 (he : Even 579) : ∃ a b c d e : ℕ, 579 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_580 (he : Even 580) : ∃ a b c d e : ℕ, 580 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 4, 14, by norm_num [tet]⟩
private theorem exists_581 (he : Even 581) : ∃ a b c d e : ℕ, 581 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_582 (he : Even 582) : ∃ a b c d e : ℕ, 582 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 11, 11, by norm_num [tet]⟩
private theorem exists_583 (he : Even 583) : ∃ a b c d e : ℕ, 583 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_584 (he : Even 584) : ∃ a b c d e : ℕ, 584 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 10, 12, by norm_num [tet]⟩
private theorem exists_585 (he : Even 585) : ∃ a b c d e : ℕ, 585 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_586 (he : Even 586) : ∃ a b c d e : ℕ, 586 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 10, 12, by norm_num [tet]⟩
private theorem exists_587 (he : Even 587) : ∃ a b c d e : ℕ, 587 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_588 (he : Even 588) : ∃ a b c d e : ℕ, 588 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 10, 12, by norm_num [tet]⟩
private theorem exists_589 (he : Even 589) : ∃ a b c d e : ℕ, 589 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_590 (he : Even 590) : ∃ a b c d e : ℕ, 590 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 4, 14, by norm_num [tet]⟩
private theorem exists_591 (he : Even 591) : ∃ a b c d e : ℕ, 591 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_592 (he : Even 592) : ∃ a b c d e : ℕ, 592 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 11, 11, by norm_num [tet]⟩
private theorem exists_593 (he : Even 593) : ∃ a b c d e : ℕ, 593 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_594 (he : Even 594) : ∃ a b c d e : ℕ, 594 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 10, 12, by norm_num [tet]⟩
private theorem exists_595 (he : Even 595) : ∃ a b c d e : ℕ, 595 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_596 (he : Even 596) : ∃ a b c d e : ℕ, 596 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 5, 14, by norm_num [tet]⟩
private theorem exists_597 (he : Even 597) : ∃ a b c d e : ℕ, 597 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_598 (he : Even 598) : ∃ a b c d e : ℕ, 598 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 3, 10, 12, by norm_num [tet]⟩
private theorem exists_599 (he : Even 599) : ∃ a b c d e : ℕ, 599 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_600 (he : Even 600) : ∃ a b c d e : ℕ, 600 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 4, 14, by norm_num [tet]⟩

private theorem block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) (h0 : Even n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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
private theorem block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) (h0 : Even n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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
private theorem block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (h0 : Even n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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

private theorem of_range (n : ℕ) (hlo : 451 ≤ n) (hN : n ≤ 600) (h0 : Even n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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

def H1 : Prop := ∀ n : ℕ, 450 < n → n ≤ 600 → Even n → ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e

def H2 : Prop := ∀ n : ℕ, 600 < n → Even n → ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 451 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a282172_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n a0 hlo
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a282172_R1_H2_R1_H1_R1_H2_R1
