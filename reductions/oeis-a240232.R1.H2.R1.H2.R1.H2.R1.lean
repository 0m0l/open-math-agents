import OMAReductions.R_oeis_a240232_R1_H2_R1_H2_R1
import Mathlib

/-
  Every p with 450 < p ≤ 600 satisfies the leftover claim of oeis-a240232.R1.H2.R1.H2.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (300 < p ≤ 450).
  The leftover is every p > 600.
-/

namespace OMA.R_oeis_a240232_R1_H2_R1_H2_R1_H2_R1

private theorem exists_451 (hp : Nat.Prime 451) (hm : 451 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (451 + a) ∧ Nat.Prime (451 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_452 (hp : Nat.Prime 452) (hm : 452 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (452 + a) ∧ Nat.Prime (452 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_453 (hp : Nat.Prime 453) (hm : 453 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (453 + a) ∧ Nat.Prime (453 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_454 (hp : Nat.Prime 454) (hm : 454 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (454 + a) ∧ Nat.Prime (454 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_455 (hp : Nat.Prime 455) (hm : 455 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (455 + a) ∧ Nat.Prime (455 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_456 (hp : Nat.Prime 456) (hm : 456 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (456 + a) ∧ Nat.Prime (456 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_457 (hp : Nat.Prime 457) (hm : 457 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (457 + a) ∧ Nat.Prime (457 + a ^ 2) :=
  absurd hm (by norm_num)
private theorem exists_458 (hp : Nat.Prime 458) (hm : 458 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (458 + a) ∧ Nat.Prime (458 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_459 (hp : Nat.Prime 459) (hm : 459 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (459 + a) ∧ Nat.Prime (459 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_460 (hp : Nat.Prime 460) (hm : 460 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (460 + a) ∧ Nat.Prime (460 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_461 (hp : Nat.Prime 461) (hm : 461 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (461 + a) ∧ Nat.Prime (461 + a ^ 2) :=
  absurd hm (by norm_num)
private theorem exists_462 (hp : Nat.Prime 462) (hm : 462 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (462 + a) ∧ Nat.Prime (462 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_463 (hp : Nat.Prime 463) (hm : 463 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (463 + a) ∧ Nat.Prime (463 + a ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 (hp : Nat.Prime 464) (hm : 464 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (464 + a) ∧ Nat.Prime (464 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_465 (hp : Nat.Prime 465) (hm : 465 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (465 + a) ∧ Nat.Prime (465 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_466 (hp : Nat.Prime 466) (hm : 466 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (466 + a) ∧ Nat.Prime (466 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_467 (hp : Nat.Prime 467) (hm : 467 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (467 + a) ∧ Nat.Prime (467 + a ^ 2) :=
  ⟨120, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 (hp : Nat.Prime 468) (hm : 468 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (468 + a) ∧ Nat.Prime (468 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_469 (hp : Nat.Prime 469) (hm : 469 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (469 + a) ∧ Nat.Prime (469 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_470 (hp : Nat.Prime 470) (hm : 470 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (470 + a) ∧ Nat.Prime (470 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_471 (hp : Nat.Prime 471) (hm : 471 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (471 + a) ∧ Nat.Prime (471 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_472 (hp : Nat.Prime 472) (hm : 472 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (472 + a) ∧ Nat.Prime (472 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_473 (hp : Nat.Prime 473) (hm : 473 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (473 + a) ∧ Nat.Prime (473 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_474 (hp : Nat.Prime 474) (hm : 474 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (474 + a) ∧ Nat.Prime (474 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_475 (hp : Nat.Prime 475) (hm : 475 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (475 + a) ∧ Nat.Prime (475 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_476 (hp : Nat.Prime 476) (hm : 476 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (476 + a) ∧ Nat.Prime (476 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_477 (hp : Nat.Prime 477) (hm : 477 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (477 + a) ∧ Nat.Prime (477 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_478 (hp : Nat.Prime 478) (hm : 478 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (478 + a) ∧ Nat.Prime (478 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_479 (hp : Nat.Prime 479) (hm : 479 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (479 + a) ∧ Nat.Prime (479 + a ^ 2) :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 (hp : Nat.Prime 480) (hm : 480 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (480 + a) ∧ Nat.Prime (480 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_481 (hp : Nat.Prime 481) (hm : 481 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (481 + a) ∧ Nat.Prime (481 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_482 (hp : Nat.Prime 482) (hm : 482 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (482 + a) ∧ Nat.Prime (482 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_483 (hp : Nat.Prime 483) (hm : 483 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (483 + a) ∧ Nat.Prime (483 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_484 (hp : Nat.Prime 484) (hm : 484 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (484 + a) ∧ Nat.Prime (484 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_485 (hp : Nat.Prime 485) (hm : 485 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (485 + a) ∧ Nat.Prime (485 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_486 (hp : Nat.Prime 486) (hm : 486 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (486 + a) ∧ Nat.Prime (486 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_487 (hp : Nat.Prime 487) (hm : 487 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (487 + a) ∧ Nat.Prime (487 + a ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 (hp : Nat.Prime 488) (hm : 488 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (488 + a) ∧ Nat.Prime (488 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_489 (hp : Nat.Prime 489) (hm : 489 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (489 + a) ∧ Nat.Prime (489 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_490 (hp : Nat.Prime 490) (hm : 490 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (490 + a) ∧ Nat.Prime (490 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_491 (hp : Nat.Prime 491) (hm : 491 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (491 + a) ∧ Nat.Prime (491 + a ^ 2) :=
  ⟨330, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 (hp : Nat.Prime 492) (hm : 492 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (492 + a) ∧ Nat.Prime (492 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_493 (hp : Nat.Prime 493) (hm : 493 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (493 + a) ∧ Nat.Prime (493 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_494 (hp : Nat.Prime 494) (hm : 494 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (494 + a) ∧ Nat.Prime (494 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_495 (hp : Nat.Prime 495) (hm : 495 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (495 + a) ∧ Nat.Prime (495 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_496 (hp : Nat.Prime 496) (hm : 496 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (496 + a) ∧ Nat.Prime (496 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_497 (hp : Nat.Prime 497) (hm : 497 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (497 + a) ∧ Nat.Prime (497 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_498 (hp : Nat.Prime 498) (hm : 498 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (498 + a) ∧ Nat.Prime (498 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_499 (hp : Nat.Prime 499) (hm : 499 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (499 + a) ∧ Nat.Prime (499 + a ^ 2) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 (hp : Nat.Prime 500) (hm : 500 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (500 + a) ∧ Nat.Prime (500 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_501 (hp : Nat.Prime 501) (hm : 501 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (501 + a) ∧ Nat.Prime (501 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_502 (hp : Nat.Prime 502) (hm : 502 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (502 + a) ∧ Nat.Prime (502 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_503 (hp : Nat.Prime 503) (hm : 503 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (503 + a) ∧ Nat.Prime (503 + a ^ 2) :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 (hp : Nat.Prime 504) (hm : 504 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (504 + a) ∧ Nat.Prime (504 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_505 (hp : Nat.Prime 505) (hm : 505 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (505 + a) ∧ Nat.Prime (505 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_506 (hp : Nat.Prime 506) (hm : 506 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (506 + a) ∧ Nat.Prime (506 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_507 (hp : Nat.Prime 507) (hm : 507 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (507 + a) ∧ Nat.Prime (507 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_508 (hp : Nat.Prime 508) (hm : 508 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (508 + a) ∧ Nat.Prime (508 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_509 (hp : Nat.Prime 509) (hm : 509 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (509 + a) ∧ Nat.Prime (509 + a ^ 2) :=
  absurd hm (by norm_num)
private theorem exists_510 (hp : Nat.Prime 510) (hm : 510 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (510 + a) ∧ Nat.Prime (510 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_511 (hp : Nat.Prime 511) (hm : 511 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (511 + a) ∧ Nat.Prime (511 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_512 (hp : Nat.Prime 512) (hm : 512 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (512 + a) ∧ Nat.Prime (512 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_513 (hp : Nat.Prime 513) (hm : 513 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (513 + a) ∧ Nat.Prime (513 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_514 (hp : Nat.Prime 514) (hm : 514 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (514 + a) ∧ Nat.Prime (514 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_515 (hp : Nat.Prime 515) (hm : 515 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (515 + a) ∧ Nat.Prime (515 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_516 (hp : Nat.Prime 516) (hm : 516 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (516 + a) ∧ Nat.Prime (516 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_517 (hp : Nat.Prime 517) (hm : 517 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (517 + a) ∧ Nat.Prime (517 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_518 (hp : Nat.Prime 518) (hm : 518 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (518 + a) ∧ Nat.Prime (518 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_519 (hp : Nat.Prime 519) (hm : 519 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (519 + a) ∧ Nat.Prime (519 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_520 (hp : Nat.Prime 520) (hm : 520 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (520 + a) ∧ Nat.Prime (520 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_521 (hp : Nat.Prime 521) (hm : 521 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (521 + a) ∧ Nat.Prime (521 + a ^ 2) :=
  absurd hm (by norm_num)
private theorem exists_522 (hp : Nat.Prime 522) (hm : 522 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (522 + a) ∧ Nat.Prime (522 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_523 (hp : Nat.Prime 523) (hm : 523 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (523 + a) ∧ Nat.Prime (523 + a ^ 2) :=
  ⟨76, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 (hp : Nat.Prime 524) (hm : 524 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (524 + a) ∧ Nat.Prime (524 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_525 (hp : Nat.Prime 525) (hm : 525 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (525 + a) ∧ Nat.Prime (525 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_526 (hp : Nat.Prime 526) (hm : 526 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (526 + a) ∧ Nat.Prime (526 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_527 (hp : Nat.Prime 527) (hm : 527 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (527 + a) ∧ Nat.Prime (527 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_528 (hp : Nat.Prime 528) (hm : 528 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (528 + a) ∧ Nat.Prime (528 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_529 (hp : Nat.Prime 529) (hm : 529 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (529 + a) ∧ Nat.Prime (529 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_530 (hp : Nat.Prime 530) (hm : 530 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (530 + a) ∧ Nat.Prime (530 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_531 (hp : Nat.Prime 531) (hm : 531 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (531 + a) ∧ Nat.Prime (531 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_532 (hp : Nat.Prime 532) (hm : 532 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (532 + a) ∧ Nat.Prime (532 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_533 (hp : Nat.Prime 533) (hm : 533 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (533 + a) ∧ Nat.Prime (533 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_534 (hp : Nat.Prime 534) (hm : 534 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (534 + a) ∧ Nat.Prime (534 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_535 (hp : Nat.Prime 535) (hm : 535 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (535 + a) ∧ Nat.Prime (535 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_536 (hp : Nat.Prime 536) (hm : 536 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (536 + a) ∧ Nat.Prime (536 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_537 (hp : Nat.Prime 537) (hm : 537 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (537 + a) ∧ Nat.Prime (537 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_538 (hp : Nat.Prime 538) (hm : 538 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (538 + a) ∧ Nat.Prime (538 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_539 (hp : Nat.Prime 539) (hm : 539 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (539 + a) ∧ Nat.Prime (539 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_540 (hp : Nat.Prime 540) (hm : 540 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (540 + a) ∧ Nat.Prime (540 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_541 (hp : Nat.Prime 541) (hm : 541 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (541 + a) ∧ Nat.Prime (541 + a ^ 2) :=
  absurd hm (by norm_num)
private theorem exists_542 (hp : Nat.Prime 542) (hm : 542 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (542 + a) ∧ Nat.Prime (542 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_543 (hp : Nat.Prime 543) (hm : 543 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (543 + a) ∧ Nat.Prime (543 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_544 (hp : Nat.Prime 544) (hm : 544 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (544 + a) ∧ Nat.Prime (544 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_545 (hp : Nat.Prime 545) (hm : 545 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (545 + a) ∧ Nat.Prime (545 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_546 (hp : Nat.Prime 546) (hm : 546 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (546 + a) ∧ Nat.Prime (546 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_547 (hp : Nat.Prime 547) (hm : 547 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (547 + a) ∧ Nat.Prime (547 + a ^ 2) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 (hp : Nat.Prime 548) (hm : 548 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (548 + a) ∧ Nat.Prime (548 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_549 (hp : Nat.Prime 549) (hm : 549 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (549 + a) ∧ Nat.Prime (549 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_550 (hp : Nat.Prime 550) (hm : 550 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (550 + a) ∧ Nat.Prime (550 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_551 (hp : Nat.Prime 551) (hm : 551 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (551 + a) ∧ Nat.Prime (551 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_552 (hp : Nat.Prime 552) (hm : 552 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (552 + a) ∧ Nat.Prime (552 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_553 (hp : Nat.Prime 553) (hm : 553 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (553 + a) ∧ Nat.Prime (553 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_554 (hp : Nat.Prime 554) (hm : 554 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (554 + a) ∧ Nat.Prime (554 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_555 (hp : Nat.Prime 555) (hm : 555 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (555 + a) ∧ Nat.Prime (555 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_556 (hp : Nat.Prime 556) (hm : 556 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (556 + a) ∧ Nat.Prime (556 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_557 (hp : Nat.Prime 557) (hm : 557 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (557 + a) ∧ Nat.Prime (557 + a ^ 2) :=
  absurd hm (by norm_num)
private theorem exists_558 (hp : Nat.Prime 558) (hm : 558 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (558 + a) ∧ Nat.Prime (558 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_559 (hp : Nat.Prime 559) (hm : 559 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (559 + a) ∧ Nat.Prime (559 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_560 (hp : Nat.Prime 560) (hm : 560 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (560 + a) ∧ Nat.Prime (560 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_561 (hp : Nat.Prime 561) (hm : 561 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (561 + a) ∧ Nat.Prime (561 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_562 (hp : Nat.Prime 562) (hm : 562 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (562 + a) ∧ Nat.Prime (562 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_563 (hp : Nat.Prime 563) (hm : 563 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (563 + a) ∧ Nat.Prime (563 + a ^ 2) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 (hp : Nat.Prime 564) (hm : 564 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (564 + a) ∧ Nat.Prime (564 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_565 (hp : Nat.Prime 565) (hm : 565 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (565 + a) ∧ Nat.Prime (565 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_566 (hp : Nat.Prime 566) (hm : 566 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (566 + a) ∧ Nat.Prime (566 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_567 (hp : Nat.Prime 567) (hm : 567 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (567 + a) ∧ Nat.Prime (567 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_568 (hp : Nat.Prime 568) (hm : 568 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (568 + a) ∧ Nat.Prime (568 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_569 (hp : Nat.Prime 569) (hm : 569 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (569 + a) ∧ Nat.Prime (569 + a ^ 2) :=
  absurd hm (by norm_num)
private theorem exists_570 (hp : Nat.Prime 570) (hm : 570 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (570 + a) ∧ Nat.Prime (570 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_571 (hp : Nat.Prime 571) (hm : 571 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (571 + a) ∧ Nat.Prime (571 + a ^ 2) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 (hp : Nat.Prime 572) (hm : 572 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (572 + a) ∧ Nat.Prime (572 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_573 (hp : Nat.Prime 573) (hm : 573 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (573 + a) ∧ Nat.Prime (573 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_574 (hp : Nat.Prime 574) (hm : 574 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (574 + a) ∧ Nat.Prime (574 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_575 (hp : Nat.Prime 575) (hm : 575 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (575 + a) ∧ Nat.Prime (575 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_576 (hp : Nat.Prime 576) (hm : 576 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (576 + a) ∧ Nat.Prime (576 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_577 (hp : Nat.Prime 577) (hm : 577 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (577 + a) ∧ Nat.Prime (577 + a ^ 2) :=
  absurd hm (by norm_num)
private theorem exists_578 (hp : Nat.Prime 578) (hm : 578 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (578 + a) ∧ Nat.Prime (578 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_579 (hp : Nat.Prime 579) (hm : 579 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (579 + a) ∧ Nat.Prime (579 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_580 (hp : Nat.Prime 580) (hm : 580 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (580 + a) ∧ Nat.Prime (580 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_581 (hp : Nat.Prime 581) (hm : 581 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (581 + a) ∧ Nat.Prime (581 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_582 (hp : Nat.Prime 582) (hm : 582 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (582 + a) ∧ Nat.Prime (582 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_583 (hp : Nat.Prime 583) (hm : 583 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (583 + a) ∧ Nat.Prime (583 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_584 (hp : Nat.Prime 584) (hm : 584 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (584 + a) ∧ Nat.Prime (584 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_585 (hp : Nat.Prime 585) (hm : 585 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (585 + a) ∧ Nat.Prime (585 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_586 (hp : Nat.Prime 586) (hm : 586 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (586 + a) ∧ Nat.Prime (586 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_587 (hp : Nat.Prime 587) (hm : 587 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (587 + a) ∧ Nat.Prime (587 + a ^ 2) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 (hp : Nat.Prime 588) (hm : 588 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (588 + a) ∧ Nat.Prime (588 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_589 (hp : Nat.Prime 589) (hm : 589 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (589 + a) ∧ Nat.Prime (589 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_590 (hp : Nat.Prime 590) (hm : 590 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (590 + a) ∧ Nat.Prime (590 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_591 (hp : Nat.Prime 591) (hm : 591 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (591 + a) ∧ Nat.Prime (591 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_592 (hp : Nat.Prime 592) (hm : 592 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (592 + a) ∧ Nat.Prime (592 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_593 (hp : Nat.Prime 593) (hm : 593 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (593 + a) ∧ Nat.Prime (593 + a ^ 2) :=
  absurd hm (by norm_num)
private theorem exists_594 (hp : Nat.Prime 594) (hm : 594 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (594 + a) ∧ Nat.Prime (594 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_595 (hp : Nat.Prime 595) (hm : 595 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (595 + a) ∧ Nat.Prime (595 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_596 (hp : Nat.Prime 596) (hm : 596 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (596 + a) ∧ Nat.Prime (596 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_597 (hp : Nat.Prime 597) (hm : 597 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (597 + a) ∧ Nat.Prime (597 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_598 (hp : Nat.Prime 598) (hm : 598 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (598 + a) ∧ Nat.Prime (598 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_599 (hp : Nat.Prime 599) (hm : 599 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (599 + a) ∧ Nat.Prime (599 + a ^ 2) :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 (hp : Nat.Prime 600) (hm : 600 % 4 = 3) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (600 + a) ∧ Nat.Prime (600 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_block_451_470 (p : ℕ) (hlo : 451 ≤ p) (hhi : p ≤ 470) (hp : Nat.Prime p) (hm : p % 4 = 3) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_451 hp hm
  · exact exists_452 hp hm
  · exact exists_453 hp hm
  · exact exists_454 hp hm
  · exact exists_455 hp hm
  · exact exists_456 hp hm
  · exact exists_457 hp hm
  · exact exists_458 hp hm
  · exact exists_459 hp hm
  · exact exists_460 hp hm
  · exact exists_461 hp hm
  · exact exists_462 hp hm
  · exact exists_463 hp hm
  · exact exists_464 hp hm
  · exact exists_465 hp hm
  · exact exists_466 hp hm
  · exact exists_467 hp hm
  · exact exists_468 hp hm
  · exact exists_469 hp hm
  · exact exists_470 hp hm
private theorem exists_block_471_490 (p : ℕ) (hlo : 471 ≤ p) (hhi : p ≤ 490) (hp : Nat.Prime p) (hm : p % 4 = 3) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_471 hp hm
  · exact exists_472 hp hm
  · exact exists_473 hp hm
  · exact exists_474 hp hm
  · exact exists_475 hp hm
  · exact exists_476 hp hm
  · exact exists_477 hp hm
  · exact exists_478 hp hm
  · exact exists_479 hp hm
  · exact exists_480 hp hm
  · exact exists_481 hp hm
  · exact exists_482 hp hm
  · exact exists_483 hp hm
  · exact exists_484 hp hm
  · exact exists_485 hp hm
  · exact exists_486 hp hm
  · exact exists_487 hp hm
  · exact exists_488 hp hm
  · exact exists_489 hp hm
  · exact exists_490 hp hm
private theorem exists_block_491_510 (p : ℕ) (hlo : 491 ≤ p) (hhi : p ≤ 510) (hp : Nat.Prime p) (hm : p % 4 = 3) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_491 hp hm
  · exact exists_492 hp hm
  · exact exists_493 hp hm
  · exact exists_494 hp hm
  · exact exists_495 hp hm
  · exact exists_496 hp hm
  · exact exists_497 hp hm
  · exact exists_498 hp hm
  · exact exists_499 hp hm
  · exact exists_500 hp hm
  · exact exists_501 hp hm
  · exact exists_502 hp hm
  · exact exists_503 hp hm
  · exact exists_504 hp hm
  · exact exists_505 hp hm
  · exact exists_506 hp hm
  · exact exists_507 hp hm
  · exact exists_508 hp hm
  · exact exists_509 hp hm
  · exact exists_510 hp hm
private theorem exists_block_511_530 (p : ℕ) (hlo : 511 ≤ p) (hhi : p ≤ 530) (hp : Nat.Prime p) (hm : p % 4 = 3) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_511 hp hm
  · exact exists_512 hp hm
  · exact exists_513 hp hm
  · exact exists_514 hp hm
  · exact exists_515 hp hm
  · exact exists_516 hp hm
  · exact exists_517 hp hm
  · exact exists_518 hp hm
  · exact exists_519 hp hm
  · exact exists_520 hp hm
  · exact exists_521 hp hm
  · exact exists_522 hp hm
  · exact exists_523 hp hm
  · exact exists_524 hp hm
  · exact exists_525 hp hm
  · exact exists_526 hp hm
  · exact exists_527 hp hm
  · exact exists_528 hp hm
  · exact exists_529 hp hm
  · exact exists_530 hp hm
private theorem exists_block_531_550 (p : ℕ) (hlo : 531 ≤ p) (hhi : p ≤ 550) (hp : Nat.Prime p) (hm : p % 4 = 3) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_531 hp hm
  · exact exists_532 hp hm
  · exact exists_533 hp hm
  · exact exists_534 hp hm
  · exact exists_535 hp hm
  · exact exists_536 hp hm
  · exact exists_537 hp hm
  · exact exists_538 hp hm
  · exact exists_539 hp hm
  · exact exists_540 hp hm
  · exact exists_541 hp hm
  · exact exists_542 hp hm
  · exact exists_543 hp hm
  · exact exists_544 hp hm
  · exact exists_545 hp hm
  · exact exists_546 hp hm
  · exact exists_547 hp hm
  · exact exists_548 hp hm
  · exact exists_549 hp hm
  · exact exists_550 hp hm
private theorem exists_block_551_570 (p : ℕ) (hlo : 551 ≤ p) (hhi : p ≤ 570) (hp : Nat.Prime p) (hm : p % 4 = 3) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_551 hp hm
  · exact exists_552 hp hm
  · exact exists_553 hp hm
  · exact exists_554 hp hm
  · exact exists_555 hp hm
  · exact exists_556 hp hm
  · exact exists_557 hp hm
  · exact exists_558 hp hm
  · exact exists_559 hp hm
  · exact exists_560 hp hm
  · exact exists_561 hp hm
  · exact exists_562 hp hm
  · exact exists_563 hp hm
  · exact exists_564 hp hm
  · exact exists_565 hp hm
  · exact exists_566 hp hm
  · exact exists_567 hp hm
  · exact exists_568 hp hm
  · exact exists_569 hp hm
  · exact exists_570 hp hm
private theorem exists_block_571_590 (p : ℕ) (hlo : 571 ≤ p) (hhi : p ≤ 590) (hp : Nat.Prime p) (hm : p % 4 = 3) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_571 hp hm
  · exact exists_572 hp hm
  · exact exists_573 hp hm
  · exact exists_574 hp hm
  · exact exists_575 hp hm
  · exact exists_576 hp hm
  · exact exists_577 hp hm
  · exact exists_578 hp hm
  · exact exists_579 hp hm
  · exact exists_580 hp hm
  · exact exists_581 hp hm
  · exact exists_582 hp hm
  · exact exists_583 hp hm
  · exact exists_584 hp hm
  · exact exists_585 hp hm
  · exact exists_586 hp hm
  · exact exists_587 hp hm
  · exact exists_588 hp hm
  · exact exists_589 hp hm
  · exact exists_590 hp hm
private theorem exists_block_591_600 (p : ℕ) (hlo : 591 ≤ p) (hhi : p ≤ 600) (hp : Nat.Prime p) (hm : p % 4 = 3) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_591 hp hm
  · exact exists_592 hp hm
  · exact exists_593 hp hm
  · exact exists_594 hp hm
  · exact exists_595 hp hm
  · exact exists_596 hp hm
  · exact exists_597 hp hm
  · exact exists_598 hp hm
  · exact exists_599 hp hm
  · exact exists_600 hp hm

private theorem exists_of_range (p : ℕ) (hn : 450 < p) (hN : p ≤ 600) (hp : Nat.Prime p) (hm : p % 4 = 3) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  rcases Nat.lt_or_ge p 471 with h471 | h471
  · exact exists_block_451_470 p (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h471) hp hm
  rcases Nat.lt_or_ge p 491 with h491 | h491
  · exact exists_block_471_490 p h471 (Nat.lt_succ_iff.mp h491) hp hm
  rcases Nat.lt_or_ge p 511 with h511 | h511
  · exact exists_block_491_510 p h491 (Nat.lt_succ_iff.mp h511) hp hm
  rcases Nat.lt_or_ge p 531 with h531 | h531
  · exact exists_block_511_530 p h511 (Nat.lt_succ_iff.mp h531) hp hm
  rcases Nat.lt_or_ge p 551 with h551 | h551
  · exact exists_block_531_550 p h531 (Nat.lt_succ_iff.mp h551) hp hm
  rcases Nat.lt_or_ge p 571 with h571 | h571
  · exact exists_block_551_570 p h551 (Nat.lt_succ_iff.mp h571) hp hm
  rcases Nat.lt_or_ge p 591 with h591 | h591
  · exact exists_block_571_590 p h571 (Nat.lt_succ_iff.mp h591) hp hm
  exact exists_block_591_600 p h591 hN hp hm

def H1 : Prop :=
  ∀ p : ℕ, 450 < p → p ≤ 600 → Nat.Prime p → p % 4 = 3 → ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2)

def H2 : Prop :=
  ∀ p : ℕ, 600 < p → Nat.Prime p → p % 4 = 3 → ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2)

theorem H1_holds : H1 := by
  intro p hn hN hp hm
  exact exists_of_range p hn hN hp hm

theorem main : H1 → H2 → OMA.R_oeis_a240232_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hl hp hm
  rcases Nat.lt_or_ge 600 p with h | h
  · exact h2 p h hp hm
  · exact h1 p hl h hp hm

end OMA.R_oeis_a240232_R1_H2_R1_H2_R1_H2_R1
