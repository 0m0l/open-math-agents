import OMAReductions.R_oeis_a078611_R2_H2_R1
import Mathlib

/-
  Every p with 451 ≤ p ≤ 600: if p is a prime ≡ 3 mod 4, some 0 < k < p has p - k and p + k prime.
  The leftover is every p > 600.
-/

namespace OMA.R_oeis_a078611_R2_H2_R1_H2_R1

private theorem exists_451 (hm : 451 % 4 = 3) (hp : Nat.Prime 451) : ∃ k : ℕ, 0 < k ∧ k < 451 ∧ (451 - k).Prime ∧ (451 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_452 (hm : 452 % 4 = 3) (hp : Nat.Prime 452) : ∃ k : ℕ, 0 < k ∧ k < 452 ∧ (452 - k).Prime ∧ (452 + k).Prime :=
  absurd hm (by decide)
private theorem exists_453 (hm : 453 % 4 = 3) (hp : Nat.Prime 453) : ∃ k : ℕ, 0 < k ∧ k < 453 ∧ (453 - k).Prime ∧ (453 + k).Prime :=
  absurd hm (by decide)
private theorem exists_454 (hm : 454 % 4 = 3) (hp : Nat.Prime 454) : ∃ k : ℕ, 0 < k ∧ k < 454 ∧ (454 - k).Prime ∧ (454 + k).Prime :=
  absurd hm (by decide)
private theorem exists_455 (hm : 455 % 4 = 3) (hp : Nat.Prime 455) : ∃ k : ℕ, 0 < k ∧ k < 455 ∧ (455 - k).Prime ∧ (455 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_456 (hm : 456 % 4 = 3) (hp : Nat.Prime 456) : ∃ k : ℕ, 0 < k ∧ k < 456 ∧ (456 - k).Prime ∧ (456 + k).Prime :=
  absurd hm (by decide)
private theorem exists_457 (hm : 457 % 4 = 3) (hp : Nat.Prime 457) : ∃ k : ℕ, 0 < k ∧ k < 457 ∧ (457 - k).Prime ∧ (457 + k).Prime :=
  absurd hm (by decide)
private theorem exists_458 (hm : 458 % 4 = 3) (hp : Nat.Prime 458) : ∃ k : ℕ, 0 < k ∧ k < 458 ∧ (458 - k).Prime ∧ (458 + k).Prime :=
  absurd hm (by decide)
private theorem exists_459 (hm : 459 % 4 = 3) (hp : Nat.Prime 459) : ∃ k : ℕ, 0 < k ∧ k < 459 ∧ (459 - k).Prime ∧ (459 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_460 (hm : 460 % 4 = 3) (hp : Nat.Prime 460) : ∃ k : ℕ, 0 < k ∧ k < 460 ∧ (460 - k).Prime ∧ (460 + k).Prime :=
  absurd hm (by decide)
private theorem exists_461 (hm : 461 % 4 = 3) (hp : Nat.Prime 461) : ∃ k : ℕ, 0 < k ∧ k < 461 ∧ (461 - k).Prime ∧ (461 + k).Prime :=
  absurd hm (by decide)
private theorem exists_462 (hm : 462 % 4 = 3) (hp : Nat.Prime 462) : ∃ k : ℕ, 0 < k ∧ k < 462 ∧ (462 - k).Prime ∧ (462 + k).Prime :=
  absurd hm (by decide)
private theorem exists_463 (hm : 463 % 4 = 3) (hp : Nat.Prime 463) : ∃ k : ℕ, 0 < k ∧ k < 463 ∧ (463 - k).Prime ∧ (463 + k).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 (hm : 464 % 4 = 3) (hp : Nat.Prime 464) : ∃ k : ℕ, 0 < k ∧ k < 464 ∧ (464 - k).Prime ∧ (464 + k).Prime :=
  absurd hm (by decide)
private theorem exists_465 (hm : 465 % 4 = 3) (hp : Nat.Prime 465) : ∃ k : ℕ, 0 < k ∧ k < 465 ∧ (465 - k).Prime ∧ (465 + k).Prime :=
  absurd hm (by decide)
private theorem exists_466 (hm : 466 % 4 = 3) (hp : Nat.Prime 466) : ∃ k : ℕ, 0 < k ∧ k < 466 ∧ (466 - k).Prime ∧ (466 + k).Prime :=
  absurd hm (by decide)
private theorem exists_467 (hm : 467 % 4 = 3) (hp : Nat.Prime 467) : ∃ k : ℕ, 0 < k ∧ k < 467 ∧ (467 - k).Prime ∧ (467 + k).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 (hm : 468 % 4 = 3) (hp : Nat.Prime 468) : ∃ k : ℕ, 0 < k ∧ k < 468 ∧ (468 - k).Prime ∧ (468 + k).Prime :=
  absurd hm (by decide)
private theorem exists_469 (hm : 469 % 4 = 3) (hp : Nat.Prime 469) : ∃ k : ℕ, 0 < k ∧ k < 469 ∧ (469 - k).Prime ∧ (469 + k).Prime :=
  absurd hm (by decide)
private theorem exists_470 (hm : 470 % 4 = 3) (hp : Nat.Prime 470) : ∃ k : ℕ, 0 < k ∧ k < 470 ∧ (470 - k).Prime ∧ (470 + k).Prime :=
  absurd hm (by decide)
private theorem exists_471 (hm : 471 % 4 = 3) (hp : Nat.Prime 471) : ∃ k : ℕ, 0 < k ∧ k < 471 ∧ (471 - k).Prime ∧ (471 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_472 (hm : 472 % 4 = 3) (hp : Nat.Prime 472) : ∃ k : ℕ, 0 < k ∧ k < 472 ∧ (472 - k).Prime ∧ (472 + k).Prime :=
  absurd hm (by decide)
private theorem exists_473 (hm : 473 % 4 = 3) (hp : Nat.Prime 473) : ∃ k : ℕ, 0 < k ∧ k < 473 ∧ (473 - k).Prime ∧ (473 + k).Prime :=
  absurd hm (by decide)
private theorem exists_474 (hm : 474 % 4 = 3) (hp : Nat.Prime 474) : ∃ k : ℕ, 0 < k ∧ k < 474 ∧ (474 - k).Prime ∧ (474 + k).Prime :=
  absurd hm (by decide)
private theorem exists_475 (hm : 475 % 4 = 3) (hp : Nat.Prime 475) : ∃ k : ℕ, 0 < k ∧ k < 475 ∧ (475 - k).Prime ∧ (475 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_476 (hm : 476 % 4 = 3) (hp : Nat.Prime 476) : ∃ k : ℕ, 0 < k ∧ k < 476 ∧ (476 - k).Prime ∧ (476 + k).Prime :=
  absurd hm (by decide)
private theorem exists_477 (hm : 477 % 4 = 3) (hp : Nat.Prime 477) : ∃ k : ℕ, 0 < k ∧ k < 477 ∧ (477 - k).Prime ∧ (477 + k).Prime :=
  absurd hm (by decide)
private theorem exists_478 (hm : 478 % 4 = 3) (hp : Nat.Prime 478) : ∃ k : ℕ, 0 < k ∧ k < 478 ∧ (478 - k).Prime ∧ (478 + k).Prime :=
  absurd hm (by decide)
private theorem exists_479 (hm : 479 % 4 = 3) (hp : Nat.Prime 479) : ∃ k : ℕ, 0 < k ∧ k < 479 ∧ (479 - k).Prime ∧ (479 + k).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 (hm : 480 % 4 = 3) (hp : Nat.Prime 480) : ∃ k : ℕ, 0 < k ∧ k < 480 ∧ (480 - k).Prime ∧ (480 + k).Prime :=
  absurd hm (by decide)
private theorem exists_481 (hm : 481 % 4 = 3) (hp : Nat.Prime 481) : ∃ k : ℕ, 0 < k ∧ k < 481 ∧ (481 - k).Prime ∧ (481 + k).Prime :=
  absurd hm (by decide)
private theorem exists_482 (hm : 482 % 4 = 3) (hp : Nat.Prime 482) : ∃ k : ℕ, 0 < k ∧ k < 482 ∧ (482 - k).Prime ∧ (482 + k).Prime :=
  absurd hm (by decide)
private theorem exists_483 (hm : 483 % 4 = 3) (hp : Nat.Prime 483) : ∃ k : ℕ, 0 < k ∧ k < 483 ∧ (483 - k).Prime ∧ (483 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_484 (hm : 484 % 4 = 3) (hp : Nat.Prime 484) : ∃ k : ℕ, 0 < k ∧ k < 484 ∧ (484 - k).Prime ∧ (484 + k).Prime :=
  absurd hm (by decide)
private theorem exists_485 (hm : 485 % 4 = 3) (hp : Nat.Prime 485) : ∃ k : ℕ, 0 < k ∧ k < 485 ∧ (485 - k).Prime ∧ (485 + k).Prime :=
  absurd hm (by decide)
private theorem exists_486 (hm : 486 % 4 = 3) (hp : Nat.Prime 486) : ∃ k : ℕ, 0 < k ∧ k < 486 ∧ (486 - k).Prime ∧ (486 + k).Prime :=
  absurd hm (by decide)
private theorem exists_487 (hm : 487 % 4 = 3) (hp : Nat.Prime 487) : ∃ k : ℕ, 0 < k ∧ k < 487 ∧ (487 - k).Prime ∧ (487 + k).Prime :=
  ⟨54, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 (hm : 488 % 4 = 3) (hp : Nat.Prime 488) : ∃ k : ℕ, 0 < k ∧ k < 488 ∧ (488 - k).Prime ∧ (488 + k).Prime :=
  absurd hm (by decide)
private theorem exists_489 (hm : 489 % 4 = 3) (hp : Nat.Prime 489) : ∃ k : ℕ, 0 < k ∧ k < 489 ∧ (489 - k).Prime ∧ (489 + k).Prime :=
  absurd hm (by decide)
private theorem exists_490 (hm : 490 % 4 = 3) (hp : Nat.Prime 490) : ∃ k : ℕ, 0 < k ∧ k < 490 ∧ (490 - k).Prime ∧ (490 + k).Prime :=
  absurd hm (by decide)
private theorem exists_491 (hm : 491 % 4 = 3) (hp : Nat.Prime 491) : ∃ k : ℕ, 0 < k ∧ k < 491 ∧ (491 - k).Prime ∧ (491 + k).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 (hm : 492 % 4 = 3) (hp : Nat.Prime 492) : ∃ k : ℕ, 0 < k ∧ k < 492 ∧ (492 - k).Prime ∧ (492 + k).Prime :=
  absurd hm (by decide)
private theorem exists_493 (hm : 493 % 4 = 3) (hp : Nat.Prime 493) : ∃ k : ℕ, 0 < k ∧ k < 493 ∧ (493 - k).Prime ∧ (493 + k).Prime :=
  absurd hm (by decide)
private theorem exists_494 (hm : 494 % 4 = 3) (hp : Nat.Prime 494) : ∃ k : ℕ, 0 < k ∧ k < 494 ∧ (494 - k).Prime ∧ (494 + k).Prime :=
  absurd hm (by decide)
private theorem exists_495 (hm : 495 % 4 = 3) (hp : Nat.Prime 495) : ∃ k : ℕ, 0 < k ∧ k < 495 ∧ (495 - k).Prime ∧ (495 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_496 (hm : 496 % 4 = 3) (hp : Nat.Prime 496) : ∃ k : ℕ, 0 < k ∧ k < 496 ∧ (496 - k).Prime ∧ (496 + k).Prime :=
  absurd hm (by decide)
private theorem exists_497 (hm : 497 % 4 = 3) (hp : Nat.Prime 497) : ∃ k : ℕ, 0 < k ∧ k < 497 ∧ (497 - k).Prime ∧ (497 + k).Prime :=
  absurd hm (by decide)
private theorem exists_498 (hm : 498 % 4 = 3) (hp : Nat.Prime 498) : ∃ k : ℕ, 0 < k ∧ k < 498 ∧ (498 - k).Prime ∧ (498 + k).Prime :=
  absurd hm (by decide)
private theorem exists_499 (hm : 499 % 4 = 3) (hp : Nat.Prime 499) : ∃ k : ℕ, 0 < k ∧ k < 499 ∧ (499 - k).Prime ∧ (499 + k).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 (hm : 500 % 4 = 3) (hp : Nat.Prime 500) : ∃ k : ℕ, 0 < k ∧ k < 500 ∧ (500 - k).Prime ∧ (500 + k).Prime :=
  absurd hm (by decide)
private theorem exists_501 (hm : 501 % 4 = 3) (hp : Nat.Prime 501) : ∃ k : ℕ, 0 < k ∧ k < 501 ∧ (501 - k).Prime ∧ (501 + k).Prime :=
  absurd hm (by decide)
private theorem exists_502 (hm : 502 % 4 = 3) (hp : Nat.Prime 502) : ∃ k : ℕ, 0 < k ∧ k < 502 ∧ (502 - k).Prime ∧ (502 + k).Prime :=
  absurd hm (by decide)
private theorem exists_503 (hm : 503 % 4 = 3) (hp : Nat.Prime 503) : ∃ k : ℕ, 0 < k ∧ k < 503 ∧ (503 - k).Prime ∧ (503 + k).Prime :=
  ⟨54, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_504 (hm : 504 % 4 = 3) (hp : Nat.Prime 504) : ∃ k : ℕ, 0 < k ∧ k < 504 ∧ (504 - k).Prime ∧ (504 + k).Prime :=
  absurd hm (by decide)
private theorem exists_505 (hm : 505 % 4 = 3) (hp : Nat.Prime 505) : ∃ k : ℕ, 0 < k ∧ k < 505 ∧ (505 - k).Prime ∧ (505 + k).Prime :=
  absurd hm (by decide)
private theorem exists_506 (hm : 506 % 4 = 3) (hp : Nat.Prime 506) : ∃ k : ℕ, 0 < k ∧ k < 506 ∧ (506 - k).Prime ∧ (506 + k).Prime :=
  absurd hm (by decide)
private theorem exists_507 (hm : 507 % 4 = 3) (hp : Nat.Prime 507) : ∃ k : ℕ, 0 < k ∧ k < 507 ∧ (507 - k).Prime ∧ (507 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_508 (hm : 508 % 4 = 3) (hp : Nat.Prime 508) : ∃ k : ℕ, 0 < k ∧ k < 508 ∧ (508 - k).Prime ∧ (508 + k).Prime :=
  absurd hm (by decide)
private theorem exists_509 (hm : 509 % 4 = 3) (hp : Nat.Prime 509) : ∃ k : ℕ, 0 < k ∧ k < 509 ∧ (509 - k).Prime ∧ (509 + k).Prime :=
  absurd hm (by decide)
private theorem exists_510 (hm : 510 % 4 = 3) (hp : Nat.Prime 510) : ∃ k : ℕ, 0 < k ∧ k < 510 ∧ (510 - k).Prime ∧ (510 + k).Prime :=
  absurd hm (by decide)
private theorem exists_511 (hm : 511 % 4 = 3) (hp : Nat.Prime 511) : ∃ k : ℕ, 0 < k ∧ k < 511 ∧ (511 - k).Prime ∧ (511 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_512 (hm : 512 % 4 = 3) (hp : Nat.Prime 512) : ∃ k : ℕ, 0 < k ∧ k < 512 ∧ (512 - k).Prime ∧ (512 + k).Prime :=
  absurd hm (by decide)
private theorem exists_513 (hm : 513 % 4 = 3) (hp : Nat.Prime 513) : ∃ k : ℕ, 0 < k ∧ k < 513 ∧ (513 - k).Prime ∧ (513 + k).Prime :=
  absurd hm (by decide)
private theorem exists_514 (hm : 514 % 4 = 3) (hp : Nat.Prime 514) : ∃ k : ℕ, 0 < k ∧ k < 514 ∧ (514 - k).Prime ∧ (514 + k).Prime :=
  absurd hm (by decide)
private theorem exists_515 (hm : 515 % 4 = 3) (hp : Nat.Prime 515) : ∃ k : ℕ, 0 < k ∧ k < 515 ∧ (515 - k).Prime ∧ (515 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_516 (hm : 516 % 4 = 3) (hp : Nat.Prime 516) : ∃ k : ℕ, 0 < k ∧ k < 516 ∧ (516 - k).Prime ∧ (516 + k).Prime :=
  absurd hm (by decide)
private theorem exists_517 (hm : 517 % 4 = 3) (hp : Nat.Prime 517) : ∃ k : ℕ, 0 < k ∧ k < 517 ∧ (517 - k).Prime ∧ (517 + k).Prime :=
  absurd hm (by decide)
private theorem exists_518 (hm : 518 % 4 = 3) (hp : Nat.Prime 518) : ∃ k : ℕ, 0 < k ∧ k < 518 ∧ (518 - k).Prime ∧ (518 + k).Prime :=
  absurd hm (by decide)
private theorem exists_519 (hm : 519 % 4 = 3) (hp : Nat.Prime 519) : ∃ k : ℕ, 0 < k ∧ k < 519 ∧ (519 - k).Prime ∧ (519 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_520 (hm : 520 % 4 = 3) (hp : Nat.Prime 520) : ∃ k : ℕ, 0 < k ∧ k < 520 ∧ (520 - k).Prime ∧ (520 + k).Prime :=
  absurd hm (by decide)
private theorem exists_521 (hm : 521 % 4 = 3) (hp : Nat.Prime 521) : ∃ k : ℕ, 0 < k ∧ k < 521 ∧ (521 - k).Prime ∧ (521 + k).Prime :=
  absurd hm (by decide)
private theorem exists_522 (hm : 522 % 4 = 3) (hp : Nat.Prime 522) : ∃ k : ℕ, 0 < k ∧ k < 522 ∧ (522 - k).Prime ∧ (522 + k).Prime :=
  absurd hm (by decide)
private theorem exists_523 (hm : 523 % 4 = 3) (hp : Nat.Prime 523) : ∃ k : ℕ, 0 < k ∧ k < 523 ∧ (523 - k).Prime ∧ (523 + k).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_524 (hm : 524 % 4 = 3) (hp : Nat.Prime 524) : ∃ k : ℕ, 0 < k ∧ k < 524 ∧ (524 - k).Prime ∧ (524 + k).Prime :=
  absurd hm (by decide)
private theorem exists_525 (hm : 525 % 4 = 3) (hp : Nat.Prime 525) : ∃ k : ℕ, 0 < k ∧ k < 525 ∧ (525 - k).Prime ∧ (525 + k).Prime :=
  absurd hm (by decide)
private theorem exists_526 (hm : 526 % 4 = 3) (hp : Nat.Prime 526) : ∃ k : ℕ, 0 < k ∧ k < 526 ∧ (526 - k).Prime ∧ (526 + k).Prime :=
  absurd hm (by decide)
private theorem exists_527 (hm : 527 % 4 = 3) (hp : Nat.Prime 527) : ∃ k : ℕ, 0 < k ∧ k < 527 ∧ (527 - k).Prime ∧ (527 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_528 (hm : 528 % 4 = 3) (hp : Nat.Prime 528) : ∃ k : ℕ, 0 < k ∧ k < 528 ∧ (528 - k).Prime ∧ (528 + k).Prime :=
  absurd hm (by decide)
private theorem exists_529 (hm : 529 % 4 = 3) (hp : Nat.Prime 529) : ∃ k : ℕ, 0 < k ∧ k < 529 ∧ (529 - k).Prime ∧ (529 + k).Prime :=
  absurd hm (by decide)
private theorem exists_530 (hm : 530 % 4 = 3) (hp : Nat.Prime 530) : ∃ k : ℕ, 0 < k ∧ k < 530 ∧ (530 - k).Prime ∧ (530 + k).Prime :=
  absurd hm (by decide)
private theorem exists_531 (hm : 531 % 4 = 3) (hp : Nat.Prime 531) : ∃ k : ℕ, 0 < k ∧ k < 531 ∧ (531 - k).Prime ∧ (531 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_532 (hm : 532 % 4 = 3) (hp : Nat.Prime 532) : ∃ k : ℕ, 0 < k ∧ k < 532 ∧ (532 - k).Prime ∧ (532 + k).Prime :=
  absurd hm (by decide)
private theorem exists_533 (hm : 533 % 4 = 3) (hp : Nat.Prime 533) : ∃ k : ℕ, 0 < k ∧ k < 533 ∧ (533 - k).Prime ∧ (533 + k).Prime :=
  absurd hm (by decide)
private theorem exists_534 (hm : 534 % 4 = 3) (hp : Nat.Prime 534) : ∃ k : ℕ, 0 < k ∧ k < 534 ∧ (534 - k).Prime ∧ (534 + k).Prime :=
  absurd hm (by decide)
private theorem exists_535 (hm : 535 % 4 = 3) (hp : Nat.Prime 535) : ∃ k : ℕ, 0 < k ∧ k < 535 ∧ (535 - k).Prime ∧ (535 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_536 (hm : 536 % 4 = 3) (hp : Nat.Prime 536) : ∃ k : ℕ, 0 < k ∧ k < 536 ∧ (536 - k).Prime ∧ (536 + k).Prime :=
  absurd hm (by decide)
private theorem exists_537 (hm : 537 % 4 = 3) (hp : Nat.Prime 537) : ∃ k : ℕ, 0 < k ∧ k < 537 ∧ (537 - k).Prime ∧ (537 + k).Prime :=
  absurd hm (by decide)
private theorem exists_538 (hm : 538 % 4 = 3) (hp : Nat.Prime 538) : ∃ k : ℕ, 0 < k ∧ k < 538 ∧ (538 - k).Prime ∧ (538 + k).Prime :=
  absurd hm (by decide)
private theorem exists_539 (hm : 539 % 4 = 3) (hp : Nat.Prime 539) : ∃ k : ℕ, 0 < k ∧ k < 539 ∧ (539 - k).Prime ∧ (539 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_540 (hm : 540 % 4 = 3) (hp : Nat.Prime 540) : ∃ k : ℕ, 0 < k ∧ k < 540 ∧ (540 - k).Prime ∧ (540 + k).Prime :=
  absurd hm (by decide)
private theorem exists_541 (hm : 541 % 4 = 3) (hp : Nat.Prime 541) : ∃ k : ℕ, 0 < k ∧ k < 541 ∧ (541 - k).Prime ∧ (541 + k).Prime :=
  absurd hm (by decide)
private theorem exists_542 (hm : 542 % 4 = 3) (hp : Nat.Prime 542) : ∃ k : ℕ, 0 < k ∧ k < 542 ∧ (542 - k).Prime ∧ (542 + k).Prime :=
  absurd hm (by decide)
private theorem exists_543 (hm : 543 % 4 = 3) (hp : Nat.Prime 543) : ∃ k : ℕ, 0 < k ∧ k < 543 ∧ (543 - k).Prime ∧ (543 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_544 (hm : 544 % 4 = 3) (hp : Nat.Prime 544) : ∃ k : ℕ, 0 < k ∧ k < 544 ∧ (544 - k).Prime ∧ (544 + k).Prime :=
  absurd hm (by decide)
private theorem exists_545 (hm : 545 % 4 = 3) (hp : Nat.Prime 545) : ∃ k : ℕ, 0 < k ∧ k < 545 ∧ (545 - k).Prime ∧ (545 + k).Prime :=
  absurd hm (by decide)
private theorem exists_546 (hm : 546 % 4 = 3) (hp : Nat.Prime 546) : ∃ k : ℕ, 0 < k ∧ k < 546 ∧ (546 - k).Prime ∧ (546 + k).Prime :=
  absurd hm (by decide)
private theorem exists_547 (hm : 547 % 4 = 3) (hp : Nat.Prime 547) : ∃ k : ℕ, 0 < k ∧ k < 547 ∧ (547 - k).Prime ∧ (547 + k).Prime :=
  ⟨24, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_548 (hm : 548 % 4 = 3) (hp : Nat.Prime 548) : ∃ k : ℕ, 0 < k ∧ k < 548 ∧ (548 - k).Prime ∧ (548 + k).Prime :=
  absurd hm (by decide)
private theorem exists_549 (hm : 549 % 4 = 3) (hp : Nat.Prime 549) : ∃ k : ℕ, 0 < k ∧ k < 549 ∧ (549 - k).Prime ∧ (549 + k).Prime :=
  absurd hm (by decide)
private theorem exists_550 (hm : 550 % 4 = 3) (hp : Nat.Prime 550) : ∃ k : ℕ, 0 < k ∧ k < 550 ∧ (550 - k).Prime ∧ (550 + k).Prime :=
  absurd hm (by decide)
private theorem exists_551 (hm : 551 % 4 = 3) (hp : Nat.Prime 551) : ∃ k : ℕ, 0 < k ∧ k < 551 ∧ (551 - k).Prime ∧ (551 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_552 (hm : 552 % 4 = 3) (hp : Nat.Prime 552) : ∃ k : ℕ, 0 < k ∧ k < 552 ∧ (552 - k).Prime ∧ (552 + k).Prime :=
  absurd hm (by decide)
private theorem exists_553 (hm : 553 % 4 = 3) (hp : Nat.Prime 553) : ∃ k : ℕ, 0 < k ∧ k < 553 ∧ (553 - k).Prime ∧ (553 + k).Prime :=
  absurd hm (by decide)
private theorem exists_554 (hm : 554 % 4 = 3) (hp : Nat.Prime 554) : ∃ k : ℕ, 0 < k ∧ k < 554 ∧ (554 - k).Prime ∧ (554 + k).Prime :=
  absurd hm (by decide)
private theorem exists_555 (hm : 555 % 4 = 3) (hp : Nat.Prime 555) : ∃ k : ℕ, 0 < k ∧ k < 555 ∧ (555 - k).Prime ∧ (555 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_556 (hm : 556 % 4 = 3) (hp : Nat.Prime 556) : ∃ k : ℕ, 0 < k ∧ k < 556 ∧ (556 - k).Prime ∧ (556 + k).Prime :=
  absurd hm (by decide)
private theorem exists_557 (hm : 557 % 4 = 3) (hp : Nat.Prime 557) : ∃ k : ℕ, 0 < k ∧ k < 557 ∧ (557 - k).Prime ∧ (557 + k).Prime :=
  absurd hm (by decide)
private theorem exists_558 (hm : 558 % 4 = 3) (hp : Nat.Prime 558) : ∃ k : ℕ, 0 < k ∧ k < 558 ∧ (558 - k).Prime ∧ (558 + k).Prime :=
  absurd hm (by decide)
private theorem exists_559 (hm : 559 % 4 = 3) (hp : Nat.Prime 559) : ∃ k : ℕ, 0 < k ∧ k < 559 ∧ (559 - k).Prime ∧ (559 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_560 (hm : 560 % 4 = 3) (hp : Nat.Prime 560) : ∃ k : ℕ, 0 < k ∧ k < 560 ∧ (560 - k).Prime ∧ (560 + k).Prime :=
  absurd hm (by decide)
private theorem exists_561 (hm : 561 % 4 = 3) (hp : Nat.Prime 561) : ∃ k : ℕ, 0 < k ∧ k < 561 ∧ (561 - k).Prime ∧ (561 + k).Prime :=
  absurd hm (by decide)
private theorem exists_562 (hm : 562 % 4 = 3) (hp : Nat.Prime 562) : ∃ k : ℕ, 0 < k ∧ k < 562 ∧ (562 - k).Prime ∧ (562 + k).Prime :=
  absurd hm (by decide)
private theorem exists_563 (hm : 563 % 4 = 3) (hp : Nat.Prime 563) : ∃ k : ℕ, 0 < k ∧ k < 563 ∧ (563 - k).Prime ∧ (563 + k).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_564 (hm : 564 % 4 = 3) (hp : Nat.Prime 564) : ∃ k : ℕ, 0 < k ∧ k < 564 ∧ (564 - k).Prime ∧ (564 + k).Prime :=
  absurd hm (by decide)
private theorem exists_565 (hm : 565 % 4 = 3) (hp : Nat.Prime 565) : ∃ k : ℕ, 0 < k ∧ k < 565 ∧ (565 - k).Prime ∧ (565 + k).Prime :=
  absurd hm (by decide)
private theorem exists_566 (hm : 566 % 4 = 3) (hp : Nat.Prime 566) : ∃ k : ℕ, 0 < k ∧ k < 566 ∧ (566 - k).Prime ∧ (566 + k).Prime :=
  absurd hm (by decide)
private theorem exists_567 (hm : 567 % 4 = 3) (hp : Nat.Prime 567) : ∃ k : ℕ, 0 < k ∧ k < 567 ∧ (567 - k).Prime ∧ (567 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_568 (hm : 568 % 4 = 3) (hp : Nat.Prime 568) : ∃ k : ℕ, 0 < k ∧ k < 568 ∧ (568 - k).Prime ∧ (568 + k).Prime :=
  absurd hm (by decide)
private theorem exists_569 (hm : 569 % 4 = 3) (hp : Nat.Prime 569) : ∃ k : ℕ, 0 < k ∧ k < 569 ∧ (569 - k).Prime ∧ (569 + k).Prime :=
  absurd hm (by decide)
private theorem exists_570 (hm : 570 % 4 = 3) (hp : Nat.Prime 570) : ∃ k : ℕ, 0 < k ∧ k < 570 ∧ (570 - k).Prime ∧ (570 + k).Prime :=
  absurd hm (by decide)
private theorem exists_571 (hm : 571 % 4 = 3) (hp : Nat.Prime 571) : ∃ k : ℕ, 0 < k ∧ k < 571 ∧ (571 - k).Prime ∧ (571 + k).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 (hm : 572 % 4 = 3) (hp : Nat.Prime 572) : ∃ k : ℕ, 0 < k ∧ k < 572 ∧ (572 - k).Prime ∧ (572 + k).Prime :=
  absurd hm (by decide)
private theorem exists_573 (hm : 573 % 4 = 3) (hp : Nat.Prime 573) : ∃ k : ℕ, 0 < k ∧ k < 573 ∧ (573 - k).Prime ∧ (573 + k).Prime :=
  absurd hm (by decide)
private theorem exists_574 (hm : 574 % 4 = 3) (hp : Nat.Prime 574) : ∃ k : ℕ, 0 < k ∧ k < 574 ∧ (574 - k).Prime ∧ (574 + k).Prime :=
  absurd hm (by decide)
private theorem exists_575 (hm : 575 % 4 = 3) (hp : Nat.Prime 575) : ∃ k : ℕ, 0 < k ∧ k < 575 ∧ (575 - k).Prime ∧ (575 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_576 (hm : 576 % 4 = 3) (hp : Nat.Prime 576) : ∃ k : ℕ, 0 < k ∧ k < 576 ∧ (576 - k).Prime ∧ (576 + k).Prime :=
  absurd hm (by decide)
private theorem exists_577 (hm : 577 % 4 = 3) (hp : Nat.Prime 577) : ∃ k : ℕ, 0 < k ∧ k < 577 ∧ (577 - k).Prime ∧ (577 + k).Prime :=
  absurd hm (by decide)
private theorem exists_578 (hm : 578 % 4 = 3) (hp : Nat.Prime 578) : ∃ k : ℕ, 0 < k ∧ k < 578 ∧ (578 - k).Prime ∧ (578 + k).Prime :=
  absurd hm (by decide)
private theorem exists_579 (hm : 579 % 4 = 3) (hp : Nat.Prime 579) : ∃ k : ℕ, 0 < k ∧ k < 579 ∧ (579 - k).Prime ∧ (579 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_580 (hm : 580 % 4 = 3) (hp : Nat.Prime 580) : ∃ k : ℕ, 0 < k ∧ k < 580 ∧ (580 - k).Prime ∧ (580 + k).Prime :=
  absurd hm (by decide)
private theorem exists_581 (hm : 581 % 4 = 3) (hp : Nat.Prime 581) : ∃ k : ℕ, 0 < k ∧ k < 581 ∧ (581 - k).Prime ∧ (581 + k).Prime :=
  absurd hm (by decide)
private theorem exists_582 (hm : 582 % 4 = 3) (hp : Nat.Prime 582) : ∃ k : ℕ, 0 < k ∧ k < 582 ∧ (582 - k).Prime ∧ (582 + k).Prime :=
  absurd hm (by decide)
private theorem exists_583 (hm : 583 % 4 = 3) (hp : Nat.Prime 583) : ∃ k : ℕ, 0 < k ∧ k < 583 ∧ (583 - k).Prime ∧ (583 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_584 (hm : 584 % 4 = 3) (hp : Nat.Prime 584) : ∃ k : ℕ, 0 < k ∧ k < 584 ∧ (584 - k).Prime ∧ (584 + k).Prime :=
  absurd hm (by decide)
private theorem exists_585 (hm : 585 % 4 = 3) (hp : Nat.Prime 585) : ∃ k : ℕ, 0 < k ∧ k < 585 ∧ (585 - k).Prime ∧ (585 + k).Prime :=
  absurd hm (by decide)
private theorem exists_586 (hm : 586 % 4 = 3) (hp : Nat.Prime 586) : ∃ k : ℕ, 0 < k ∧ k < 586 ∧ (586 - k).Prime ∧ (586 + k).Prime :=
  absurd hm (by decide)
private theorem exists_587 (hm : 587 % 4 = 3) (hp : Nat.Prime 587) : ∃ k : ℕ, 0 < k ∧ k < 587 ∧ (587 - k).Prime ∧ (587 + k).Prime :=
  ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 (hm : 588 % 4 = 3) (hp : Nat.Prime 588) : ∃ k : ℕ, 0 < k ∧ k < 588 ∧ (588 - k).Prime ∧ (588 + k).Prime :=
  absurd hm (by decide)
private theorem exists_589 (hm : 589 % 4 = 3) (hp : Nat.Prime 589) : ∃ k : ℕ, 0 < k ∧ k < 589 ∧ (589 - k).Prime ∧ (589 + k).Prime :=
  absurd hm (by decide)
private theorem exists_590 (hm : 590 % 4 = 3) (hp : Nat.Prime 590) : ∃ k : ℕ, 0 < k ∧ k < 590 ∧ (590 - k).Prime ∧ (590 + k).Prime :=
  absurd hm (by decide)
private theorem exists_591 (hm : 591 % 4 = 3) (hp : Nat.Prime 591) : ∃ k : ℕ, 0 < k ∧ k < 591 ∧ (591 - k).Prime ∧ (591 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_592 (hm : 592 % 4 = 3) (hp : Nat.Prime 592) : ∃ k : ℕ, 0 < k ∧ k < 592 ∧ (592 - k).Prime ∧ (592 + k).Prime :=
  absurd hm (by decide)
private theorem exists_593 (hm : 593 % 4 = 3) (hp : Nat.Prime 593) : ∃ k : ℕ, 0 < k ∧ k < 593 ∧ (593 - k).Prime ∧ (593 + k).Prime :=
  absurd hm (by decide)
private theorem exists_594 (hm : 594 % 4 = 3) (hp : Nat.Prime 594) : ∃ k : ℕ, 0 < k ∧ k < 594 ∧ (594 - k).Prime ∧ (594 + k).Prime :=
  absurd hm (by decide)
private theorem exists_595 (hm : 595 % 4 = 3) (hp : Nat.Prime 595) : ∃ k : ℕ, 0 < k ∧ k < 595 ∧ (595 - k).Prime ∧ (595 + k).Prime :=
  absurd hp (by norm_num)
private theorem exists_596 (hm : 596 % 4 = 3) (hp : Nat.Prime 596) : ∃ k : ℕ, 0 < k ∧ k < 596 ∧ (596 - k).Prime ∧ (596 + k).Prime :=
  absurd hm (by decide)
private theorem exists_597 (hm : 597 % 4 = 3) (hp : Nat.Prime 597) : ∃ k : ℕ, 0 < k ∧ k < 597 ∧ (597 - k).Prime ∧ (597 + k).Prime :=
  absurd hm (by decide)
private theorem exists_598 (hm : 598 % 4 = 3) (hp : Nat.Prime 598) : ∃ k : ℕ, 0 < k ∧ k < 598 ∧ (598 - k).Prime ∧ (598 + k).Prime :=
  absurd hm (by decide)
private theorem exists_599 (hm : 599 % 4 = 3) (hp : Nat.Prime 599) : ∃ k : ℕ, 0 < k ∧ k < 599 ∧ (599 - k).Prime ∧ (599 + k).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 (hm : 600 % 4 = 3) (hp : Nat.Prime 600) : ∃ k : ℕ, 0 < k ∧ k < 600 ∧ (600 - k).Prime ∧ (600 + k).Prime :=
  absurd hm (by decide)
private theorem exists_block_451_470 (p : ℕ) (hlo : 451 ≤ p) (hhi : p ≤ 470) (hm : p % 4 = 3) (hp : p.Prime) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · exact exists_451 hm hp
  · exact exists_452 hm hp
  · exact exists_453 hm hp
  · exact exists_454 hm hp
  · exact exists_455 hm hp
  · exact exists_456 hm hp
  · exact exists_457 hm hp
  · exact exists_458 hm hp
  · exact exists_459 hm hp
  · exact exists_460 hm hp
  · exact exists_461 hm hp
  · exact exists_462 hm hp
  · exact exists_463 hm hp
  · exact exists_464 hm hp
  · exact exists_465 hm hp
  · exact exists_466 hm hp
  · exact exists_467 hm hp
  · exact exists_468 hm hp
  · exact exists_469 hm hp
  · exact exists_470 hm hp
private theorem exists_block_471_490 (p : ℕ) (hlo : 471 ≤ p) (hhi : p ≤ 490) (hm : p % 4 = 3) (hp : p.Prime) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · exact exists_471 hm hp
  · exact exists_472 hm hp
  · exact exists_473 hm hp
  · exact exists_474 hm hp
  · exact exists_475 hm hp
  · exact exists_476 hm hp
  · exact exists_477 hm hp
  · exact exists_478 hm hp
  · exact exists_479 hm hp
  · exact exists_480 hm hp
  · exact exists_481 hm hp
  · exact exists_482 hm hp
  · exact exists_483 hm hp
  · exact exists_484 hm hp
  · exact exists_485 hm hp
  · exact exists_486 hm hp
  · exact exists_487 hm hp
  · exact exists_488 hm hp
  · exact exists_489 hm hp
  · exact exists_490 hm hp
private theorem exists_block_491_510 (p : ℕ) (hlo : 491 ≤ p) (hhi : p ≤ 510) (hm : p % 4 = 3) (hp : p.Prime) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · exact exists_491 hm hp
  · exact exists_492 hm hp
  · exact exists_493 hm hp
  · exact exists_494 hm hp
  · exact exists_495 hm hp
  · exact exists_496 hm hp
  · exact exists_497 hm hp
  · exact exists_498 hm hp
  · exact exists_499 hm hp
  · exact exists_500 hm hp
  · exact exists_501 hm hp
  · exact exists_502 hm hp
  · exact exists_503 hm hp
  · exact exists_504 hm hp
  · exact exists_505 hm hp
  · exact exists_506 hm hp
  · exact exists_507 hm hp
  · exact exists_508 hm hp
  · exact exists_509 hm hp
  · exact exists_510 hm hp
private theorem exists_block_511_530 (p : ℕ) (hlo : 511 ≤ p) (hhi : p ≤ 530) (hm : p % 4 = 3) (hp : p.Prime) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · exact exists_511 hm hp
  · exact exists_512 hm hp
  · exact exists_513 hm hp
  · exact exists_514 hm hp
  · exact exists_515 hm hp
  · exact exists_516 hm hp
  · exact exists_517 hm hp
  · exact exists_518 hm hp
  · exact exists_519 hm hp
  · exact exists_520 hm hp
  · exact exists_521 hm hp
  · exact exists_522 hm hp
  · exact exists_523 hm hp
  · exact exists_524 hm hp
  · exact exists_525 hm hp
  · exact exists_526 hm hp
  · exact exists_527 hm hp
  · exact exists_528 hm hp
  · exact exists_529 hm hp
  · exact exists_530 hm hp
private theorem exists_block_531_550 (p : ℕ) (hlo : 531 ≤ p) (hhi : p ≤ 550) (hm : p % 4 = 3) (hp : p.Prime) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · exact exists_531 hm hp
  · exact exists_532 hm hp
  · exact exists_533 hm hp
  · exact exists_534 hm hp
  · exact exists_535 hm hp
  · exact exists_536 hm hp
  · exact exists_537 hm hp
  · exact exists_538 hm hp
  · exact exists_539 hm hp
  · exact exists_540 hm hp
  · exact exists_541 hm hp
  · exact exists_542 hm hp
  · exact exists_543 hm hp
  · exact exists_544 hm hp
  · exact exists_545 hm hp
  · exact exists_546 hm hp
  · exact exists_547 hm hp
  · exact exists_548 hm hp
  · exact exists_549 hm hp
  · exact exists_550 hm hp
private theorem exists_block_551_570 (p : ℕ) (hlo : 551 ≤ p) (hhi : p ≤ 570) (hm : p % 4 = 3) (hp : p.Prime) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · exact exists_551 hm hp
  · exact exists_552 hm hp
  · exact exists_553 hm hp
  · exact exists_554 hm hp
  · exact exists_555 hm hp
  · exact exists_556 hm hp
  · exact exists_557 hm hp
  · exact exists_558 hm hp
  · exact exists_559 hm hp
  · exact exists_560 hm hp
  · exact exists_561 hm hp
  · exact exists_562 hm hp
  · exact exists_563 hm hp
  · exact exists_564 hm hp
  · exact exists_565 hm hp
  · exact exists_566 hm hp
  · exact exists_567 hm hp
  · exact exists_568 hm hp
  · exact exists_569 hm hp
  · exact exists_570 hm hp
private theorem exists_block_571_590 (p : ℕ) (hlo : 571 ≤ p) (hhi : p ≤ 590) (hm : p % 4 = 3) (hp : p.Prime) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · exact exists_571 hm hp
  · exact exists_572 hm hp
  · exact exists_573 hm hp
  · exact exists_574 hm hp
  · exact exists_575 hm hp
  · exact exists_576 hm hp
  · exact exists_577 hm hp
  · exact exists_578 hm hp
  · exact exists_579 hm hp
  · exact exists_580 hm hp
  · exact exists_581 hm hp
  · exact exists_582 hm hp
  · exact exists_583 hm hp
  · exact exists_584 hm hp
  · exact exists_585 hm hp
  · exact exists_586 hm hp
  · exact exists_587 hm hp
  · exact exists_588 hm hp
  · exact exists_589 hm hp
  · exact exists_590 hm hp
private theorem exists_block_591_600 (p : ℕ) (hlo : 591 ≤ p) (hhi : p ≤ 600) (hm : p % 4 = 3) (hp : p.Prime) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  interval_cases p
  · exact exists_591 hm hp
  · exact exists_592 hm hp
  · exact exists_593 hm hp
  · exact exists_594 hm hp
  · exact exists_595 hm hp
  · exact exists_596 hm hp
  · exact exists_597 hm hp
  · exact exists_598 hm hp
  · exact exists_599 hm hp
  · exact exists_600 hm hp

private theorem exists_of_range (p : ℕ) (hn : 450 < p) (hN : p ≤ 600) (hm : p % 4 = 3) (hp : p.Prime) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime := by
  rcases Nat.lt_or_ge p 471 with h471 | h471
  · exact exists_block_451_470 p (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h471) hm hp
  rcases Nat.lt_or_ge p 491 with h491 | h491
  · exact exists_block_471_490 p h471 (Nat.lt_succ_iff.mp h491) hm hp
  rcases Nat.lt_or_ge p 511 with h511 | h511
  · exact exists_block_491_510 p h491 (Nat.lt_succ_iff.mp h511) hm hp
  rcases Nat.lt_or_ge p 531 with h531 | h531
  · exact exists_block_511_530 p h511 (Nat.lt_succ_iff.mp h531) hm hp
  rcases Nat.lt_or_ge p 551 with h551 | h551
  · exact exists_block_531_550 p h531 (Nat.lt_succ_iff.mp h551) hm hp
  rcases Nat.lt_or_ge p 571 with h571 | h571
  · exact exists_block_551_570 p h551 (Nat.lt_succ_iff.mp h571) hm hp
  rcases Nat.lt_or_ge p 591 with h591 | h591
  · exact exists_block_571_590 p h571 (Nat.lt_succ_iff.mp h591) hm hp
  exact exists_block_591_600 p h591 hN hm hp

def H1 : Prop :=
  ∀ p : ℕ, 450 < p → p ≤ 600 → p % 4 = 3 → p.Prime → ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime

def H2 : Prop :=
  ∀ p : ℕ, 600 < p → p % 4 = 3 → p.Prime → 3 < p → ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime

theorem H1_holds : H1 := by
  intro p hn hN hm hp
  exact exists_of_range p hn hN hm hp

theorem main : H1 → H2 → OMA.R_oeis_a078611_R2_H2_R1.H2 := by
  intro h1 h2 p hl hm hp h3
  rcases Nat.lt_or_ge 600 p with h | h
  · exact h2 p h hm hp h3
  · exact h1 p hl h hm hp

end OMA.R_oeis_a078611_R2_H2_R1_H2_R1
