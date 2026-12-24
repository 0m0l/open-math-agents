import OMAReductions.R_oeis_a189025_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace Cert189025

private theorem pr_449 : Nat.Prime 449 := by norm_num
private theorem pr_457 : Nat.Prime 457 := by norm_num
private theorem pr_463 : Nat.Prime 463 := by norm_num
private theorem pr_467 : Nat.Prime 467 := by norm_num
private theorem pr_479 : Nat.Prime 479 := by norm_num
private theorem pr_487 : Nat.Prime 487 := by norm_num
private theorem pr_491 : Nat.Prime 491 := by norm_num
private theorem pr_499 : Nat.Prime 499 := by norm_num
private theorem pr_503 : Nat.Prime 503 := by norm_num
private theorem pr_509 : Nat.Prime 509 := by norm_num
private theorem pr_523 : Nat.Prime 523 := by norm_num
private theorem pr_541 : Nat.Prime 541 := by norm_num
private theorem pr_547 : Nat.Prime 547 := by norm_num
private theorem pr_557 : Nat.Prime 557 := by norm_num
private theorem pr_563 : Nat.Prime 563 := by norm_num
private theorem pr_571 : Nat.Prime 571 := by norm_num
private theorem pr_577 : Nat.Prime 577 := by norm_num
private theorem pr_587 : Nat.Prime 587 := by norm_num
private theorem pr_593 : Nat.Prime 593 := by norm_num
private theorem pr_601 : Nat.Prime 601 := by norm_num
private theorem pr_607 : Nat.Prime 607 := by norm_num
private theorem pr_613 : Nat.Prime 613 := by norm_num
private theorem pr_619 : Nat.Prime 619 := by norm_num
private theorem pr_631 : Nat.Prime 631 := by norm_num
private theorem pr_643 : Nat.Prime 643 := by norm_num
private theorem pr_647 : Nat.Prime 647 := by norm_num
private theorem pr_653 : Nat.Prime 653 := by norm_num
private theorem pr_661 : Nat.Prime 661 := by norm_num
private theorem pr_673 : Nat.Prime 673 := by norm_num
private theorem pr_677 : Nat.Prime 677 := by norm_num
private theorem pr_683 : Nat.Prime 683 := by norm_num
private theorem pr_691 : Nat.Prime 691 := by norm_num
private theorem pr_701 : Nat.Prime 701 := by norm_num
private theorem pr_709 : Nat.Prime 709 := by norm_num
private theorem pr_719 : Nat.Prime 719 := by norm_num
private theorem pr_727 : Nat.Prime 727 := by norm_num
private theorem pr_733 : Nat.Prime 733 := by norm_num
private theorem pr_739 : Nat.Prime 739 := by norm_num
private theorem pr_743 : Nat.Prime 743 := by norm_num

private def P (n : ℕ) : Prop := Odd n → ¬ n.Prime → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ (n-p)^2 < 4*n
private theorem at_452 : P 452 := by rintro ⟨k,hk⟩; omega
private theorem at_453 : P 453 := by intro _ _; exact ⟨449, pr_449, by decide, by decide⟩
private theorem at_454 : P 454 := by rintro ⟨k,hk⟩; omega
private theorem at_455 : P 455 := by intro _ _; exact ⟨449, pr_449, by decide, by decide⟩
private theorem at_456 : P 456 := by rintro ⟨k,hk⟩; omega
private theorem at_457 : P 457 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_458 : P 458 := by rintro ⟨k,hk⟩; omega
private theorem at_459 : P 459 := by intro _ _; exact ⟨457, pr_457, by decide, by decide⟩
private theorem at_460 : P 460 := by rintro ⟨k,hk⟩; omega
private theorem at_461 : P 461 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_462 : P 462 := by rintro ⟨k,hk⟩; omega
private theorem at_463 : P 463 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_464 : P 464 := by rintro ⟨k,hk⟩; omega
private theorem at_465 : P 465 := by intro _ _; exact ⟨463, pr_463, by decide, by decide⟩
private theorem at_466 : P 466 := by rintro ⟨k,hk⟩; omega
private theorem at_467 : P 467 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_468 : P 468 := by rintro ⟨k,hk⟩; omega
private theorem at_469 : P 469 := by intro _ _; exact ⟨467, pr_467, by decide, by decide⟩
private theorem at_470 : P 470 := by rintro ⟨k,hk⟩; omega
private theorem at_471 : P 471 := by intro _ _; exact ⟨467, pr_467, by decide, by decide⟩
private theorem at_472 : P 472 := by rintro ⟨k,hk⟩; omega
private theorem at_473 : P 473 := by intro _ _; exact ⟨467, pr_467, by decide, by decide⟩
private theorem at_474 : P 474 := by rintro ⟨k,hk⟩; omega
private theorem at_475 : P 475 := by intro _ _; exact ⟨467, pr_467, by decide, by decide⟩
private theorem at_476 : P 476 := by rintro ⟨k,hk⟩; omega
private theorem at_477 : P 477 := by intro _ _; exact ⟨467, pr_467, by decide, by decide⟩
private theorem at_478 : P 478 := by rintro ⟨k,hk⟩; omega
private theorem at_479 : P 479 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_480 : P 480 := by rintro ⟨k,hk⟩; omega
private theorem at_481 : P 481 := by intro _ _; exact ⟨479, pr_479, by decide, by decide⟩
private theorem at_482 : P 482 := by rintro ⟨k,hk⟩; omega
private theorem at_483 : P 483 := by intro _ _; exact ⟨479, pr_479, by decide, by decide⟩
private theorem at_484 : P 484 := by rintro ⟨k,hk⟩; omega
private theorem at_485 : P 485 := by intro _ _; exact ⟨479, pr_479, by decide, by decide⟩
private theorem at_486 : P 486 := by rintro ⟨k,hk⟩; omega
private theorem at_487 : P 487 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_488 : P 488 := by rintro ⟨k,hk⟩; omega
private theorem at_489 : P 489 := by intro _ _; exact ⟨487, pr_487, by decide, by decide⟩
private theorem at_490 : P 490 := by rintro ⟨k,hk⟩; omega
private theorem at_491 : P 491 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_492 : P 492 := by rintro ⟨k,hk⟩; omega
private theorem at_493 : P 493 := by intro _ _; exact ⟨491, pr_491, by decide, by decide⟩
private theorem at_494 : P 494 := by rintro ⟨k,hk⟩; omega
private theorem at_495 : P 495 := by intro _ _; exact ⟨491, pr_491, by decide, by decide⟩
private theorem at_496 : P 496 := by rintro ⟨k,hk⟩; omega
private theorem at_497 : P 497 := by intro _ _; exact ⟨491, pr_491, by decide, by decide⟩
private theorem at_498 : P 498 := by rintro ⟨k,hk⟩; omega
private theorem at_499 : P 499 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_500 : P 500 := by rintro ⟨k,hk⟩; omega
private theorem at_501 : P 501 := by intro _ _; exact ⟨499, pr_499, by decide, by decide⟩
private theorem at_502 : P 502 := by rintro ⟨k,hk⟩; omega
private theorem at_503 : P 503 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_504 : P 504 := by rintro ⟨k,hk⟩; omega
private theorem at_505 : P 505 := by intro _ _; exact ⟨503, pr_503, by decide, by decide⟩
private theorem at_506 : P 506 := by rintro ⟨k,hk⟩; omega
private theorem at_507 : P 507 := by intro _ _; exact ⟨503, pr_503, by decide, by decide⟩
private theorem at_508 : P 508 := by rintro ⟨k,hk⟩; omega
private theorem at_509 : P 509 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_510 : P 510 := by rintro ⟨k,hk⟩; omega
private theorem at_511 : P 511 := by intro _ _; exact ⟨509, pr_509, by decide, by decide⟩
private theorem at_512 : P 512 := by rintro ⟨k,hk⟩; omega
private theorem at_513 : P 513 := by intro _ _; exact ⟨509, pr_509, by decide, by decide⟩
private theorem at_514 : P 514 := by rintro ⟨k,hk⟩; omega
private theorem at_515 : P 515 := by intro _ _; exact ⟨509, pr_509, by decide, by decide⟩
private theorem at_516 : P 516 := by rintro ⟨k,hk⟩; omega
private theorem at_517 : P 517 := by intro _ _; exact ⟨509, pr_509, by decide, by decide⟩
private theorem at_518 : P 518 := by rintro ⟨k,hk⟩; omega
private theorem at_519 : P 519 := by intro _ _; exact ⟨509, pr_509, by decide, by decide⟩
private theorem at_520 : P 520 := by rintro ⟨k,hk⟩; omega
private theorem at_521 : P 521 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_522 : P 522 := by rintro ⟨k,hk⟩; omega
private theorem at_523 : P 523 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_524 : P 524 := by rintro ⟨k,hk⟩; omega
private theorem at_525 : P 525 := by intro _ _; exact ⟨523, pr_523, by decide, by decide⟩
private theorem at_526 : P 526 := by rintro ⟨k,hk⟩; omega
private theorem at_527 : P 527 := by intro _ _; exact ⟨523, pr_523, by decide, by decide⟩
private theorem at_528 : P 528 := by rintro ⟨k,hk⟩; omega
private theorem at_529 : P 529 := by intro _ _; exact ⟨523, pr_523, by decide, by decide⟩
private theorem at_530 : P 530 := by rintro ⟨k,hk⟩; omega
private theorem at_531 : P 531 := by intro _ _; exact ⟨523, pr_523, by decide, by decide⟩
private theorem at_532 : P 532 := by rintro ⟨k,hk⟩; omega
private theorem at_533 : P 533 := by intro _ _; exact ⟨523, pr_523, by decide, by decide⟩
private theorem at_534 : P 534 := by rintro ⟨k,hk⟩; omega
private theorem at_535 : P 535 := by intro _ _; exact ⟨523, pr_523, by decide, by decide⟩
private theorem at_536 : P 536 := by rintro ⟨k,hk⟩; omega
private theorem at_537 : P 537 := by intro _ _; exact ⟨523, pr_523, by decide, by decide⟩
private theorem at_538 : P 538 := by rintro ⟨k,hk⟩; omega
private theorem at_539 : P 539 := by intro _ _; exact ⟨523, pr_523, by decide, by decide⟩
private theorem at_540 : P 540 := by rintro ⟨k,hk⟩; omega
private theorem at_541 : P 541 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_542 : P 542 := by rintro ⟨k,hk⟩; omega
private theorem at_543 : P 543 := by intro _ _; exact ⟨541, pr_541, by decide, by decide⟩
private theorem at_544 : P 544 := by rintro ⟨k,hk⟩; omega
private theorem at_545 : P 545 := by intro _ _; exact ⟨541, pr_541, by decide, by decide⟩
private theorem at_546 : P 546 := by rintro ⟨k,hk⟩; omega
private theorem at_547 : P 547 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_548 : P 548 := by rintro ⟨k,hk⟩; omega
private theorem at_549 : P 549 := by intro _ _; exact ⟨547, pr_547, by decide, by decide⟩
private theorem at_550 : P 550 := by rintro ⟨k,hk⟩; omega
private theorem at_551 : P 551 := by intro _ _; exact ⟨547, pr_547, by decide, by decide⟩
private theorem at_552 : P 552 := by rintro ⟨k,hk⟩; omega
private theorem at_553 : P 553 := by intro _ _; exact ⟨547, pr_547, by decide, by decide⟩
private theorem at_554 : P 554 := by rintro ⟨k,hk⟩; omega
private theorem at_555 : P 555 := by intro _ _; exact ⟨547, pr_547, by decide, by decide⟩
private theorem at_556 : P 556 := by rintro ⟨k,hk⟩; omega
private theorem at_557 : P 557 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_558 : P 558 := by rintro ⟨k,hk⟩; omega
private theorem at_559 : P 559 := by intro _ _; exact ⟨557, pr_557, by decide, by decide⟩
private theorem at_560 : P 560 := by rintro ⟨k,hk⟩; omega
private theorem at_561 : P 561 := by intro _ _; exact ⟨557, pr_557, by decide, by decide⟩
private theorem at_562 : P 562 := by rintro ⟨k,hk⟩; omega
private theorem at_563 : P 563 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_564 : P 564 := by rintro ⟨k,hk⟩; omega
private theorem at_565 : P 565 := by intro _ _; exact ⟨563, pr_563, by decide, by decide⟩
private theorem at_566 : P 566 := by rintro ⟨k,hk⟩; omega
private theorem at_567 : P 567 := by intro _ _; exact ⟨563, pr_563, by decide, by decide⟩
private theorem at_568 : P 568 := by rintro ⟨k,hk⟩; omega
private theorem at_569 : P 569 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_570 : P 570 := by rintro ⟨k,hk⟩; omega
private theorem at_571 : P 571 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_572 : P 572 := by rintro ⟨k,hk⟩; omega
private theorem at_573 : P 573 := by intro _ _; exact ⟨571, pr_571, by decide, by decide⟩
private theorem at_574 : P 574 := by rintro ⟨k,hk⟩; omega
private theorem at_575 : P 575 := by intro _ _; exact ⟨571, pr_571, by decide, by decide⟩
private theorem at_576 : P 576 := by rintro ⟨k,hk⟩; omega
private theorem at_577 : P 577 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_578 : P 578 := by rintro ⟨k,hk⟩; omega
private theorem at_579 : P 579 := by intro _ _; exact ⟨577, pr_577, by decide, by decide⟩
private theorem at_580 : P 580 := by rintro ⟨k,hk⟩; omega
private theorem at_581 : P 581 := by intro _ _; exact ⟨577, pr_577, by decide, by decide⟩
private theorem at_582 : P 582 := by rintro ⟨k,hk⟩; omega
private theorem at_583 : P 583 := by intro _ _; exact ⟨577, pr_577, by decide, by decide⟩
private theorem at_584 : P 584 := by rintro ⟨k,hk⟩; omega
private theorem at_585 : P 585 := by intro _ _; exact ⟨577, pr_577, by decide, by decide⟩
private theorem at_586 : P 586 := by rintro ⟨k,hk⟩; omega
private theorem at_587 : P 587 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_588 : P 588 := by rintro ⟨k,hk⟩; omega
private theorem at_589 : P 589 := by intro _ _; exact ⟨587, pr_587, by decide, by decide⟩
private theorem at_590 : P 590 := by rintro ⟨k,hk⟩; omega
private theorem at_591 : P 591 := by intro _ _; exact ⟨587, pr_587, by decide, by decide⟩
private theorem at_592 : P 592 := by rintro ⟨k,hk⟩; omega
private theorem at_593 : P 593 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_594 : P 594 := by rintro ⟨k,hk⟩; omega
private theorem at_595 : P 595 := by intro _ _; exact ⟨593, pr_593, by decide, by decide⟩
private theorem at_596 : P 596 := by rintro ⟨k,hk⟩; omega
private theorem at_597 : P 597 := by intro _ _; exact ⟨593, pr_593, by decide, by decide⟩
private theorem at_598 : P 598 := by rintro ⟨k,hk⟩; omega
private theorem at_599 : P 599 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_600 : P 600 := by rintro ⟨k,hk⟩; omega
private theorem at_601 : P 601 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_602 : P 602 := by rintro ⟨k,hk⟩; omega
private theorem at_603 : P 603 := by intro _ _; exact ⟨601, pr_601, by decide, by decide⟩
private theorem at_604 : P 604 := by rintro ⟨k,hk⟩; omega
private theorem at_605 : P 605 := by intro _ _; exact ⟨601, pr_601, by decide, by decide⟩
private theorem at_606 : P 606 := by rintro ⟨k,hk⟩; omega
private theorem at_607 : P 607 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_608 : P 608 := by rintro ⟨k,hk⟩; omega
private theorem at_609 : P 609 := by intro _ _; exact ⟨607, pr_607, by decide, by decide⟩
private theorem at_610 : P 610 := by rintro ⟨k,hk⟩; omega
private theorem at_611 : P 611 := by intro _ _; exact ⟨607, pr_607, by decide, by decide⟩
private theorem at_612 : P 612 := by rintro ⟨k,hk⟩; omega
private theorem at_613 : P 613 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_614 : P 614 := by rintro ⟨k,hk⟩; omega
private theorem at_615 : P 615 := by intro _ _; exact ⟨613, pr_613, by decide, by decide⟩
private theorem at_616 : P 616 := by rintro ⟨k,hk⟩; omega
private theorem at_617 : P 617 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_618 : P 618 := by rintro ⟨k,hk⟩; omega
private theorem at_619 : P 619 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_620 : P 620 := by rintro ⟨k,hk⟩; omega
private theorem at_621 : P 621 := by intro _ _; exact ⟨619, pr_619, by decide, by decide⟩
private theorem at_622 : P 622 := by rintro ⟨k,hk⟩; omega
private theorem at_623 : P 623 := by intro _ _; exact ⟨619, pr_619, by decide, by decide⟩
private theorem at_624 : P 624 := by rintro ⟨k,hk⟩; omega
private theorem at_625 : P 625 := by intro _ _; exact ⟨619, pr_619, by decide, by decide⟩
private theorem at_626 : P 626 := by rintro ⟨k,hk⟩; omega
private theorem at_627 : P 627 := by intro _ _; exact ⟨619, pr_619, by decide, by decide⟩
private theorem at_628 : P 628 := by rintro ⟨k,hk⟩; omega
private theorem at_629 : P 629 := by intro _ _; exact ⟨619, pr_619, by decide, by decide⟩
private theorem at_630 : P 630 := by rintro ⟨k,hk⟩; omega
private theorem at_631 : P 631 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_632 : P 632 := by rintro ⟨k,hk⟩; omega
private theorem at_633 : P 633 := by intro _ _; exact ⟨631, pr_631, by decide, by decide⟩
private theorem at_634 : P 634 := by rintro ⟨k,hk⟩; omega
private theorem at_635 : P 635 := by intro _ _; exact ⟨631, pr_631, by decide, by decide⟩
private theorem at_636 : P 636 := by rintro ⟨k,hk⟩; omega
private theorem at_637 : P 637 := by intro _ _; exact ⟨631, pr_631, by decide, by decide⟩
private theorem at_638 : P 638 := by rintro ⟨k,hk⟩; omega
private theorem at_639 : P 639 := by intro _ _; exact ⟨631, pr_631, by decide, by decide⟩
private theorem at_640 : P 640 := by rintro ⟨k,hk⟩; omega
private theorem at_641 : P 641 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_642 : P 642 := by rintro ⟨k,hk⟩; omega
private theorem at_643 : P 643 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_644 : P 644 := by rintro ⟨k,hk⟩; omega
private theorem at_645 : P 645 := by intro _ _; exact ⟨643, pr_643, by decide, by decide⟩
private theorem at_646 : P 646 := by rintro ⟨k,hk⟩; omega
private theorem at_647 : P 647 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_648 : P 648 := by rintro ⟨k,hk⟩; omega
private theorem at_649 : P 649 := by intro _ _; exact ⟨647, pr_647, by decide, by decide⟩
private theorem at_650 : P 650 := by rintro ⟨k,hk⟩; omega
private theorem at_651 : P 651 := by intro _ _; exact ⟨647, pr_647, by decide, by decide⟩
private theorem at_652 : P 652 := by rintro ⟨k,hk⟩; omega
private theorem at_653 : P 653 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_654 : P 654 := by rintro ⟨k,hk⟩; omega
private theorem at_655 : P 655 := by intro _ _; exact ⟨653, pr_653, by decide, by decide⟩
private theorem at_656 : P 656 := by rintro ⟨k,hk⟩; omega
private theorem at_657 : P 657 := by intro _ _; exact ⟨653, pr_653, by decide, by decide⟩
private theorem at_658 : P 658 := by rintro ⟨k,hk⟩; omega
private theorem at_659 : P 659 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_660 : P 660 := by rintro ⟨k,hk⟩; omega
private theorem at_661 : P 661 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_662 : P 662 := by rintro ⟨k,hk⟩; omega
private theorem at_663 : P 663 := by intro _ _; exact ⟨661, pr_661, by decide, by decide⟩
private theorem at_664 : P 664 := by rintro ⟨k,hk⟩; omega
private theorem at_665 : P 665 := by intro _ _; exact ⟨661, pr_661, by decide, by decide⟩
private theorem at_666 : P 666 := by rintro ⟨k,hk⟩; omega
private theorem at_667 : P 667 := by intro _ _; exact ⟨661, pr_661, by decide, by decide⟩
private theorem at_668 : P 668 := by rintro ⟨k,hk⟩; omega
private theorem at_669 : P 669 := by intro _ _; exact ⟨661, pr_661, by decide, by decide⟩
private theorem at_670 : P 670 := by rintro ⟨k,hk⟩; omega
private theorem at_671 : P 671 := by intro _ _; exact ⟨661, pr_661, by decide, by decide⟩
private theorem at_672 : P 672 := by rintro ⟨k,hk⟩; omega
private theorem at_673 : P 673 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_674 : P 674 := by rintro ⟨k,hk⟩; omega
private theorem at_675 : P 675 := by intro _ _; exact ⟨673, pr_673, by decide, by decide⟩
private theorem at_676 : P 676 := by rintro ⟨k,hk⟩; omega
private theorem at_677 : P 677 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_678 : P 678 := by rintro ⟨k,hk⟩; omega
private theorem at_679 : P 679 := by intro _ _; exact ⟨677, pr_677, by decide, by decide⟩
private theorem at_680 : P 680 := by rintro ⟨k,hk⟩; omega
private theorem at_681 : P 681 := by intro _ _; exact ⟨677, pr_677, by decide, by decide⟩
private theorem at_682 : P 682 := by rintro ⟨k,hk⟩; omega
private theorem at_683 : P 683 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_684 : P 684 := by rintro ⟨k,hk⟩; omega
private theorem at_685 : P 685 := by intro _ _; exact ⟨683, pr_683, by decide, by decide⟩
private theorem at_686 : P 686 := by rintro ⟨k,hk⟩; omega
private theorem at_687 : P 687 := by intro _ _; exact ⟨683, pr_683, by decide, by decide⟩
private theorem at_688 : P 688 := by rintro ⟨k,hk⟩; omega
private theorem at_689 : P 689 := by intro _ _; exact ⟨683, pr_683, by decide, by decide⟩
private theorem at_690 : P 690 := by rintro ⟨k,hk⟩; omega
private theorem at_691 : P 691 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_692 : P 692 := by rintro ⟨k,hk⟩; omega
private theorem at_693 : P 693 := by intro _ _; exact ⟨691, pr_691, by decide, by decide⟩
private theorem at_694 : P 694 := by rintro ⟨k,hk⟩; omega
private theorem at_695 : P 695 := by intro _ _; exact ⟨691, pr_691, by decide, by decide⟩
private theorem at_696 : P 696 := by rintro ⟨k,hk⟩; omega
private theorem at_697 : P 697 := by intro _ _; exact ⟨691, pr_691, by decide, by decide⟩
private theorem at_698 : P 698 := by rintro ⟨k,hk⟩; omega
private theorem at_699 : P 699 := by intro _ _; exact ⟨691, pr_691, by decide, by decide⟩
private theorem at_700 : P 700 := by rintro ⟨k,hk⟩; omega
private theorem at_701 : P 701 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_702 : P 702 := by rintro ⟨k,hk⟩; omega
private theorem at_703 : P 703 := by intro _ _; exact ⟨701, pr_701, by decide, by decide⟩
private theorem at_704 : P 704 := by rintro ⟨k,hk⟩; omega
private theorem at_705 : P 705 := by intro _ _; exact ⟨701, pr_701, by decide, by decide⟩
private theorem at_706 : P 706 := by rintro ⟨k,hk⟩; omega
private theorem at_707 : P 707 := by intro _ _; exact ⟨701, pr_701, by decide, by decide⟩
private theorem at_708 : P 708 := by rintro ⟨k,hk⟩; omega
private theorem at_709 : P 709 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_710 : P 710 := by rintro ⟨k,hk⟩; omega
private theorem at_711 : P 711 := by intro _ _; exact ⟨709, pr_709, by decide, by decide⟩
private theorem at_712 : P 712 := by rintro ⟨k,hk⟩; omega
private theorem at_713 : P 713 := by intro _ _; exact ⟨709, pr_709, by decide, by decide⟩
private theorem at_714 : P 714 := by rintro ⟨k,hk⟩; omega
private theorem at_715 : P 715 := by intro _ _; exact ⟨709, pr_709, by decide, by decide⟩
private theorem at_716 : P 716 := by rintro ⟨k,hk⟩; omega
private theorem at_717 : P 717 := by intro _ _; exact ⟨709, pr_709, by decide, by decide⟩
private theorem at_718 : P 718 := by rintro ⟨k,hk⟩; omega
private theorem at_719 : P 719 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_720 : P 720 := by rintro ⟨k,hk⟩; omega
private theorem at_721 : P 721 := by intro _ _; exact ⟨719, pr_719, by decide, by decide⟩
private theorem at_722 : P 722 := by rintro ⟨k,hk⟩; omega
private theorem at_723 : P 723 := by intro _ _; exact ⟨719, pr_719, by decide, by decide⟩
private theorem at_724 : P 724 := by rintro ⟨k,hk⟩; omega
private theorem at_725 : P 725 := by intro _ _; exact ⟨719, pr_719, by decide, by decide⟩
private theorem at_726 : P 726 := by rintro ⟨k,hk⟩; omega
private theorem at_727 : P 727 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_728 : P 728 := by rintro ⟨k,hk⟩; omega
private theorem at_729 : P 729 := by intro _ _; exact ⟨727, pr_727, by decide, by decide⟩
private theorem at_730 : P 730 := by rintro ⟨k,hk⟩; omega
private theorem at_731 : P 731 := by intro _ _; exact ⟨727, pr_727, by decide, by decide⟩
private theorem at_732 : P 732 := by rintro ⟨k,hk⟩; omega
private theorem at_733 : P 733 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_734 : P 734 := by rintro ⟨k,hk⟩; omega
private theorem at_735 : P 735 := by intro _ _; exact ⟨733, pr_733, by decide, by decide⟩
private theorem at_736 : P 736 := by rintro ⟨k,hk⟩; omega
private theorem at_737 : P 737 := by intro _ _; exact ⟨733, pr_733, by decide, by decide⟩
private theorem at_738 : P 738 := by rintro ⟨k,hk⟩; omega
private theorem at_739 : P 739 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_740 : P 740 := by rintro ⟨k,hk⟩; omega
private theorem at_741 : P 741 := by intro _ _; exact ⟨739, pr_739, by decide, by decide⟩
private theorem at_742 : P 742 := by rintro ⟨k,hk⟩; omega
private theorem at_743 : P 743 := by intro _ hn; exact False.elim (hn (by norm_num))
private theorem at_744 : P 744 := by rintro ⟨k,hk⟩; omega
private theorem at_745 : P 745 := by intro _ _; exact ⟨743, pr_743, by decide, by decide⟩
private theorem at_746 : P 746 := by rintro ⟨k,hk⟩; omega
private theorem at_747 : P 747 := by intro _ _; exact ⟨743, pr_743, by decide, by decide⟩
private theorem at_748 : P 748 := by rintro ⟨k,hk⟩; omega
private theorem at_749 : P 749 := by intro _ _; exact ⟨743, pr_743, by decide, by decide⟩
private theorem at_750 : P 750 := by rintro ⟨k,hk⟩; omega
private theorem at_751 : P 751 := by intro _ hn; exact False.elim (hn (by norm_num))

set_option maxRecDepth 1000000 in
private theorem block_0 (v : Fin 20) : P (452 + v.val) := by
  fin_cases v
  · exact at_452
  · exact at_453
  · exact at_454
  · exact at_455
  · exact at_456
  · exact at_457
  · exact at_458
  · exact at_459
  · exact at_460
  · exact at_461
  · exact at_462
  · exact at_463
  · exact at_464
  · exact at_465
  · exact at_466
  · exact at_467
  · exact at_468
  · exact at_469
  · exact at_470
  · exact at_471

set_option maxRecDepth 1000000 in
private theorem block_20 (v : Fin 20) : P (472 + v.val) := by
  fin_cases v
  · exact at_472
  · exact at_473
  · exact at_474
  · exact at_475
  · exact at_476
  · exact at_477
  · exact at_478
  · exact at_479
  · exact at_480
  · exact at_481
  · exact at_482
  · exact at_483
  · exact at_484
  · exact at_485
  · exact at_486
  · exact at_487
  · exact at_488
  · exact at_489
  · exact at_490
  · exact at_491

set_option maxRecDepth 1000000 in
private theorem block_40 (v : Fin 20) : P (492 + v.val) := by
  fin_cases v
  · exact at_492
  · exact at_493
  · exact at_494
  · exact at_495
  · exact at_496
  · exact at_497
  · exact at_498
  · exact at_499
  · exact at_500
  · exact at_501
  · exact at_502
  · exact at_503
  · exact at_504
  · exact at_505
  · exact at_506
  · exact at_507
  · exact at_508
  · exact at_509
  · exact at_510
  · exact at_511

set_option maxRecDepth 1000000 in
private theorem block_60 (v : Fin 20) : P (512 + v.val) := by
  fin_cases v
  · exact at_512
  · exact at_513
  · exact at_514
  · exact at_515
  · exact at_516
  · exact at_517
  · exact at_518
  · exact at_519
  · exact at_520
  · exact at_521
  · exact at_522
  · exact at_523
  · exact at_524
  · exact at_525
  · exact at_526
  · exact at_527
  · exact at_528
  · exact at_529
  · exact at_530
  · exact at_531

set_option maxRecDepth 1000000 in
private theorem block_80 (v : Fin 20) : P (532 + v.val) := by
  fin_cases v
  · exact at_532
  · exact at_533
  · exact at_534
  · exact at_535
  · exact at_536
  · exact at_537
  · exact at_538
  · exact at_539
  · exact at_540
  · exact at_541
  · exact at_542
  · exact at_543
  · exact at_544
  · exact at_545
  · exact at_546
  · exact at_547
  · exact at_548
  · exact at_549
  · exact at_550
  · exact at_551

set_option maxRecDepth 1000000 in
private theorem block_100 (v : Fin 20) : P (552 + v.val) := by
  fin_cases v
  · exact at_552
  · exact at_553
  · exact at_554
  · exact at_555
  · exact at_556
  · exact at_557
  · exact at_558
  · exact at_559
  · exact at_560
  · exact at_561
  · exact at_562
  · exact at_563
  · exact at_564
  · exact at_565
  · exact at_566
  · exact at_567
  · exact at_568
  · exact at_569
  · exact at_570
  · exact at_571

set_option maxRecDepth 1000000 in
private theorem block_120 (v : Fin 20) : P (572 + v.val) := by
  fin_cases v
  · exact at_572
  · exact at_573
  · exact at_574
  · exact at_575
  · exact at_576
  · exact at_577
  · exact at_578
  · exact at_579
  · exact at_580
  · exact at_581
  · exact at_582
  · exact at_583
  · exact at_584
  · exact at_585
  · exact at_586
  · exact at_587
  · exact at_588
  · exact at_589
  · exact at_590
  · exact at_591

set_option maxRecDepth 1000000 in
private theorem block_140 (v : Fin 20) : P (592 + v.val) := by
  fin_cases v
  · exact at_592
  · exact at_593
  · exact at_594
  · exact at_595
  · exact at_596
  · exact at_597
  · exact at_598
  · exact at_599
  · exact at_600
  · exact at_601
  · exact at_602
  · exact at_603
  · exact at_604
  · exact at_605
  · exact at_606
  · exact at_607
  · exact at_608
  · exact at_609
  · exact at_610
  · exact at_611

set_option maxRecDepth 1000000 in
private theorem block_160 (v : Fin 20) : P (612 + v.val) := by
  fin_cases v
  · exact at_612
  · exact at_613
  · exact at_614
  · exact at_615
  · exact at_616
  · exact at_617
  · exact at_618
  · exact at_619
  · exact at_620
  · exact at_621
  · exact at_622
  · exact at_623
  · exact at_624
  · exact at_625
  · exact at_626
  · exact at_627
  · exact at_628
  · exact at_629
  · exact at_630
  · exact at_631

set_option maxRecDepth 1000000 in
private theorem block_180 (v : Fin 20) : P (632 + v.val) := by
  fin_cases v
  · exact at_632
  · exact at_633
  · exact at_634
  · exact at_635
  · exact at_636
  · exact at_637
  · exact at_638
  · exact at_639
  · exact at_640
  · exact at_641
  · exact at_642
  · exact at_643
  · exact at_644
  · exact at_645
  · exact at_646
  · exact at_647
  · exact at_648
  · exact at_649
  · exact at_650
  · exact at_651

set_option maxRecDepth 1000000 in
private theorem block_200 (v : Fin 20) : P (652 + v.val) := by
  fin_cases v
  · exact at_652
  · exact at_653
  · exact at_654
  · exact at_655
  · exact at_656
  · exact at_657
  · exact at_658
  · exact at_659
  · exact at_660
  · exact at_661
  · exact at_662
  · exact at_663
  · exact at_664
  · exact at_665
  · exact at_666
  · exact at_667
  · exact at_668
  · exact at_669
  · exact at_670
  · exact at_671

set_option maxRecDepth 1000000 in
private theorem block_220 (v : Fin 20) : P (672 + v.val) := by
  fin_cases v
  · exact at_672
  · exact at_673
  · exact at_674
  · exact at_675
  · exact at_676
  · exact at_677
  · exact at_678
  · exact at_679
  · exact at_680
  · exact at_681
  · exact at_682
  · exact at_683
  · exact at_684
  · exact at_685
  · exact at_686
  · exact at_687
  · exact at_688
  · exact at_689
  · exact at_690
  · exact at_691

set_option maxRecDepth 1000000 in
private theorem block_240 (v : Fin 20) : P (692 + v.val) := by
  fin_cases v
  · exact at_692
  · exact at_693
  · exact at_694
  · exact at_695
  · exact at_696
  · exact at_697
  · exact at_698
  · exact at_699
  · exact at_700
  · exact at_701
  · exact at_702
  · exact at_703
  · exact at_704
  · exact at_705
  · exact at_706
  · exact at_707
  · exact at_708
  · exact at_709
  · exact at_710
  · exact at_711

set_option maxRecDepth 1000000 in
private theorem block_260 (v : Fin 20) : P (712 + v.val) := by
  fin_cases v
  · exact at_712
  · exact at_713
  · exact at_714
  · exact at_715
  · exact at_716
  · exact at_717
  · exact at_718
  · exact at_719
  · exact at_720
  · exact at_721
  · exact at_722
  · exact at_723
  · exact at_724
  · exact at_725
  · exact at_726
  · exact at_727
  · exact at_728
  · exact at_729
  · exact at_730
  · exact at_731

set_option maxRecDepth 1000000 in
private theorem block_280 (v : Fin 20) : P (732 + v.val) := by
  fin_cases v
  · exact at_732
  · exact at_733
  · exact at_734
  · exact at_735
  · exact at_736
  · exact at_737
  · exact at_738
  · exact at_739
  · exact at_740
  · exact at_741
  · exact at_742
  · exact at_743
  · exact at_744
  · exact at_745
  · exact at_746
  · exact at_747
  · exact at_748
  · exact at_749
  · exact at_750
  · exact at_751

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem proof : OMA.R_oeis_a189025_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hu
  let i := n - 452
  by_cases h20 : i < 20
  · have hlo : 0 ≤ i := by omega
    let v : Fin 20 := ⟨i-0, by omega⟩
    have he : 452 + v.val = n := by
      change 452 + (i - 0) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_0 v
    exact hp
  by_cases h40 : i < 40
  · have hlo : 20 ≤ i := by omega
    let v : Fin 20 := ⟨i-20, by omega⟩
    have he : 472 + v.val = n := by
      change 472 + (i - 20) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_20 v
    exact hp
  by_cases h60 : i < 60
  · have hlo : 40 ≤ i := by omega
    let v : Fin 20 := ⟨i-40, by omega⟩
    have he : 492 + v.val = n := by
      change 492 + (i - 40) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_40 v
    exact hp
  by_cases h80 : i < 80
  · have hlo : 60 ≤ i := by omega
    let v : Fin 20 := ⟨i-60, by omega⟩
    have he : 512 + v.val = n := by
      change 512 + (i - 60) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_60 v
    exact hp
  by_cases h100 : i < 100
  · have hlo : 80 ≤ i := by omega
    let v : Fin 20 := ⟨i-80, by omega⟩
    have he : 532 + v.val = n := by
      change 532 + (i - 80) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_80 v
    exact hp
  by_cases h120 : i < 120
  · have hlo : 100 ≤ i := by omega
    let v : Fin 20 := ⟨i-100, by omega⟩
    have he : 552 + v.val = n := by
      change 552 + (i - 100) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_100 v
    exact hp
  by_cases h140 : i < 140
  · have hlo : 120 ≤ i := by omega
    let v : Fin 20 := ⟨i-120, by omega⟩
    have he : 572 + v.val = n := by
      change 572 + (i - 120) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_120 v
    exact hp
  by_cases h160 : i < 160
  · have hlo : 140 ≤ i := by omega
    let v : Fin 20 := ⟨i-140, by omega⟩
    have he : 592 + v.val = n := by
      change 592 + (i - 140) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_140 v
    exact hp
  by_cases h180 : i < 180
  · have hlo : 160 ≤ i := by omega
    let v : Fin 20 := ⟨i-160, by omega⟩
    have he : 612 + v.val = n := by
      change 612 + (i - 160) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_160 v
    exact hp
  by_cases h200 : i < 200
  · have hlo : 180 ≤ i := by omega
    let v : Fin 20 := ⟨i-180, by omega⟩
    have he : 632 + v.val = n := by
      change 632 + (i - 180) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_180 v
    exact hp
  by_cases h220 : i < 220
  · have hlo : 200 ≤ i := by omega
    let v : Fin 20 := ⟨i-200, by omega⟩
    have he : 652 + v.val = n := by
      change 652 + (i - 200) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_200 v
    exact hp
  by_cases h240 : i < 240
  · have hlo : 220 ≤ i := by omega
    let v : Fin 20 := ⟨i-220, by omega⟩
    have he : 672 + v.val = n := by
      change 672 + (i - 220) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_220 v
    exact hp
  by_cases h260 : i < 260
  · have hlo : 240 ≤ i := by omega
    let v : Fin 20 := ⟨i-240, by omega⟩
    have he : 692 + v.val = n := by
      change 692 + (i - 240) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_240 v
    exact hp
  by_cases h280 : i < 280
  · have hlo : 260 ≤ i := by omega
    let v : Fin 20 := ⟨i-260, by omega⟩
    have he : 712 + v.val = n := by
      change 712 + (i - 260) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_260 v
    exact hp
  by_cases h300 : i < 300
  · have hlo : 280 ≤ i := by omega
    let v : Fin 20 := ⟨i-280, by omega⟩
    have he : 732 + v.val = n := by
      change 732 + (i - 280) = n
      dsimp only [i]
      omega
    have hp : P n := he ▸ block_280 v
    exact hp
  · exfalso; dsimp only [i] at *; omega

end Cert189025

theorem OMA.solution : OMA.R_oeis_a189025_R1_H2_R1_H2_R1_H2_R1.H1 := Cert189025.proof
