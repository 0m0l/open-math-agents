import OMAReductions.R_oeis_a276717_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a276717.R1.H2.R1.H2.R1.H2.R1 at n = 720 (cases in [571, 720]). -/

namespace OMA.R_oeis_a276717_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_571 (_h2 : 2 < 571) (_hne : 571 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 571 ^ 2 :=
  ⟨320209, 18, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_572 (_h2 : 2 < 572) (_hne : 572 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 572 ^ 2 :=
  ⟨327059, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_573 (_h2 : 2 < 573) (_hne : 573 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 573 ^ 2 :=
  ⟨320329, 20, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_574 (_h2 : 2 < 574) (_hne : 574 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 574 ^ 2 :=
  ⟨326101, 15, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_575 (_h2 : 2 < 575) (_hne : 575 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 575 ^ 2 :=
  ⟨330409, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_576 (_h2 : 2 < 576) (_hne : 576 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 576 ^ 2 :=
  ⟨1151, 575, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_577 (_h2 : 2 < 577) (_hne : 577 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 577 ^ 2 :=
  ⟨1153, 576, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_578 (_h2 : 2 < 578) (_hne : 578 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 578 ^ 2 :=
  ⟨334057, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_579 (_h2 : 2 < 579) (_hne : 579 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 579 ^ 2 :=
  ⟨324593, 22, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_580 (_h2 : 2 < 580) (_hne : 580 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 580 ^ 2 :=
  ⟨336373, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_581 (_h2 : 2 < 581) (_hne : 581 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 581 ^ 2 :=
  ⟨337049, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_582 (_h2 : 2 < 582) (_hne : 582 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 582 ^ 2 :=
  ⟨1163, 581, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_583 (_h2 : 2 < 583) (_hne : 583 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 583 ^ 2 :=
  ⟨339673, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_584 (_h2 : 2 < 584) (_hne : 584 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 584 ^ 2 :=
  ⟨340931, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_585 (_h2 : 2 < 585) (_hne : 585 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 585 ^ 2 :=
  ⟨331577, 22, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_586 (_h2 : 2 < 586) (_hne : 586 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 586 ^ 2 :=
  ⟨1171, 585, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_587 (_h2 : 2 < 587) (_hne : 587 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 587 ^ 2 :=
  ⟨344353, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_588 (_h2 : 2 < 588) (_hne : 588 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 588 ^ 2 :=
  ⟨343547, 13, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_589 (_h2 : 2 < 589) (_hne : 589 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 589 ^ 2 :=
  ⟨345193, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_590 (_h2 : 2 < 590) (_hne : 590 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 590 ^ 2 :=
  ⟨338839, 21, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_591 (_h2 : 2 < 591) (_hne : 591 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 591 ^ 2 :=
  ⟨1181, 590, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_592 (_h2 : 2 < 592) (_hne : 592 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 592 ^ 2 :=
  ⟨350437, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_593 (_h2 : 2 < 593) (_hne : 593 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 593 ^ 2 :=
  ⟨345817, 18, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_594 (_h2 : 2 < 594) (_hne : 594 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 594 ^ 2 :=
  ⟨1187, 593, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_595 (_h2 : 2 < 595) (_hne : 595 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 595 ^ 2 :=
  ⟨354017, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_596 (_h2 : 2 < 596) (_hne : 596 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 596 ^ 2 :=
  ⟨319279, 33, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_597 (_h2 : 2 < 597) (_hne : 597 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 597 ^ 2 :=
  ⟨1193, 596, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_598 (_h2 : 2 < 598) (_hne : 598 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 598 ^ 2 :=
  ⟨352691, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_599 (_h2 : 2 < 599) (_hne : 599 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 599 ^ 2 :=
  ⟨358793, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_600 (_h2 : 2 < 600) (_hne : 600 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 600 ^ 2 :=
  ⟨359657, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_601 (_h2 : 2 < 601) (_hne : 601 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 601 ^ 2 :=
  ⟨1201, 600, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_602 (_h2 : 2 < 602) (_hne : 602 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 602 ^ 2 :=
  ⟨362377, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 (_h2 : 2 < 603) (_hne : 603 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 603 ^ 2 :=
  ⟨355609, 20, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 (_h2 : 2 < 604) (_hne : 604 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 604 ^ 2 :=
  ⟨364691, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 (_h2 : 2 < 605) (_hne : 605 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 605 ^ 2 :=
  ⟨365809, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 (_h2 : 2 < 606) (_hne : 606 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 606 ^ 2 :=
  ⟨365039, 13, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 (_h2 : 2 < 607) (_hne : 607 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 607 ^ 2 :=
  ⟨1213, 606, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 (_h2 : 2 < 608) (_hne : 608 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 608 ^ 2 :=
  ⟨369637, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 (_h2 : 2 < 609) (_hne : 609 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 609 ^ 2 :=
  ⟨1217, 608, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 (_h2 : 2 < 610) (_hne : 610 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 610 ^ 2 :=
  ⟨336163, 33, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 (_h2 : 2 < 611) (_hne : 611 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 611 ^ 2 :=
  ⟨372809, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 (_h2 : 2 < 612) (_hne : 612 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 612 ^ 2 :=
  ⟨1223, 611, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 (_h2 : 2 < 613) (_hne : 613 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 613 ^ 2 :=
  ⟨375761, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 (_h2 : 2 < 614) (_hne : 614 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 614 ^ 2 :=
  ⟨376969, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 (_h2 : 2 < 615) (_hne : 615 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 615 ^ 2 :=
  ⟨1229, 614, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_616 (_h2 : 2 < 616) (_hne : 616 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 616 ^ 2 :=
  ⟨1231, 615, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 (_h2 : 2 < 617) (_hne : 617 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 617 ^ 2 :=
  ⟨372689, 20, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 (_h2 : 2 < 618) (_hne : 618 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 618 ^ 2 :=
  ⟨379727, 13, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 (_h2 : 2 < 619) (_hne : 619 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 619 ^ 2 :=
  ⟨1237, 618, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 (_h2 : 2 < 620) (_hne : 620 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 620 ^ 2 :=
  ⟨383069, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 (_h2 : 2 < 621) (_hne : 621 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 621 ^ 2 :=
  ⟨385129, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_622 (_h2 : 2 < 622) (_hne : 622 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 622 ^ 2 :=
  ⟨377623, 21, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 (_h2 : 2 < 623) (_hne : 623 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 623 ^ 2 :=
  ⟨387913, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_624 (_h2 : 2 < 624) (_hne : 624 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 624 ^ 2 :=
  ⟨346501, 35, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_625 (_h2 : 2 < 625) (_hne : 625 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 625 ^ 2 :=
  ⟨1249, 624, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_626 (_h2 : 2 < 626) (_hne : 626 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 626 ^ 2 :=
  ⟨391751, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 (_h2 : 2 < 627) (_hne : 627 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 627 ^ 2 :=
  ⟨393121, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 (_h2 : 2 < 628) (_hne : 628 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 628 ^ 2 :=
  ⟨394357, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 (_h2 : 2 < 629) (_hne : 629 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 629 ^ 2 :=
  ⟨387641, 20, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 (_h2 : 2 < 630) (_hne : 630 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 630 ^ 2 :=
  ⟨1259, 629, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 (_h2 : 2 < 631) (_hne : 631 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 631 ^ 2 :=
  ⟨390161, 20, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 (_h2 : 2 < 632) (_hne : 632 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 632 ^ 2 :=
  ⟨356549, 35, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 (_h2 : 2 < 633) (_hne : 633 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 633 ^ 2 :=
  ⟨400681, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_634 (_h2 : 2 < 634) (_hne : 634 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 634 ^ 2 :=
  ⟨398581, 15, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 (_h2 : 2 < 635) (_hne : 635 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 635 ^ 2 :=
  ⟨400481, 14, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_636 (_h2 : 2 < 636) (_hne : 636 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 636 ^ 2 :=
  ⟨402299, 13, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 (_h2 : 2 < 637) (_hne : 637 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 637 ^ 2 :=
  ⟨405553, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_638 (_h2 : 2 < 638) (_hne : 638 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 638 ^ 2 :=
  ⟨402131, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 (_h2 : 2 < 639) (_hne : 639 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 639 ^ 2 :=
  ⟨1277, 638, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_640 (_h2 : 2 < 640) (_hne : 640 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 640 ^ 2 :=
  ⟨1279, 639, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_641 (_h2 : 2 < 641) (_hne : 641 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 641 ^ 2 :=
  ⟨409153, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 (_h2 : 2 < 642) (_hne : 642 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 642 ^ 2 :=
  ⟨1283, 641, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 (_h2 : 2 < 643) (_hne : 643 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 643 ^ 2 :=
  ⟨413233, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 (_h2 : 2 < 644) (_hne : 644 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 644 ^ 2 :=
  ⟨414709, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 (_h2 : 2 < 645) (_hne : 645 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 645 ^ 2 :=
  ⟨1289, 644, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_646 (_h2 : 2 < 646) (_hne : 646 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 646 ^ 2 :=
  ⟨1291, 645, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 (_h2 : 2 < 647) (_hne : 647 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 647 ^ 2 :=
  ⟨418601, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 (_h2 : 2 < 648) (_hne : 648 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 648 ^ 2 :=
  ⟨419561, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_649 (_h2 : 2 < 649) (_hne : 649 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 649 ^ 2 :=
  ⟨1297, 648, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_650 (_h2 : 2 < 650) (_hne : 650 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 650 ^ 2 :=
  ⟨402817, 27, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_651 (_h2 : 2 < 651) (_hne : 651 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 651 ^ 2 :=
  ⟨1301, 650, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_652 (_h2 : 2 < 652) (_hne : 652 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 652 ^ 2 :=
  ⟨1303, 651, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_653 (_h2 : 2 < 653) (_hne : 653 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 653 ^ 2 :=
  ⟨426401, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 (_h2 : 2 < 654) (_hne : 654 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 654 ^ 2 :=
  ⟨1307, 653, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_655 (_h2 : 2 < 655) (_hne : 655 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 655 ^ 2 :=
  ⟨429017, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_656 (_h2 : 2 < 656) (_hne : 656 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 656 ^ 2 :=
  ⟨425423, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_657 (_h2 : 2 < 657) (_hne : 657 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 657 ^ 2 :=
  ⟨430649, 10, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_658 (_h2 : 2 < 658) (_hne : 658 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 658 ^ 2 :=
  ⟨429589, 15, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_659 (_h2 : 2 < 659) (_hne : 659 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 659 ^ 2 :=
  ⟨420457, 24, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 (_h2 : 2 < 660) (_hne : 660 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 660 ^ 2 :=
  ⟨1319, 659, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_661 (_h2 : 2 < 661) (_hne : 661 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 661 ^ 2 :=
  ⟨1321, 660, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_662 (_h2 : 2 < 662) (_hne : 662 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 662 ^ 2 :=
  ⟨436913, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 (_h2 : 2 < 663) (_hne : 663 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 663 ^ 2 :=
  ⟨438569, 10, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_664 (_h2 : 2 < 664) (_hne : 664 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 664 ^ 2 :=
  ⟨1327, 663, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_665 (_h2 : 2 < 665) (_hne : 665 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 665 ^ 2 :=
  ⟨442217, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_666 (_h2 : 2 < 666) (_hne : 666 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 666 ^ 2 :=
  ⟨443431, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_667 (_h2 : 2 < 667) (_hne : 667 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 667 ^ 2 :=
  ⟨443161, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_668 (_h2 : 2 < 668) (_hne : 668 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 668 ^ 2 :=
  ⟨446197, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 (_h2 : 2 < 669) (_hne : 669 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 669 ^ 2 :=
  ⟨446561, 10, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_670 (_h2 : 2 < 670) (_hne : 670 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 670 ^ 2 :=
  ⟨448873, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_671 (_h2 : 2 < 671) (_hne : 671 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 671 ^ 2 :=
  ⟨436417, 24, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_672 (_h2 : 2 < 672) (_hne : 672 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 672 ^ 2 :=
  ⟨400931, 37, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_673 (_h2 : 2 < 673) (_hne : 673 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 673 ^ 2 :=
  ⟨451201, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_674 (_h2 : 2 < 674) (_hne : 674 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 674 ^ 2 :=
  ⟨454151, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_675 (_h2 : 2 < 675) (_hne : 675 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 675 ^ 2 :=
  ⟨438049, 26, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_676 (_h2 : 2 < 676) (_hne : 676 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 676 ^ 2 :=
  ⟨456949, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_677 (_h2 : 2 < 677) (_hne : 677 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 677 ^ 2 :=
  ⟨457817, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 (_h2 : 2 < 678) (_hne : 678 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 678 ^ 2 :=
  ⟨459341, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_679 (_h2 : 2 < 679) (_hne : 679 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 679 ^ 2 :=
  ⟨459313, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_680 (_h2 : 2 < 680) (_hne : 680 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 680 ^ 2 :=
  ⟨462373, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_681 (_h2 : 2 < 681) (_hne : 681 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 681 ^ 2 :=
  ⟨1361, 680, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_682 (_h2 : 2 < 682) (_hne : 682 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 682 ^ 2 :=
  ⟨464999, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_683 (_h2 : 2 < 683) (_hne : 683 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 683 ^ 2 :=
  ⟨466273, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_684 (_h2 : 2 < 684) (_hne : 684 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 684 ^ 2 :=
  ⟨1367, 683, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_685 (_h2 : 2 < 685) (_hne : 685 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 685 ^ 2 :=
  ⟨469009, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_686 (_h2 : 2 < 686) (_hne : 686 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 686 ^ 2 :=
  ⟨470471, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_687 (_h2 : 2 < 687) (_hne : 687 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 687 ^ 2 :=
  ⟨1373, 686, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_688 (_h2 : 2 < 688) (_hne : 688 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 688 ^ 2 :=
  ⟨473219, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_689 (_h2 : 2 < 689) (_hne : 689 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 689 ^ 2 :=
  ⟨472993, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_690 (_h2 : 2 < 690) (_hne : 690 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 690 ^ 2 :=
  ⟨474769, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_691 (_h2 : 2 < 691) (_hne : 691 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 691 ^ 2 :=
  ⟨1381, 690, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_692 (_h2 : 2 < 692) (_hne : 692 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 692 ^ 2 :=
  ⟨478739, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_693 (_h2 : 2 < 693) (_hne : 693 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 693 ^ 2 :=
  ⟨472249, 20, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_694 (_h2 : 2 < 694) (_hne : 694 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 694 ^ 2 :=
  ⟨445699, 33, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_695 (_h2 : 2 < 695) (_hne : 695 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 695 ^ 2 :=
  ⟨483017, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_696 (_h2 : 2 < 696) (_hne : 696 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 696 ^ 2 :=
  ⟨477557, 19, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_697 (_h2 : 2 < 697) (_hne : 697 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 697 ^ 2 :=
  ⟨485593, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_698 (_h2 : 2 < 698) (_hne : 698 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 698 ^ 2 :=
  ⟨487177, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_699 (_h2 : 2 < 699) (_hne : 699 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 699 ^ 2 :=
  ⟨487601, 10, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_700 (_h2 : 2 < 700) (_hne : 700 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 700 ^ 2 :=
  ⟨1399, 699, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_701 (_h2 : 2 < 701) (_hne : 701 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 701 ^ 2 :=
  ⟨489673, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_702 (_h2 : 2 < 702) (_hne : 702 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 702 ^ 2 :=
  ⟨487891, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_703 (_h2 : 2 < 703) (_hne : 703 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 703 ^ 2 :=
  ⟨493993, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_704 (_h2 : 2 < 704) (_hne : 704 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 704 ^ 2 :=
  ⟨495589, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_705 (_h2 : 2 < 705) (_hne : 705 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 705 ^ 2 :=
  ⟨1409, 704, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_706 (_h2 : 2 < 706) (_hne : 706 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 706 ^ 2 :=
  ⟨498409, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_707 (_h2 : 2 < 707) (_hne : 707 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 707 ^ 2 :=
  ⟨499633, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_708 (_h2 : 2 < 708) (_hne : 708 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 708 ^ 2 :=
  ⟨501139, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_709 (_h2 : 2 < 709) (_hne : 709 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 709 ^ 2 :=
  ⟨500953, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_710 (_h2 : 2 < 710) (_hne : 710 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 710 ^ 2 :=
  ⟨504073, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_711 (_h2 : 2 < 711) (_hne : 711 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 711 ^ 2 :=
  ⟨505513, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_712 (_h2 : 2 < 712) (_hne : 712 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 712 ^ 2 :=
  ⟨1423, 711, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_713 (_h2 : 2 < 713) (_hne : 713 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 713 ^ 2 :=
  ⟨500369, 20, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_714 (_h2 : 2 < 714) (_hne : 714 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 714 ^ 2 :=
  ⟨1427, 713, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_715 (_h2 : 2 < 715) (_hne : 715 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 715 ^ 2 :=
  ⟨1429, 714, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_716 (_h2 : 2 < 716) (_hne : 716 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 716 ^ 2 :=
  ⟨512531, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_717 (_h2 : 2 < 717) (_hne : 717 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 717 ^ 2 :=
  ⟨1433, 716, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_718 (_h2 : 2 < 718) (_hne : 718 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 718 ^ 2 :=
  ⟨510611, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_719 (_h2 : 2 < 719) (_hne : 719 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 719 ^ 2 :=
  ⟨516449, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 (_h2 : 2 < 720) (_hne : 720 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 720 ^ 2 :=
  ⟨1439, 719, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_571_595 (n : ℕ) (hlo : 571 ≤ n) (hhi : n ≤ 595) (h0 : 2 < n) (h1 : n ≠ 1331) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  interval_cases n
  · exact exists_571 h0 h1
  · exact exists_572 h0 h1
  · exact exists_573 h0 h1
  · exact exists_574 h0 h1
  · exact exists_575 h0 h1
  · exact exists_576 h0 h1
  · exact exists_577 h0 h1
  · exact exists_578 h0 h1
  · exact exists_579 h0 h1
  · exact exists_580 h0 h1
  · exact exists_581 h0 h1
  · exact exists_582 h0 h1
  · exact exists_583 h0 h1
  · exact exists_584 h0 h1
  · exact exists_585 h0 h1
  · exact exists_586 h0 h1
  · exact exists_587 h0 h1
  · exact exists_588 h0 h1
  · exact exists_589 h0 h1
  · exact exists_590 h0 h1
  · exact exists_591 h0 h1
  · exact exists_592 h0 h1
  · exact exists_593 h0 h1
  · exact exists_594 h0 h1
  · exact exists_595 h0 h1
private theorem block_596_620 (n : ℕ) (hlo : 596 ≤ n) (hhi : n ≤ 620) (h0 : 2 < n) (h1 : n ≠ 1331) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  interval_cases n
  · exact exists_596 h0 h1
  · exact exists_597 h0 h1
  · exact exists_598 h0 h1
  · exact exists_599 h0 h1
  · exact exists_600 h0 h1
  · exact exists_601 h0 h1
  · exact exists_602 h0 h1
  · exact exists_603 h0 h1
  · exact exists_604 h0 h1
  · exact exists_605 h0 h1
  · exact exists_606 h0 h1
  · exact exists_607 h0 h1
  · exact exists_608 h0 h1
  · exact exists_609 h0 h1
  · exact exists_610 h0 h1
  · exact exists_611 h0 h1
  · exact exists_612 h0 h1
  · exact exists_613 h0 h1
  · exact exists_614 h0 h1
  · exact exists_615 h0 h1
  · exact exists_616 h0 h1
  · exact exists_617 h0 h1
  · exact exists_618 h0 h1
  · exact exists_619 h0 h1
  · exact exists_620 h0 h1
private theorem block_621_645 (n : ℕ) (hlo : 621 ≤ n) (hhi : n ≤ 645) (h0 : 2 < n) (h1 : n ≠ 1331) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  interval_cases n
  · exact exists_621 h0 h1
  · exact exists_622 h0 h1
  · exact exists_623 h0 h1
  · exact exists_624 h0 h1
  · exact exists_625 h0 h1
  · exact exists_626 h0 h1
  · exact exists_627 h0 h1
  · exact exists_628 h0 h1
  · exact exists_629 h0 h1
  · exact exists_630 h0 h1
  · exact exists_631 h0 h1
  · exact exists_632 h0 h1
  · exact exists_633 h0 h1
  · exact exists_634 h0 h1
  · exact exists_635 h0 h1
  · exact exists_636 h0 h1
  · exact exists_637 h0 h1
  · exact exists_638 h0 h1
  · exact exists_639 h0 h1
  · exact exists_640 h0 h1
  · exact exists_641 h0 h1
  · exact exists_642 h0 h1
  · exact exists_643 h0 h1
  · exact exists_644 h0 h1
  · exact exists_645 h0 h1
private theorem block_646_670 (n : ℕ) (hlo : 646 ≤ n) (hhi : n ≤ 670) (h0 : 2 < n) (h1 : n ≠ 1331) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  interval_cases n
  · exact exists_646 h0 h1
  · exact exists_647 h0 h1
  · exact exists_648 h0 h1
  · exact exists_649 h0 h1
  · exact exists_650 h0 h1
  · exact exists_651 h0 h1
  · exact exists_652 h0 h1
  · exact exists_653 h0 h1
  · exact exists_654 h0 h1
  · exact exists_655 h0 h1
  · exact exists_656 h0 h1
  · exact exists_657 h0 h1
  · exact exists_658 h0 h1
  · exact exists_659 h0 h1
  · exact exists_660 h0 h1
  · exact exists_661 h0 h1
  · exact exists_662 h0 h1
  · exact exists_663 h0 h1
  · exact exists_664 h0 h1
  · exact exists_665 h0 h1
  · exact exists_666 h0 h1
  · exact exists_667 h0 h1
  · exact exists_668 h0 h1
  · exact exists_669 h0 h1
  · exact exists_670 h0 h1
private theorem block_671_695 (n : ℕ) (hlo : 671 ≤ n) (hhi : n ≤ 695) (h0 : 2 < n) (h1 : n ≠ 1331) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  interval_cases n
  · exact exists_671 h0 h1
  · exact exists_672 h0 h1
  · exact exists_673 h0 h1
  · exact exists_674 h0 h1
  · exact exists_675 h0 h1
  · exact exists_676 h0 h1
  · exact exists_677 h0 h1
  · exact exists_678 h0 h1
  · exact exists_679 h0 h1
  · exact exists_680 h0 h1
  · exact exists_681 h0 h1
  · exact exists_682 h0 h1
  · exact exists_683 h0 h1
  · exact exists_684 h0 h1
  · exact exists_685 h0 h1
  · exact exists_686 h0 h1
  · exact exists_687 h0 h1
  · exact exists_688 h0 h1
  · exact exists_689 h0 h1
  · exact exists_690 h0 h1
  · exact exists_691 h0 h1
  · exact exists_692 h0 h1
  · exact exists_693 h0 h1
  · exact exists_694 h0 h1
  · exact exists_695 h0 h1
private theorem block_696_720 (n : ℕ) (hlo : 696 ≤ n) (hhi : n ≤ 720) (h0 : 2 < n) (h1 : n ≠ 1331) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  interval_cases n
  · exact exists_696 h0 h1
  · exact exists_697 h0 h1
  · exact exists_698 h0 h1
  · exact exists_699 h0 h1
  · exact exists_700 h0 h1
  · exact exists_701 h0 h1
  · exact exists_702 h0 h1
  · exact exists_703 h0 h1
  · exact exists_704 h0 h1
  · exact exists_705 h0 h1
  · exact exists_706 h0 h1
  · exact exists_707 h0 h1
  · exact exists_708 h0 h1
  · exact exists_709 h0 h1
  · exact exists_710 h0 h1
  · exact exists_711 h0 h1
  · exact exists_712 h0 h1
  · exact exists_713 h0 h1
  · exact exists_714 h0 h1
  · exact exists_715 h0 h1
  · exact exists_716 h0 h1
  · exact exists_717 h0 h1
  · exact exists_718 h0 h1
  · exact exists_719 h0 h1
  · exact exists_720 h0 h1

private theorem of_range (n : ℕ) (hlo : 571 ≤ n) (hN : n ≤ 720) (h0 : 2 < n) (h1 : n ≠ 1331) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  rcases Nat.lt_or_ge n 596 with h596 | h596
  · exact block_571_595 n hlo (Nat.lt_succ_iff.mp h596) h0 h1
  rcases Nat.lt_or_ge n 621 with h621 | h621
  · exact block_596_620 n h596 (Nat.lt_succ_iff.mp h621) h0 h1
  rcases Nat.lt_or_ge n 646 with h646 | h646
  · exact block_621_645 n h621 (Nat.lt_succ_iff.mp h646) h0 h1
  rcases Nat.lt_or_ge n 671 with h671 | h671
  · exact block_646_670 n h646 (Nat.lt_succ_iff.mp h671) h0 h1
  rcases Nat.lt_or_ge n 696 with h696 | h696
  · exact block_671_695 n h671 (Nat.lt_succ_iff.mp h696) h0 h1
  exact block_696_720 n h696 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 570 < n → n ≤ 720 → 2 < n → n ≠ 1331 → ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2

def H2 : Prop := ∀ n : ℕ, 720 < n → 2 < n → n ≠ 1331 → ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 571 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a276717_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 720
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a276717_R1_H2_R1_H2_R1_H2_R1_H2_R1
