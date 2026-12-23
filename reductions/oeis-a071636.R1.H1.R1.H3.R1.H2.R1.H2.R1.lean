import OMAReductions.R_oeis_a071636_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-
  Every n with 600 < n ≤ 750 satisfies the leftover claim of oeis-a071636.R1.H1.R1.H3.R1.H2.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (450 < n ≤ 600).
  The leftover is every n > 750.
-/

namespace OMA.R_oeis_a071636_R1_H1_R1_H3_R1_H2_R1_H2_R1

private theorem exists_601 (hm : 601 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 601 :=
  absurd hm (by norm_num)
private theorem exists_602 (hm : 602 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 602 :=
  absurd hm (by norm_num)
private theorem exists_603 (hm : 603 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 603 :=
  absurd hm (by norm_num)
private theorem exists_604 (hm : 604 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 604 :=
  absurd hm (by norm_num)
private theorem exists_605 (hm : 605 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 605 :=
  absurd hm (by norm_num)
private theorem exists_606 (hm : 606 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 606 :=
  absurd hm (by norm_num)
private theorem exists_607 (hm : 607 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 607 :=
  absurd hm (by norm_num)
private theorem exists_608 (hm : 608 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 608 :=
  absurd hm (by norm_num)
private theorem exists_609 (hm : 609 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 609 :=
  absurd hm (by norm_num)
private theorem exists_610 (hm : 610 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 610 :=
  absurd hm (by norm_num)
private theorem exists_611 (hm : 611 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 611 :=
  absurd hm (by norm_num)
private theorem exists_612 (hm : 612 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 612 :=
  absurd hm (by norm_num)
private theorem exists_613 (hm : 613 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 613 :=
  absurd hm (by norm_num)
private theorem exists_614 (hm : 614 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 614 :=
  absurd hm (by norm_num)
private theorem exists_615 (hm : 615 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 615 :=
  absurd hm (by norm_num)
private theorem exists_616 (hm : 616 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 616 :=
  absurd hm (by norm_num)
private theorem exists_617 (hm : 617 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 617 :=
  absurd hm (by norm_num)
private theorem exists_618 (hm : 618 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 618 :=
  ⟨5, 613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 (hm : 619 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 619 :=
  absurd hm (by norm_num)
private theorem exists_620 (hm : 620 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 620 :=
  absurd hm (by norm_num)
private theorem exists_621 (hm : 621 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 621 :=
  absurd hm (by norm_num)
private theorem exists_622 (hm : 622 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 622 :=
  absurd hm (by norm_num)
private theorem exists_623 (hm : 623 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 623 :=
  absurd hm (by norm_num)
private theorem exists_624 (hm : 624 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 624 :=
  absurd hm (by norm_num)
private theorem exists_625 (hm : 625 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 625 :=
  absurd hm (by norm_num)
private theorem exists_626 (hm : 626 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 626 :=
  absurd hm (by norm_num)
private theorem exists_627 (hm : 627 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 627 :=
  absurd hm (by norm_num)
private theorem exists_628 (hm : 628 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 628 :=
  absurd hm (by norm_num)
private theorem exists_629 (hm : 629 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 629 :=
  absurd hm (by norm_num)
private theorem exists_630 (hm : 630 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 630 :=
  absurd hm (by norm_num)
private theorem exists_631 (hm : 631 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 631 :=
  absurd hm (by norm_num)
private theorem exists_632 (hm : 632 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 632 :=
  absurd hm (by norm_num)
private theorem exists_633 (hm : 633 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 633 :=
  absurd hm (by norm_num)
private theorem exists_634 (hm : 634 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 634 :=
  absurd hm (by norm_num)
private theorem exists_635 (hm : 635 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 635 :=
  absurd hm (by norm_num)
private theorem exists_636 (hm : 636 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 636 :=
  absurd hm (by norm_num)
private theorem exists_637 (hm : 637 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 637 :=
  absurd hm (by norm_num)
private theorem exists_638 (hm : 638 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 638 :=
  absurd hm (by norm_num)
private theorem exists_639 (hm : 639 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 639 :=
  absurd hm (by norm_num)
private theorem exists_640 (hm : 640 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 640 :=
  absurd hm (by norm_num)
private theorem exists_641 (hm : 641 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 641 :=
  absurd hm (by norm_num)
private theorem exists_642 (hm : 642 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 642 :=
  ⟨29, 613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 (hm : 643 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 643 :=
  absurd hm (by norm_num)
private theorem exists_644 (hm : 644 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 644 :=
  absurd hm (by norm_num)
private theorem exists_645 (hm : 645 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 645 :=
  absurd hm (by norm_num)
private theorem exists_646 (hm : 646 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 646 :=
  absurd hm (by norm_num)
private theorem exists_647 (hm : 647 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 647 :=
  absurd hm (by norm_num)
private theorem exists_648 (hm : 648 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 648 :=
  absurd hm (by norm_num)
private theorem exists_649 (hm : 649 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 649 :=
  absurd hm (by norm_num)
private theorem exists_650 (hm : 650 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 650 :=
  absurd hm (by norm_num)
private theorem exists_651 (hm : 651 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 651 :=
  absurd hm (by norm_num)
private theorem exists_652 (hm : 652 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 652 :=
  absurd hm (by norm_num)
private theorem exists_653 (hm : 653 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 653 :=
  absurd hm (by norm_num)
private theorem exists_654 (hm : 654 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 654 :=
  absurd hm (by norm_num)
private theorem exists_655 (hm : 655 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 655 :=
  absurd hm (by norm_num)
private theorem exists_656 (hm : 656 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 656 :=
  absurd hm (by norm_num)
private theorem exists_657 (hm : 657 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 657 :=
  absurd hm (by norm_num)
private theorem exists_658 (hm : 658 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 658 :=
  absurd hm (by norm_num)
private theorem exists_659 (hm : 659 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 659 :=
  absurd hm (by norm_num)
private theorem exists_660 (hm : 660 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 660 :=
  absurd hm (by norm_num)
private theorem exists_661 (hm : 661 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 661 :=
  absurd hm (by norm_num)
private theorem exists_662 (hm : 662 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 662 :=
  absurd hm (by norm_num)
private theorem exists_663 (hm : 663 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 663 :=
  absurd hm (by norm_num)
private theorem exists_664 (hm : 664 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 664 :=
  absurd hm (by norm_num)
private theorem exists_665 (hm : 665 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 665 :=
  absurd hm (by norm_num)
private theorem exists_666 (hm : 666 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 666 :=
  ⟨5, 661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_667 (hm : 667 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 667 :=
  absurd hm (by norm_num)
private theorem exists_668 (hm : 668 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 668 :=
  absurd hm (by norm_num)
private theorem exists_669 (hm : 669 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 669 :=
  absurd hm (by norm_num)
private theorem exists_670 (hm : 670 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 670 :=
  absurd hm (by norm_num)
private theorem exists_671 (hm : 671 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 671 :=
  absurd hm (by norm_num)
private theorem exists_672 (hm : 672 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 672 :=
  absurd hm (by norm_num)
private theorem exists_673 (hm : 673 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 673 :=
  absurd hm (by norm_num)
private theorem exists_674 (hm : 674 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 674 :=
  absurd hm (by norm_num)
private theorem exists_675 (hm : 675 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 675 :=
  absurd hm (by norm_num)
private theorem exists_676 (hm : 676 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 676 :=
  absurd hm (by norm_num)
private theorem exists_677 (hm : 677 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 677 :=
  absurd hm (by norm_num)
private theorem exists_678 (hm : 678 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 678 :=
  absurd hm (by norm_num)
private theorem exists_679 (hm : 679 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 679 :=
  absurd hm (by norm_num)
private theorem exists_680 (hm : 680 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 680 :=
  absurd hm (by norm_num)
private theorem exists_681 (hm : 681 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 681 :=
  absurd hm (by norm_num)
private theorem exists_682 (hm : 682 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 682 :=
  absurd hm (by norm_num)
private theorem exists_683 (hm : 683 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 683 :=
  absurd hm (by norm_num)
private theorem exists_684 (hm : 684 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 684 :=
  absurd hm (by norm_num)
private theorem exists_685 (hm : 685 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 685 :=
  absurd hm (by norm_num)
private theorem exists_686 (hm : 686 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 686 :=
  absurd hm (by norm_num)
private theorem exists_687 (hm : 687 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 687 :=
  absurd hm (by norm_num)
private theorem exists_688 (hm : 688 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 688 :=
  absurd hm (by norm_num)
private theorem exists_689 (hm : 689 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 689 :=
  absurd hm (by norm_num)
private theorem exists_690 (hm : 690 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 690 :=
  ⟨29, 661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_691 (hm : 691 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 691 :=
  absurd hm (by norm_num)
private theorem exists_692 (hm : 692 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 692 :=
  absurd hm (by norm_num)
private theorem exists_693 (hm : 693 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 693 :=
  absurd hm (by norm_num)
private theorem exists_694 (hm : 694 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 694 :=
  absurd hm (by norm_num)
private theorem exists_695 (hm : 695 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 695 :=
  absurd hm (by norm_num)
private theorem exists_696 (hm : 696 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 696 :=
  absurd hm (by norm_num)
private theorem exists_697 (hm : 697 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 697 :=
  absurd hm (by norm_num)
private theorem exists_698 (hm : 698 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 698 :=
  absurd hm (by norm_num)
private theorem exists_699 (hm : 699 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 699 :=
  absurd hm (by norm_num)
private theorem exists_700 (hm : 700 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 700 :=
  absurd hm (by norm_num)
private theorem exists_701 (hm : 701 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 701 :=
  absurd hm (by norm_num)
private theorem exists_702 (hm : 702 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 702 :=
  absurd hm (by norm_num)
private theorem exists_703 (hm : 703 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 703 :=
  absurd hm (by norm_num)
private theorem exists_704 (hm : 704 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 704 :=
  absurd hm (by norm_num)
private theorem exists_705 (hm : 705 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 705 :=
  absurd hm (by norm_num)
private theorem exists_706 (hm : 706 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 706 :=
  absurd hm (by norm_num)
private theorem exists_707 (hm : 707 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 707 :=
  absurd hm (by norm_num)
private theorem exists_708 (hm : 708 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 708 :=
  absurd hm (by norm_num)
private theorem exists_709 (hm : 709 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 709 :=
  absurd hm (by norm_num)
private theorem exists_710 (hm : 710 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 710 :=
  absurd hm (by norm_num)
private theorem exists_711 (hm : 711 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 711 :=
  absurd hm (by norm_num)
private theorem exists_712 (hm : 712 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 712 :=
  absurd hm (by norm_num)
private theorem exists_713 (hm : 713 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 713 :=
  absurd hm (by norm_num)
private theorem exists_714 (hm : 714 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 714 :=
  ⟨5, 709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_715 (hm : 715 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 715 :=
  absurd hm (by norm_num)
private theorem exists_716 (hm : 716 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 716 :=
  absurd hm (by norm_num)
private theorem exists_717 (hm : 717 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 717 :=
  absurd hm (by norm_num)
private theorem exists_718 (hm : 718 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 718 :=
  absurd hm (by norm_num)
private theorem exists_719 (hm : 719 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 719 :=
  absurd hm (by norm_num)
private theorem exists_720 (hm : 720 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 720 :=
  absurd hm (by norm_num)
private theorem exists_721 (hm : 721 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 721 :=
  absurd hm (by norm_num)
private theorem exists_722 (hm : 722 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 722 :=
  absurd hm (by norm_num)
private theorem exists_723 (hm : 723 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 723 :=
  absurd hm (by norm_num)
private theorem exists_724 (hm : 724 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 724 :=
  absurd hm (by norm_num)
private theorem exists_725 (hm : 725 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 725 :=
  absurd hm (by norm_num)
private theorem exists_726 (hm : 726 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 726 :=
  absurd hm (by norm_num)
private theorem exists_727 (hm : 727 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 727 :=
  absurd hm (by norm_num)
private theorem exists_728 (hm : 728 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 728 :=
  absurd hm (by norm_num)
private theorem exists_729 (hm : 729 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 729 :=
  absurd hm (by norm_num)
private theorem exists_730 (hm : 730 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 730 :=
  absurd hm (by norm_num)
private theorem exists_731 (hm : 731 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 731 :=
  absurd hm (by norm_num)
private theorem exists_732 (hm : 732 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 732 :=
  absurd hm (by norm_num)
private theorem exists_733 (hm : 733 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 733 :=
  absurd hm (by norm_num)
private theorem exists_734 (hm : 734 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 734 :=
  absurd hm (by norm_num)
private theorem exists_735 (hm : 735 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 735 :=
  absurd hm (by norm_num)
private theorem exists_736 (hm : 736 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 736 :=
  absurd hm (by norm_num)
private theorem exists_737 (hm : 737 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 737 :=
  absurd hm (by norm_num)
private theorem exists_738 (hm : 738 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 738 :=
  ⟨5, 733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_739 (hm : 739 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 739 :=
  absurd hm (by norm_num)
private theorem exists_740 (hm : 740 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 740 :=
  absurd hm (by norm_num)
private theorem exists_741 (hm : 741 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 741 :=
  absurd hm (by norm_num)
private theorem exists_742 (hm : 742 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 742 :=
  absurd hm (by norm_num)
private theorem exists_743 (hm : 743 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 743 :=
  absurd hm (by norm_num)
private theorem exists_744 (hm : 744 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 744 :=
  absurd hm (by norm_num)
private theorem exists_745 (hm : 745 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 745 :=
  absurd hm (by norm_num)
private theorem exists_746 (hm : 746 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 746 :=
  absurd hm (by norm_num)
private theorem exists_747 (hm : 747 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 747 :=
  absurd hm (by norm_num)
private theorem exists_748 (hm : 748 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 748 :=
  absurd hm (by norm_num)
private theorem exists_749 (hm : 749 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 749 :=
  absurd hm (by norm_num)
private theorem exists_750 (hm : 750 % 24 = 18) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 750 :=
  absurd hm (by norm_num)
private theorem exists_block_601_620 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 620) (hm : n % 24 = 18) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = n := by
  interval_cases n
  · exact exists_601 hm
  · exact exists_602 hm
  · exact exists_603 hm
  · exact exists_604 hm
  · exact exists_605 hm
  · exact exists_606 hm
  · exact exists_607 hm
  · exact exists_608 hm
  · exact exists_609 hm
  · exact exists_610 hm
  · exact exists_611 hm
  · exact exists_612 hm
  · exact exists_613 hm
  · exact exists_614 hm
  · exact exists_615 hm
  · exact exists_616 hm
  · exact exists_617 hm
  · exact exists_618 hm
  · exact exists_619 hm
  · exact exists_620 hm
private theorem exists_block_621_640 (n : ℕ) (hlo : 621 ≤ n) (hhi : n ≤ 640) (hm : n % 24 = 18) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = n := by
  interval_cases n
  · exact exists_621 hm
  · exact exists_622 hm
  · exact exists_623 hm
  · exact exists_624 hm
  · exact exists_625 hm
  · exact exists_626 hm
  · exact exists_627 hm
  · exact exists_628 hm
  · exact exists_629 hm
  · exact exists_630 hm
  · exact exists_631 hm
  · exact exists_632 hm
  · exact exists_633 hm
  · exact exists_634 hm
  · exact exists_635 hm
  · exact exists_636 hm
  · exact exists_637 hm
  · exact exists_638 hm
  · exact exists_639 hm
  · exact exists_640 hm
private theorem exists_block_641_660 (n : ℕ) (hlo : 641 ≤ n) (hhi : n ≤ 660) (hm : n % 24 = 18) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = n := by
  interval_cases n
  · exact exists_641 hm
  · exact exists_642 hm
  · exact exists_643 hm
  · exact exists_644 hm
  · exact exists_645 hm
  · exact exists_646 hm
  · exact exists_647 hm
  · exact exists_648 hm
  · exact exists_649 hm
  · exact exists_650 hm
  · exact exists_651 hm
  · exact exists_652 hm
  · exact exists_653 hm
  · exact exists_654 hm
  · exact exists_655 hm
  · exact exists_656 hm
  · exact exists_657 hm
  · exact exists_658 hm
  · exact exists_659 hm
  · exact exists_660 hm
private theorem exists_block_661_680 (n : ℕ) (hlo : 661 ≤ n) (hhi : n ≤ 680) (hm : n % 24 = 18) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = n := by
  interval_cases n
  · exact exists_661 hm
  · exact exists_662 hm
  · exact exists_663 hm
  · exact exists_664 hm
  · exact exists_665 hm
  · exact exists_666 hm
  · exact exists_667 hm
  · exact exists_668 hm
  · exact exists_669 hm
  · exact exists_670 hm
  · exact exists_671 hm
  · exact exists_672 hm
  · exact exists_673 hm
  · exact exists_674 hm
  · exact exists_675 hm
  · exact exists_676 hm
  · exact exists_677 hm
  · exact exists_678 hm
  · exact exists_679 hm
  · exact exists_680 hm
private theorem exists_block_681_700 (n : ℕ) (hlo : 681 ≤ n) (hhi : n ≤ 700) (hm : n % 24 = 18) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = n := by
  interval_cases n
  · exact exists_681 hm
  · exact exists_682 hm
  · exact exists_683 hm
  · exact exists_684 hm
  · exact exists_685 hm
  · exact exists_686 hm
  · exact exists_687 hm
  · exact exists_688 hm
  · exact exists_689 hm
  · exact exists_690 hm
  · exact exists_691 hm
  · exact exists_692 hm
  · exact exists_693 hm
  · exact exists_694 hm
  · exact exists_695 hm
  · exact exists_696 hm
  · exact exists_697 hm
  · exact exists_698 hm
  · exact exists_699 hm
  · exact exists_700 hm
private theorem exists_block_701_720 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 720) (hm : n % 24 = 18) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = n := by
  interval_cases n
  · exact exists_701 hm
  · exact exists_702 hm
  · exact exists_703 hm
  · exact exists_704 hm
  · exact exists_705 hm
  · exact exists_706 hm
  · exact exists_707 hm
  · exact exists_708 hm
  · exact exists_709 hm
  · exact exists_710 hm
  · exact exists_711 hm
  · exact exists_712 hm
  · exact exists_713 hm
  · exact exists_714 hm
  · exact exists_715 hm
  · exact exists_716 hm
  · exact exists_717 hm
  · exact exists_718 hm
  · exact exists_719 hm
  · exact exists_720 hm
private theorem exists_block_721_740 (n : ℕ) (hlo : 721 ≤ n) (hhi : n ≤ 740) (hm : n % 24 = 18) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = n := by
  interval_cases n
  · exact exists_721 hm
  · exact exists_722 hm
  · exact exists_723 hm
  · exact exists_724 hm
  · exact exists_725 hm
  · exact exists_726 hm
  · exact exists_727 hm
  · exact exists_728 hm
  · exact exists_729 hm
  · exact exists_730 hm
  · exact exists_731 hm
  · exact exists_732 hm
  · exact exists_733 hm
  · exact exists_734 hm
  · exact exists_735 hm
  · exact exists_736 hm
  · exact exists_737 hm
  · exact exists_738 hm
  · exact exists_739 hm
  · exact exists_740 hm
private theorem exists_block_741_750 (n : ℕ) (hlo : 741 ≤ n) (hhi : n ≤ 750) (hm : n % 24 = 18) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = n := by
  interval_cases n
  · exact exists_741 hm
  · exact exists_742 hm
  · exact exists_743 hm
  · exact exists_744 hm
  · exact exists_745 hm
  · exact exists_746 hm
  · exact exists_747 hm
  · exact exists_748 hm
  · exact exists_749 hm
  · exact exists_750 hm

private theorem exists_of_range (n : ℕ) (hn : 600 < n) (hN : n ≤ 750) (hm : n % 24 = 18) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = n := by
  rcases Nat.lt_or_ge n 621 with h621 | h621
  · exact exists_block_601_620 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h621) hm
  rcases Nat.lt_or_ge n 641 with h641 | h641
  · exact exists_block_621_640 n h621 (Nat.lt_succ_iff.mp h641) hm
  rcases Nat.lt_or_ge n 661 with h661 | h661
  · exact exists_block_641_660 n h641 (Nat.lt_succ_iff.mp h661) hm
  rcases Nat.lt_or_ge n 681 with h681 | h681
  · exact exists_block_661_680 n h661 (Nat.lt_succ_iff.mp h681) hm
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact exists_block_681_700 n h681 (Nat.lt_succ_iff.mp h701) hm
  rcases Nat.lt_or_ge n 721 with h721 | h721
  · exact exists_block_701_720 n h701 (Nat.lt_succ_iff.mp h721) hm
  rcases Nat.lt_or_ge n 741 with h741 | h741
  · exact exists_block_721_740 n h721 (Nat.lt_succ_iff.mp h741) hm
  exact exists_block_741_750 n h741 hN hm

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 750 → n % 24 = 18 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = n

def H2 : Prop :=
  ∀ n : ℕ, 750 < n → n % 24 = 18 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = n

theorem H1_holds : H1 := by
  intro n hn hN hm
  exact exists_of_range n hn hN hm

theorem main : H1 → H2 → OMA.R_oeis_a071636_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hl hm
  rcases Nat.lt_or_ge 750 n with h | h
  · exact h2 n h hm
  · exact h1 n hl h hm

end OMA.R_oeis_a071636_R1_H1_R1_H3_R1_H2_R1_H2_R1
