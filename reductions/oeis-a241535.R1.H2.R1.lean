import OMAReductions.R_oeis_a241535_R1
import Mathlib

/-
  Every even n with 600 < n ≤ 750 is a sum of two semiprimes.
  The leftover is every even semiprime n > 750.
-/

namespace OMA.R_oeis_a241535_R1_H2_R1

open OMA.S_oeis_a241535

private theorem exists_601 (he : Even 601) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 601 = a + b :=
  absurd he (by decide)
private theorem exists_602 (he : Even 602) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 602 = a + b :=
  ⟨21, 581, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨7, 83, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_603 (he : Even 603) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 603 = a + b :=
  absurd he (by decide)
private theorem exists_604 (he : Even 604) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 604 = a + b :=
  ⟨15, 589, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_605 (he : Even 605) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 605 = a + b :=
  absurd he (by decide)
private theorem exists_606 (he : Even 606) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 606 = a + b :=
  ⟨9, 597, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_607 (he : Even 607) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 607 = a + b :=
  absurd he (by decide)
private theorem exists_608 (he : Even 608) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 608 = a + b :=
  ⟨22, 586, ⟨2, 11, by norm_num, by norm_num, by norm_num⟩, ⟨2, 293, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_609 (he : Even 609) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 609 = a + b :=
  absurd he (by decide)
private theorem exists_610 (he : Even 610) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 610 = a + b :=
  ⟨21, 589, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_611 (he : Even 611) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 611 = a + b :=
  absurd he (by decide)
private theorem exists_612 (he : Even 612) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 612 = a + b :=
  ⟨15, 597, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_613 (he : Even 613) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 613 = a + b :=
  absurd he (by decide)
private theorem exists_614 (he : Even 614) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 614 = a + b :=
  ⟨25, 589, ⟨5, 5, by norm_num, by norm_num, by norm_num⟩, ⟨19, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_615 (he : Even 615) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 615 = a + b :=
  absurd he (by decide)
private theorem exists_616 (he : Even 616) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 616 = a + b :=
  ⟨25, 591, ⟨5, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 197, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_617 (he : Even 617) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 617 = a + b :=
  absurd he (by decide)
private theorem exists_618 (he : Even 618) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 618 = a + b :=
  ⟨4, 614, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 307, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_619 (he : Even 619) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 619 = a + b :=
  absurd he (by decide)
private theorem exists_620 (he : Even 620) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 620 = a + b :=
  ⟨6, 614, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 307, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_621 (he : Even 621) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 621 = a + b :=
  absurd he (by decide)
private theorem exists_622 (he : Even 622) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 622 = a + b :=
  ⟨25, 597, ⟨5, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 199, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_623 (he : Even 623) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 623 = a + b :=
  absurd he (by decide)
private theorem exists_624 (he : Even 624) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 624 = a + b :=
  ⟨10, 614, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 307, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_625 (he : Even 625) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 625 = a + b :=
  absurd he (by decide)
private theorem exists_626 (he : Even 626) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 626 = a + b :=
  ⟨4, 622, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 311, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_627 (he : Even 627) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 627 = a + b :=
  absurd he (by decide)
private theorem exists_628 (he : Even 628) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 628 = a + b :=
  ⟨6, 622, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 311, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_629 (he : Even 629) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 629 = a + b :=
  absurd he (by decide)
private theorem exists_630 (he : Even 630) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 630 = a + b :=
  ⟨4, 626, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 313, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_631 (he : Even 631) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 631 = a + b :=
  absurd he (by decide)
private theorem exists_632 (he : Even 632) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 632 = a + b :=
  ⟨6, 626, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 313, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_633 (he : Even 633) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 633 = a + b :=
  absurd he (by decide)
private theorem exists_634 (he : Even 634) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 634 = a + b :=
  ⟨51, 583, ⟨3, 17, by norm_num, by norm_num, by norm_num⟩, ⟨11, 53, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_635 (he : Even 635) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 635 = a + b :=
  absurd he (by decide)
private theorem exists_636 (he : Even 636) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 636 = a + b :=
  ⟨10, 626, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 313, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_637 (he : Even 637) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 637 = a + b :=
  absurd he (by decide)
private theorem exists_638 (he : Even 638) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 638 = a + b :=
  ⟨4, 634, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 317, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_639 (he : Even 639) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 639 = a + b :=
  absurd he (by decide)
private theorem exists_640 (he : Even 640) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 640 = a + b :=
  ⟨6, 634, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 317, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_641 (he : Even 641) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 641 = a + b :=
  absurd he (by decide)
private theorem exists_642 (he : Even 642) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 642 = a + b :=
  ⟨9, 633, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 211, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_643 (he : Even 643) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 643 = a + b :=
  absurd he (by decide)
private theorem exists_644 (he : Even 644) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 644 = a + b :=
  ⟨9, 635, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 127, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_645 (he : Even 645) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 645 = a + b :=
  absurd he (by decide)
private theorem exists_646 (he : Even 646) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 646 = a + b :=
  ⟨35, 611, ⟨5, 7, by norm_num, by norm_num, by norm_num⟩, ⟨13, 47, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_647 (he : Even 647) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 647 = a + b :=
  absurd he (by decide)
private theorem exists_648 (he : Even 648) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 648 = a + b :=
  ⟨14, 634, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 317, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_649 (he : Even 649) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 649 = a + b :=
  absurd he (by decide)
private theorem exists_650 (he : Even 650) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 650 = a + b :=
  ⟨15, 635, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨5, 127, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_651 (he : Even 651) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 651 = a + b :=
  absurd he (by decide)
private theorem exists_652 (he : Even 652) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 652 = a + b :=
  ⟨26, 626, ⟨2, 13, by norm_num, by norm_num, by norm_num⟩, ⟨2, 313, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_653 (he : Even 653) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 653 = a + b :=
  absurd he (by decide)
private theorem exists_654 (he : Even 654) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 654 = a + b :=
  ⟨21, 633, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨3, 211, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_655 (he : Even 655) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 655 = a + b :=
  absurd he (by decide)
private theorem exists_656 (he : Even 656) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 656 = a + b :=
  ⟨21, 635, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨5, 127, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_657 (he : Even 657) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 657 = a + b :=
  absurd he (by decide)
private theorem exists_658 (he : Even 658) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 658 = a + b :=
  ⟨9, 649, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨11, 59, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_659 (he : Even 659) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 659 = a + b :=
  absurd he (by decide)
private theorem exists_660 (he : Even 660) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 660 = a + b :=
  ⟨25, 635, ⟨5, 5, by norm_num, by norm_num, by norm_num⟩, ⟨5, 127, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_661 (he : Even 661) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 661 = a + b :=
  absurd he (by decide)
private theorem exists_662 (he : Even 662) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 662 = a + b :=
  ⟨33, 629, ⟨3, 11, by norm_num, by norm_num, by norm_num⟩, ⟨17, 37, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_663 (he : Even 663) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 663 = a + b :=
  absurd he (by decide)
private theorem exists_664 (he : Even 664) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 664 = a + b :=
  ⟨9, 655, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 131, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_665 (he : Even 665) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 665 = a + b :=
  absurd he (by decide)
private theorem exists_666 (he : Even 666) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 666 = a + b :=
  ⟨4, 662, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 331, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_667 (he : Even 667) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 667 = a + b :=
  absurd he (by decide)
private theorem exists_668 (he : Even 668) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 668 = a + b :=
  ⟨6, 662, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 331, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_669 (he : Even 669) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 669 = a + b :=
  absurd he (by decide)
private theorem exists_670 (he : Even 670) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 670 = a + b :=
  ⟨15, 655, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨5, 131, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_671 (he : Even 671) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 671 = a + b :=
  absurd he (by decide)
private theorem exists_672 (he : Even 672) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 672 = a + b :=
  ⟨10, 662, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 331, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_673 (he : Even 673) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 673 = a + b :=
  absurd he (by decide)
private theorem exists_674 (he : Even 674) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 674 = a + b :=
  ⟨25, 649, ⟨5, 5, by norm_num, by norm_num, by norm_num⟩, ⟨11, 59, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_675 (he : Even 675) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 675 = a + b :=
  absurd he (by decide)
private theorem exists_676 (he : Even 676) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 676 = a + b :=
  ⟨9, 667, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨23, 29, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_677 (he : Even 677) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 677 = a + b :=
  absurd he (by decide)
private theorem exists_678 (he : Even 678) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 678 = a + b :=
  ⟨4, 674, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 337, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_679 (he : Even 679) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 679 = a + b :=
  absurd he (by decide)
private theorem exists_680 (he : Even 680) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 680 = a + b :=
  ⟨6, 674, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 337, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_681 (he : Even 681) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 681 = a + b :=
  absurd he (by decide)
private theorem exists_682 (he : Even 682) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 682 = a + b :=
  ⟨15, 667, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨23, 29, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_683 (he : Even 683) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 683 = a + b :=
  absurd he (by decide)
private theorem exists_684 (he : Even 684) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 684 = a + b :=
  ⟨10, 674, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 337, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_685 (he : Even 685) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 685 = a + b :=
  absurd he (by decide)
private theorem exists_686 (he : Even 686) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 686 = a + b :=
  ⟨15, 671, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨11, 61, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_687 (he : Even 687) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 687 = a + b :=
  absurd he (by decide)
private theorem exists_688 (he : Even 688) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 688 = a + b :=
  ⟨9, 679, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨7, 97, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_689 (he : Even 689) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 689 = a + b :=
  absurd he (by decide)
private theorem exists_690 (he : Even 690) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 690 = a + b :=
  ⟨9, 681, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 227, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_691 (he : Even 691) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 691 = a + b :=
  absurd he (by decide)
private theorem exists_692 (he : Even 692) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 692 = a + b :=
  ⟨21, 671, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨11, 61, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_693 (he : Even 693) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 693 = a + b :=
  absurd he (by decide)
private theorem exists_694 (he : Even 694) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 694 = a + b :=
  ⟨9, 685, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨5, 137, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_695 (he : Even 695) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 695 = a + b :=
  absurd he (by decide)
private theorem exists_696 (he : Even 696) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 696 = a + b :=
  ⟨9, 687, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 229, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_697 (he : Even 697) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 697 = a + b :=
  absurd he (by decide)
private theorem exists_698 (he : Even 698) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 698 = a + b :=
  ⟨4, 694, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 347, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_699 (he : Even 699) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 699 = a + b :=
  absurd he (by decide)
private theorem exists_700 (he : Even 700) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 700 = a + b :=
  ⟨6, 694, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 347, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_701 (he : Even 701) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 701 = a + b :=
  absurd he (by decide)
private theorem exists_702 (he : Even 702) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 702 = a + b :=
  ⟨4, 698, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 349, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_703 (he : Even 703) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 703 = a + b :=
  absurd he (by decide)
private theorem exists_704 (he : Even 704) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 704 = a + b :=
  ⟨6, 698, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 349, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_705 (he : Even 705) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 705 = a + b :=
  absurd he (by decide)
private theorem exists_706 (he : Even 706) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 706 = a + b :=
  ⟨9, 697, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨17, 41, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_707 (he : Even 707) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 707 = a + b :=
  absurd he (by decide)
private theorem exists_708 (he : Even 708) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 708 = a + b :=
  ⟨9, 699, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 233, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_709 (he : Even 709) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 709 = a + b :=
  absurd he (by decide)
private theorem exists_710 (he : Even 710) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 710 = a + b :=
  ⟨4, 706, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 353, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_711 (he : Even 711) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 711 = a + b :=
  absurd he (by decide)
private theorem exists_712 (he : Even 712) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 712 = a + b :=
  ⟨6, 706, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 353, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_713 (he : Even 713) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 713 = a + b :=
  absurd he (by decide)
private theorem exists_714 (he : Even 714) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 714 = a + b :=
  ⟨15, 699, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨3, 233, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_715 (he : Even 715) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 715 = a + b :=
  absurd he (by decide)
private theorem exists_716 (he : Even 716) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 716 = a + b :=
  ⟨9, 707, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨7, 101, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_717 (he : Even 717) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 717 = a + b :=
  absurd he (by decide)
private theorem exists_718 (he : Even 718) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 718 = a + b :=
  ⟨15, 703, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨19, 37, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_719 (he : Even 719) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 719 = a + b :=
  absurd he (by decide)
private theorem exists_720 (he : Even 720) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 720 = a + b :=
  ⟨14, 706, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 353, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_721 (he : Even 721) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 721 = a + b :=
  absurd he (by decide)
private theorem exists_722 (he : Even 722) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 722 = a + b :=
  ⟨4, 718, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 359, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_723 (he : Even 723) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 723 = a + b :=
  absurd he (by decide)
private theorem exists_724 (he : Even 724) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 724 = a + b :=
  ⟨6, 718, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 359, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_725 (he : Even 725) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 725 = a + b :=
  absurd he (by decide)
private theorem exists_726 (he : Even 726) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 726 = a + b :=
  ⟨9, 717, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 239, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_727 (he : Even 727) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 727 = a + b :=
  absurd he (by decide)
private theorem exists_728 (he : Even 728) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 728 = a + b :=
  ⟨10, 718, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 359, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_729 (he : Even 729) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 729 = a + b :=
  absurd he (by decide)
private theorem exists_730 (he : Even 730) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 730 = a + b :=
  ⟨9, 721, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨7, 103, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_731 (he : Even 731) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 731 = a + b :=
  absurd he (by decide)
private theorem exists_732 (he : Even 732) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 732 = a + b :=
  ⟨9, 723, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨3, 241, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_733 (he : Even 733) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 733 = a + b :=
  absurd he (by decide)
private theorem exists_734 (he : Even 734) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 734 = a + b :=
  ⟨21, 713, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨23, 31, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_735 (he : Even 735) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 735 = a + b :=
  absurd he (by decide)
private theorem exists_736 (he : Even 736) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 736 = a + b :=
  ⟨15, 721, ⟨3, 5, by norm_num, by norm_num, by norm_num⟩, ⟨7, 103, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_737 (he : Even 737) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 737 = a + b :=
  absurd he (by decide)
private theorem exists_738 (he : Even 738) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 738 = a + b :=
  ⟨4, 734, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 367, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_739 (he : Even 739) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 739 = a + b :=
  absurd he (by decide)
private theorem exists_740 (he : Even 740) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 740 = a + b :=
  ⟨6, 734, ⟨2, 3, by norm_num, by norm_num, by norm_num⟩, ⟨2, 367, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_741 (he : Even 741) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 741 = a + b :=
  absurd he (by decide)
private theorem exists_742 (he : Even 742) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 742 = a + b :=
  ⟨21, 721, ⟨3, 7, by norm_num, by norm_num, by norm_num⟩, ⟨7, 103, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_743 (he : Even 743) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 743 = a + b :=
  absurd he (by decide)
private theorem exists_744 (he : Even 744) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 744 = a + b :=
  ⟨10, 734, ⟨2, 5, by norm_num, by norm_num, by norm_num⟩, ⟨2, 367, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_745 (he : Even 745) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 745 = a + b :=
  absurd he (by decide)
private theorem exists_746 (he : Even 746) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 746 = a + b :=
  ⟨9, 737, ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, ⟨11, 67, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_747 (he : Even 747) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 747 = a + b :=
  absurd he (by decide)
private theorem exists_748 (he : Even 748) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 748 = a + b :=
  ⟨14, 734, ⟨2, 7, by norm_num, by norm_num, by norm_num⟩, ⟨2, 367, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_749 (he : Even 749) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 749 = a + b :=
  absurd he (by decide)
private theorem exists_750 (he : Even 750) : ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ 750 = a + b :=
  ⟨4, 746, ⟨2, 2, by norm_num, by norm_num, by norm_num⟩, ⟨2, 373, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_block_601_620 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 620) (he : Even n) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ n = a + b := by
  interval_cases n
  · exact exists_601 he
  · exact exists_602 he
  · exact exists_603 he
  · exact exists_604 he
  · exact exists_605 he
  · exact exists_606 he
  · exact exists_607 he
  · exact exists_608 he
  · exact exists_609 he
  · exact exists_610 he
  · exact exists_611 he
  · exact exists_612 he
  · exact exists_613 he
  · exact exists_614 he
  · exact exists_615 he
  · exact exists_616 he
  · exact exists_617 he
  · exact exists_618 he
  · exact exists_619 he
  · exact exists_620 he
private theorem exists_block_621_640 (n : ℕ) (hlo : 621 ≤ n) (hhi : n ≤ 640) (he : Even n) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ n = a + b := by
  interval_cases n
  · exact exists_621 he
  · exact exists_622 he
  · exact exists_623 he
  · exact exists_624 he
  · exact exists_625 he
  · exact exists_626 he
  · exact exists_627 he
  · exact exists_628 he
  · exact exists_629 he
  · exact exists_630 he
  · exact exists_631 he
  · exact exists_632 he
  · exact exists_633 he
  · exact exists_634 he
  · exact exists_635 he
  · exact exists_636 he
  · exact exists_637 he
  · exact exists_638 he
  · exact exists_639 he
  · exact exists_640 he
private theorem exists_block_641_660 (n : ℕ) (hlo : 641 ≤ n) (hhi : n ≤ 660) (he : Even n) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ n = a + b := by
  interval_cases n
  · exact exists_641 he
  · exact exists_642 he
  · exact exists_643 he
  · exact exists_644 he
  · exact exists_645 he
  · exact exists_646 he
  · exact exists_647 he
  · exact exists_648 he
  · exact exists_649 he
  · exact exists_650 he
  · exact exists_651 he
  · exact exists_652 he
  · exact exists_653 he
  · exact exists_654 he
  · exact exists_655 he
  · exact exists_656 he
  · exact exists_657 he
  · exact exists_658 he
  · exact exists_659 he
  · exact exists_660 he
private theorem exists_block_661_680 (n : ℕ) (hlo : 661 ≤ n) (hhi : n ≤ 680) (he : Even n) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ n = a + b := by
  interval_cases n
  · exact exists_661 he
  · exact exists_662 he
  · exact exists_663 he
  · exact exists_664 he
  · exact exists_665 he
  · exact exists_666 he
  · exact exists_667 he
  · exact exists_668 he
  · exact exists_669 he
  · exact exists_670 he
  · exact exists_671 he
  · exact exists_672 he
  · exact exists_673 he
  · exact exists_674 he
  · exact exists_675 he
  · exact exists_676 he
  · exact exists_677 he
  · exact exists_678 he
  · exact exists_679 he
  · exact exists_680 he
private theorem exists_block_681_700 (n : ℕ) (hlo : 681 ≤ n) (hhi : n ≤ 700) (he : Even n) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ n = a + b := by
  interval_cases n
  · exact exists_681 he
  · exact exists_682 he
  · exact exists_683 he
  · exact exists_684 he
  · exact exists_685 he
  · exact exists_686 he
  · exact exists_687 he
  · exact exists_688 he
  · exact exists_689 he
  · exact exists_690 he
  · exact exists_691 he
  · exact exists_692 he
  · exact exists_693 he
  · exact exists_694 he
  · exact exists_695 he
  · exact exists_696 he
  · exact exists_697 he
  · exact exists_698 he
  · exact exists_699 he
  · exact exists_700 he
private theorem exists_block_701_720 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 720) (he : Even n) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ n = a + b := by
  interval_cases n
  · exact exists_701 he
  · exact exists_702 he
  · exact exists_703 he
  · exact exists_704 he
  · exact exists_705 he
  · exact exists_706 he
  · exact exists_707 he
  · exact exists_708 he
  · exact exists_709 he
  · exact exists_710 he
  · exact exists_711 he
  · exact exists_712 he
  · exact exists_713 he
  · exact exists_714 he
  · exact exists_715 he
  · exact exists_716 he
  · exact exists_717 he
  · exact exists_718 he
  · exact exists_719 he
  · exact exists_720 he
private theorem exists_block_721_740 (n : ℕ) (hlo : 721 ≤ n) (hhi : n ≤ 740) (he : Even n) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ n = a + b := by
  interval_cases n
  · exact exists_721 he
  · exact exists_722 he
  · exact exists_723 he
  · exact exists_724 he
  · exact exists_725 he
  · exact exists_726 he
  · exact exists_727 he
  · exact exists_728 he
  · exact exists_729 he
  · exact exists_730 he
  · exact exists_731 he
  · exact exists_732 he
  · exact exists_733 he
  · exact exists_734 he
  · exact exists_735 he
  · exact exists_736 he
  · exact exists_737 he
  · exact exists_738 he
  · exact exists_739 he
  · exact exists_740 he
private theorem exists_block_741_750 (n : ℕ) (hlo : 741 ≤ n) (hhi : n ≤ 750) (he : Even n) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ n = a + b := by
  interval_cases n
  · exact exists_741 he
  · exact exists_742 he
  · exact exists_743 he
  · exact exists_744 he
  · exact exists_745 he
  · exact exists_746 he
  · exact exists_747 he
  · exact exists_748 he
  · exact exists_749 he
  · exact exists_750 he

private theorem exists_of_range (n : ℕ) (hn : 600 < n) (hN : n ≤ 750) (he : Even n) :
    ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ n = a + b := by
  rcases Nat.lt_or_ge n 621 with h621 | h621
  · exact exists_block_601_620 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h621) he
  rcases Nat.lt_or_ge n 641 with h641 | h641
  · exact exists_block_621_640 n h621 (Nat.lt_succ_iff.mp h641) he
  rcases Nat.lt_or_ge n 661 with h661 | h661
  · exact exists_block_641_660 n h641 (Nat.lt_succ_iff.mp h661) he
  rcases Nat.lt_or_ge n 681 with h681 | h681
  · exact exists_block_661_680 n h661 (Nat.lt_succ_iff.mp h681) he
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact exists_block_681_700 n h681 (Nat.lt_succ_iff.mp h701) he
  rcases Nat.lt_or_ge n 721 with h721 | h721
  · exact exists_block_701_720 n h701 (Nat.lt_succ_iff.mp h721) he
  rcases Nat.lt_or_ge n 741 with h741 | h741
  · exact exists_block_721_740 n h721 (Nat.lt_succ_iff.mp h741) he
  exact exists_block_741_750 n h741 hN he

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 750 → IsSemiprime n → Even n → 22 < n → ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ n = a + b

def H2 : Prop :=
  ∀ n : ℕ, 750 < n → IsSemiprime n → Even n → 22 < n → ∃ a b : ℕ, IsSemiprime a ∧ IsSemiprime b ∧ n = a + b

theorem H1_holds : H1 := by
  intro n hn hN _ he _
  exact exists_of_range n hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a241535_R1.H2 := by
  intro h1 h2 n hn hs he h22
  rcases Nat.lt_or_ge 750 n with h | h
  · exact h2 n h hs he h22
  · exact h1 n hn h hs he h22

end OMA.R_oeis_a241535_R1_H2_R1
