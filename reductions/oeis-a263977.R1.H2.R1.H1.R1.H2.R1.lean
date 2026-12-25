import OMAReductions.R_oeis_a263977_R1_H2_R1_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a263977.R1.H2.R1.H1.R1 at d = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a263977_R1_H2_R1_H1_R1_H2_R1

private theorem exists_601 (he : Even 601) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((601 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_602 (he : Even 602) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((602 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 (he : Even 603) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((603 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_604 (he : Even 604) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((604 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 (he : Even 605) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((605 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_606 (he : Even 606) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((606 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 (he : Even 607) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((607 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_608 (he : Even 608) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((608 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 (he : Even 609) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((609 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_610 (he : Even 610) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((610 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 (he : Even 611) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((611 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_612 (he : Even 612) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((612 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 (he : Even 613) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((613 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_614 (he : Even 614) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((614 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 (he : Even 615) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((615 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_616 (he : Even 616) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((616 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 (he : Even 617) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((617 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_618 (he : Even 618) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((618 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 (he : Even 619) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((619 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_620 (he : Even 620) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((620 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 (he : Even 621) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((621 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_622 (he : Even 622) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((622 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 (he : Even 623) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((623 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_624 (he : Even 624) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((624 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_625 (he : Even 625) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((625 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_626 (he : Even 626) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((626 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 (he : Even 627) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((627 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_628 (he : Even 628) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((628 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 (he : Even 629) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((629 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_630 (he : Even 630) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((630 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 (he : Even 631) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((631 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_632 (he : Even 632) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((632 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 (he : Even 633) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((633 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_634 (he : Even 634) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((634 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 (he : Even 635) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((635 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_636 (he : Even 636) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((636 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 (he : Even 637) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((637 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_638 (he : Even 638) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((638 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 (he : Even 639) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((639 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_640 (he : Even 640) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((640 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_641 (he : Even 641) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((641 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_642 (he : Even 642) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((642 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 59, by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 (he : Even 643) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((643 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_644 (he : Even 644) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((644 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 (he : Even 645) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((645 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_646 (he : Even 646) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((646 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 (he : Even 647) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((647 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_648 (he : Even 648) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((648 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_649 (he : Even 649) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((649 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_650 (he : Even 650) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((650 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_651 (he : Even 651) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((651 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_652 (he : Even 652) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((652 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_653 (he : Even 653) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((653 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_654 (he : Even 654) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((654 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_655 (he : Even 655) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((655 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_656 (he : Even 656) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((656 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_657 (he : Even 657) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((657 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_658 (he : Even 658) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((658 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_659 (he : Even 659) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((659 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_660 (he : Even 660) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((660 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_661 (he : Even 661) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((661 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_662 (he : Even 662) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((662 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 61, by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 (he : Even 663) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((663 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_664 (he : Even 664) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((664 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_665 (he : Even 665) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((665 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_666 (he : Even 666) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((666 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_667 (he : Even 667) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((667 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_668 (he : Even 668) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((668 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 (he : Even 669) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((669 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_670 (he : Even 670) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((670 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_671 (he : Even 671) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((671 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_672 (he : Even 672) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((672 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_673 (he : Even 673) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((673 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_674 (he : Even 674) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((674 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_675 (he : Even 675) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((675 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_676 (he : Even 676) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((676 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_677 (he : Even 677) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((677 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_678 (he : Even 678) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((678 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_679 (he : Even 679) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((679 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_680 (he : Even 680) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((680 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_681 (he : Even 681) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((681 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_682 (he : Even 682) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((682 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_683 (he : Even 683) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((683 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_684 (he : Even 684) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((684 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_685 (he : Even 685) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((685 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_686 (he : Even 686) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((686 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_687 (he : Even 687) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((687 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_688 (he : Even 688) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((688 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_689 (he : Even 689) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((689 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_690 (he : Even 690) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((690 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_691 (he : Even 691) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((691 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_692 (he : Even 692) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((692 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_693 (he : Even 693) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((693 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_694 (he : Even 694) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((694 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_695 (he : Even 695) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((695 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_696 (he : Even 696) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((696 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_697 (he : Even 697) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((697 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_698 (he : Even 698) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((698 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_699 (he : Even 699) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((699 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_700 (he : Even 700) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((700 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_701 (he : Even 701) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((701 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_702 (he : Even 702) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((702 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_703 (he : Even 703) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((703 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_704 (he : Even 704) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((704 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_705 (he : Even 705) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((705 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_706 (he : Even 706) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((706 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_707 (he : Even 707) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((707 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_708 (he : Even 708) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((708 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_709 (he : Even 709) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((709 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_710 (he : Even 710) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((710 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_711 (he : Even 711) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((711 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_712 (he : Even 712) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((712 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_713 (he : Even 713) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((713 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_714 (he : Even 714) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((714 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_715 (he : Even 715) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((715 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_716 (he : Even 716) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((716 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_717 (he : Even 717) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((717 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_718 (he : Even 718) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((718 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_719 (he : Even 719) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((719 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_720 (he : Even 720) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((720 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_721 (he : Even 721) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((721 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_722 (he : Even 722) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((722 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_723 (he : Even 723) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((723 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_724 (he : Even 724) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((724 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_725 (he : Even 725) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((725 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_726 (he : Even 726) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((726 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_727 (he : Even 727) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((727 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_728 (he : Even 728) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((728 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_729 (he : Even 729) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((729 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_730 (he : Even 730) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((730 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_731 (he : Even 731) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((731 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_732 (he : Even 732) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((732 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_733 (he : Even 733) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((733 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_734 (he : Even 734) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((734 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_735 (he : Even 735) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((735 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_736 (he : Even 736) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((736 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_737 (he : Even 737) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((737 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_738 (he : Even 738) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((738 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_739 (he : Even 739) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((739 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_740 (he : Even 740) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((740 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_741 (he : Even 741) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((741 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_742 (he : Even 742) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((742 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_743 (he : Even 743) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((743 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_744 (he : Even 744) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((744 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_745 (he : Even 745) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((745 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_746 (he : Even 746) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((746 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_747 (he : Even 747) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((747 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_748 (he : Even 748) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((748 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_749 (he : Even 749) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((749 * t) ^ 2 + p ^ 2).Prime :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_750 (he : Even 750) : ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((750 * t) ^ 2 + p ^ 2).Prime :=
  ⟨2, 37, by norm_num, by norm_num, by norm_num⟩

private theorem block_601_625 (d : ℕ) (hlo : 601 ≤ d) (hhi : d ≤ 625) (h0 : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
  · exact exists_601 h0
  · exact exists_602 h0
  · exact exists_603 h0
  · exact exists_604 h0
  · exact exists_605 h0
  · exact exists_606 h0
  · exact exists_607 h0
  · exact exists_608 h0
  · exact exists_609 h0
  · exact exists_610 h0
  · exact exists_611 h0
  · exact exists_612 h0
  · exact exists_613 h0
  · exact exists_614 h0
  · exact exists_615 h0
  · exact exists_616 h0
  · exact exists_617 h0
  · exact exists_618 h0
  · exact exists_619 h0
  · exact exists_620 h0
  · exact exists_621 h0
  · exact exists_622 h0
  · exact exists_623 h0
  · exact exists_624 h0
  · exact exists_625 h0
private theorem block_626_650 (d : ℕ) (hlo : 626 ≤ d) (hhi : d ≤ 650) (h0 : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
  · exact exists_626 h0
  · exact exists_627 h0
  · exact exists_628 h0
  · exact exists_629 h0
  · exact exists_630 h0
  · exact exists_631 h0
  · exact exists_632 h0
  · exact exists_633 h0
  · exact exists_634 h0
  · exact exists_635 h0
  · exact exists_636 h0
  · exact exists_637 h0
  · exact exists_638 h0
  · exact exists_639 h0
  · exact exists_640 h0
  · exact exists_641 h0
  · exact exists_642 h0
  · exact exists_643 h0
  · exact exists_644 h0
  · exact exists_645 h0
  · exact exists_646 h0
  · exact exists_647 h0
  · exact exists_648 h0
  · exact exists_649 h0
  · exact exists_650 h0
private theorem block_651_675 (d : ℕ) (hlo : 651 ≤ d) (hhi : d ≤ 675) (h0 : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
  · exact exists_651 h0
  · exact exists_652 h0
  · exact exists_653 h0
  · exact exists_654 h0
  · exact exists_655 h0
  · exact exists_656 h0
  · exact exists_657 h0
  · exact exists_658 h0
  · exact exists_659 h0
  · exact exists_660 h0
  · exact exists_661 h0
  · exact exists_662 h0
  · exact exists_663 h0
  · exact exists_664 h0
  · exact exists_665 h0
  · exact exists_666 h0
  · exact exists_667 h0
  · exact exists_668 h0
  · exact exists_669 h0
  · exact exists_670 h0
  · exact exists_671 h0
  · exact exists_672 h0
  · exact exists_673 h0
  · exact exists_674 h0
  · exact exists_675 h0
private theorem block_676_700 (d : ℕ) (hlo : 676 ≤ d) (hhi : d ≤ 700) (h0 : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
  · exact exists_676 h0
  · exact exists_677 h0
  · exact exists_678 h0
  · exact exists_679 h0
  · exact exists_680 h0
  · exact exists_681 h0
  · exact exists_682 h0
  · exact exists_683 h0
  · exact exists_684 h0
  · exact exists_685 h0
  · exact exists_686 h0
  · exact exists_687 h0
  · exact exists_688 h0
  · exact exists_689 h0
  · exact exists_690 h0
  · exact exists_691 h0
  · exact exists_692 h0
  · exact exists_693 h0
  · exact exists_694 h0
  · exact exists_695 h0
  · exact exists_696 h0
  · exact exists_697 h0
  · exact exists_698 h0
  · exact exists_699 h0
  · exact exists_700 h0
private theorem block_701_725 (d : ℕ) (hlo : 701 ≤ d) (hhi : d ≤ 725) (h0 : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
  · exact exists_701 h0
  · exact exists_702 h0
  · exact exists_703 h0
  · exact exists_704 h0
  · exact exists_705 h0
  · exact exists_706 h0
  · exact exists_707 h0
  · exact exists_708 h0
  · exact exists_709 h0
  · exact exists_710 h0
  · exact exists_711 h0
  · exact exists_712 h0
  · exact exists_713 h0
  · exact exists_714 h0
  · exact exists_715 h0
  · exact exists_716 h0
  · exact exists_717 h0
  · exact exists_718 h0
  · exact exists_719 h0
  · exact exists_720 h0
  · exact exists_721 h0
  · exact exists_722 h0
  · exact exists_723 h0
  · exact exists_724 h0
  · exact exists_725 h0
private theorem block_726_750 (d : ℕ) (hlo : 726 ≤ d) (hhi : d ≤ 750) (h0 : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  interval_cases d
  · exact exists_726 h0
  · exact exists_727 h0
  · exact exists_728 h0
  · exact exists_729 h0
  · exact exists_730 h0
  · exact exists_731 h0
  · exact exists_732 h0
  · exact exists_733 h0
  · exact exists_734 h0
  · exact exists_735 h0
  · exact exists_736 h0
  · exact exists_737 h0
  · exact exists_738 h0
  · exact exists_739 h0
  · exact exists_740 h0
  · exact exists_741 h0
  · exact exists_742 h0
  · exact exists_743 h0
  · exact exists_744 h0
  · exact exists_745 h0
  · exact exists_746 h0
  · exact exists_747 h0
  · exact exists_748 h0
  · exact exists_749 h0
  · exact exists_750 h0

private theorem of_range (d : ℕ) (hlo : 601 ≤ d) (hN : d ≤ 750) (h0 : Even d) :
    ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime := by
  rcases Nat.lt_or_ge d 626 with h626 | h626
  · exact block_601_625 d hlo (Nat.lt_succ_iff.mp h626) h0
  rcases Nat.lt_or_ge d 651 with h651 | h651
  · exact block_626_650 d h626 (Nat.lt_succ_iff.mp h651) h0
  rcases Nat.lt_or_ge d 676 with h676 | h676
  · exact block_651_675 d h651 (Nat.lt_succ_iff.mp h676) h0
  rcases Nat.lt_or_ge d 701 with h701 | h701
  · exact block_676_700 d h676 (Nat.lt_succ_iff.mp h701) h0
  rcases Nat.lt_or_ge d 726 with h726 | h726
  · exact block_701_725 d h701 (Nat.lt_succ_iff.mp h726) h0
  exact block_726_750 d h726 hN h0

def H1 : Prop := ∀ d : ℕ, 600 < d → d ≤ 750 → Even d → ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime

def H2 : Prop := ∀ d : ℕ, 750 < d → Even d → ∃ t p : ℕ, 1 < t ∧ p.Prime ∧ ((d * t) ^ 2 + p ^ 2).Prime

theorem H1_holds : H1 := by
  intro d hlo hhi h0
  have hl : 601 ≤ d := by omega
  exact of_range d hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a263977_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 d hlo a0
  by_cases hle : d ≤ 750
  · exact h1 d hlo hle a0
  · exact h2 d (by omega) a0

end OMA.R_oeis_a263977_R1_H2_R1_H1_R1_H2_R1
