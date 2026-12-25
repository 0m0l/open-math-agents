import OMAReductions.R_oeis_a271778_R1_H2_R1_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a271778.R1.H2.R1.H1.R1 at n = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a271778_R1_H2_R1_H1_R1_H2_R1

private theorem exists_601 (ho : 601 % 2 = 1) :
    ∃ x y z w : ℕ, 601 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 8, 23, 2, by norm_num, ⟨53, by norm_num⟩⟩
private theorem exists_602 (ho : 602 % 2 = 1) :
    ∃ x y z w : ℕ, 602 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_603 (ho : 603 % 2 = 1) :
    ∃ x y z w : ℕ, 603 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 3, 21, 12, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_604 (ho : 604 % 2 = 1) :
    ∃ x y z w : ℕ, 604 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_605 (ho : 605 % 2 = 1) :
    ∃ x y z w : ℕ, 605 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 22, 0, 11, by norm_num, ⟨22, by norm_num⟩⟩
private theorem exists_606 (ho : 606 % 2 = 1) :
    ∃ x y z w : ℕ, 606 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_607 (ho : 607 % 2 = 1) :
    ∃ x y z w : ℕ, 607 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 17, 17, 5, by norm_num, ⟨46, by norm_num⟩⟩
private theorem exists_608 (ho : 608 % 2 = 1) :
    ∃ x y z w : ℕ, 608 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_609 (ho : 609 % 2 = 1) :
    ∃ x y z w : ℕ, 609 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 22, 11, 2, by norm_num, ⟨45, by norm_num⟩⟩
private theorem exists_610 (ho : 610 % 2 = 1) :
    ∃ x y z w : ℕ, 610 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_611 (ho : 611 % 2 = 1) :
    ∃ x y z w : ℕ, 611 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 13, 21, 1, by norm_num, ⟨52, by norm_num⟩⟩
private theorem exists_612 (ho : 612 % 2 = 1) :
    ∃ x y z w : ℕ, 612 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_613 (ho : 613 % 2 = 1) :
    ∃ x y z w : ℕ, 613 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 14, 14, 14, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_614 (ho : 614 % 2 = 1) :
    ∃ x y z w : ℕ, 614 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_615 (ho : 615 % 2 = 1) :
    ∃ x y z w : ℕ, 615 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 17, 17, 6, by norm_num, ⟨45, by norm_num⟩⟩
private theorem exists_616 (ho : 616 % 2 = 1) :
    ∃ x y z w : ℕ, 616 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_617 (ho : 617 % 2 = 1) :
    ∃ x y z w : ℕ, 617 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 8, 18, 15, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_618 (ho : 618 % 2 = 1) :
    ∃ x y z w : ℕ, 618 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_619 (ho : 619 % 2 = 1) :
    ∃ x y z w : ℕ, 619 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 21, 3, 13, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_620 (ho : 620 % 2 = 1) :
    ∃ x y z w : ℕ, 620 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_621 (ho : 621 % 2 = 1) :
    ∃ x y z w : ℕ, 621 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 6, 24, 3, by norm_num, ⟨54, by norm_num⟩⟩
private theorem exists_622 (ho : 622 % 2 = 1) :
    ∃ x y z w : ℕ, 622 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_623 (ho : 623 % 2 = 1) :
    ∃ x y z w : ℕ, 623 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 21, 2, 13, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_624 (ho : 624 % 2 = 1) :
    ∃ x y z w : ℕ, 624 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_625 (ho : 625 % 2 = 1) :
    ∃ x y z w : ℕ, 625 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 16, 13, 14, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_626 (ho : 626 % 2 = 1) :
    ∃ x y z w : ℕ, 626 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_627 (ho : 627 % 2 = 1) :
    ∃ x y z w : ℕ, 627 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 21, 8, 11, by norm_num, ⟨26, by norm_num⟩⟩
private theorem exists_628 (ho : 628 % 2 = 1) :
    ∃ x y z w : ℕ, 628 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_629 (ho : 629 % 2 = 1) :
    ∃ x y z w : ℕ, 629 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 2, 24, 7, by norm_num, ⟨50, by norm_num⟩⟩
private theorem exists_630 (ho : 630 % 2 = 1) :
    ∃ x y z w : ℕ, 630 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_631 (ho : 631 % 2 = 1) :
    ∃ x y z w : ℕ, 631 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 1, 23, 10, by norm_num, ⟨43, by norm_num⟩⟩
private theorem exists_632 (ho : 632 % 2 = 1) :
    ∃ x y z w : ℕ, 632 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_633 (ho : 633 % 2 = 1) :
    ∃ x y z w : ℕ, 633 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 0, 23, 10, by norm_num, ⟨43, by norm_num⟩⟩
private theorem exists_634 (ho : 634 % 2 = 1) :
    ∃ x y z w : ℕ, 634 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_635 (ho : 635 % 2 = 1) :
    ∃ x y z w : ℕ, 635 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 17, 15, 11, by norm_num, ⟨32, by norm_num⟩⟩
private theorem exists_636 (ho : 636 % 2 = 1) :
    ∃ x y z w : ℕ, 636 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_637 (ho : 637 % 2 = 1) :
    ∃ x y z w : ℕ, 637 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 24, 3, 4, by norm_num, ⟨41, by norm_num⟩⟩
private theorem exists_638 (ho : 638 % 2 = 1) :
    ∃ x y z w : ℕ, 638 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_639 (ho : 639 % 2 = 1) :
    ∃ x y z w : ℕ, 639 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 15, 17, 11, by norm_num, ⟨34, by norm_num⟩⟩
private theorem exists_640 (ho : 640 % 2 = 1) :
    ∃ x y z w : ℕ, 640 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_641 (ho : 641 % 2 = 1) :
    ∃ x y z w : ℕ, 641 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 18, 11, 14, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_642 (ho : 642 % 2 = 1) :
    ∃ x y z w : ℕ, 642 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_643 (ho : 643 % 2 = 1) :
    ∃ x y z w : ℕ, 643 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 1, 25, 1, by norm_num, ⟨56, by norm_num⟩⟩
private theorem exists_644 (ho : 644 % 2 = 1) :
    ∃ x y z w : ℕ, 644 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_645 (ho : 645 % 2 = 1) :
    ∃ x y z w : ℕ, 645 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 24, 1, 8, by norm_num, ⟨35, by norm_num⟩⟩
private theorem exists_646 (ho : 646 % 2 = 1) :
    ∃ x y z w : ℕ, 646 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_647 (ho : 647 % 2 = 1) :
    ∃ x y z w : ℕ, 647 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 9, 23, 6, by norm_num, ⟨51, by norm_num⟩⟩
private theorem exists_648 (ho : 648 % 2 = 1) :
    ∃ x y z w : ℕ, 648 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_649 (ho : 649 % 2 = 1) :
    ∃ x y z w : ℕ, 649 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 10, 22, 8, by norm_num, ⟨47, by norm_num⟩⟩
private theorem exists_650 (ho : 650 % 2 = 1) :
    ∃ x y z w : ℕ, 650 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_651 (ho : 651 % 2 = 1) :
    ∃ x y z w : ℕ, 651 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 3, 25, 4, by norm_num, ⟨55, by norm_num⟩⟩
private theorem exists_652 (ho : 652 % 2 = 1) :
    ∃ x y z w : ℕ, 652 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_653 (ho : 653 % 2 = 1) :
    ∃ x y z w : ℕ, 653 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 22, 0, 13, by norm_num, ⟨10, by norm_num⟩⟩
private theorem exists_654 (ho : 654 % 2 = 1) :
    ∃ x y z w : ℕ, 654 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_655 (ho : 655 % 2 = 1) :
    ∃ x y z w : ℕ, 655 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 7, 22, 11, by norm_num, ⟨40, by norm_num⟩⟩
private theorem exists_656 (ho : 656 % 2 = 1) :
    ∃ x y z w : ℕ, 656 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_657 (ho : 657 % 2 = 1) :
    ∃ x y z w : ℕ, 657 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 18, 18, 0, by norm_num, ⟨51, by norm_num⟩⟩
private theorem exists_658 (ho : 658 % 2 = 1) :
    ∃ x y z w : ℕ, 658 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_659 (ho : 659 % 2 = 1) :
    ∃ x y z w : ℕ, 659 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 23, 9, 7, by norm_num, ⟨40, by norm_num⟩⟩
private theorem exists_660 (ho : 660 % 2 = 1) :
    ∃ x y z w : ℕ, 660 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_661 (ho : 661 % 2 = 1) :
    ∃ x y z w : ℕ, 661 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 8, 20, 14, by norm_num, ⟨25, by norm_num⟩⟩
private theorem exists_662 (ho : 662 % 2 = 1) :
    ∃ x y z w : ℕ, 662 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_663 (ho : 663 % 2 = 1) :
    ∃ x y z w : ℕ, 663 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 9, 23, 7, by norm_num, ⟨50, by norm_num⟩⟩
private theorem exists_664 (ho : 664 % 2 = 1) :
    ∃ x y z w : ℕ, 664 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_665 (ho : 665 % 2 = 1) :
    ∃ x y z w : ℕ, 665 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨9, 18, 14, 8, by norm_num, ⟨39, by norm_num⟩⟩
private theorem exists_666 (ho : 666 % 2 = 1) :
    ∃ x y z w : ℕ, 666 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_667 (ho : 667 % 2 = 1) :
    ∃ x y z w : ℕ, 667 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 19, 17, 4, by norm_num, ⟨49, by norm_num⟩⟩
private theorem exists_668 (ho : 668 % 2 = 1) :
    ∃ x y z w : ℕ, 668 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_669 (ho : 669 % 2 = 1) :
    ∃ x y z w : ℕ, 669 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 22, 5, 12, by norm_num, ⟨21, by norm_num⟩⟩
private theorem exists_670 (ho : 670 % 2 = 1) :
    ∃ x y z w : ℕ, 670 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_671 (ho : 671 % 2 = 1) :
    ∃ x y z w : ℕ, 671 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 13, 18, 13, by norm_num, ⟨28, by norm_num⟩⟩
private theorem exists_672 (ho : 672 % 2 = 1) :
    ∃ x y z w : ℕ, 672 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_673 (ho : 673 % 2 = 1) :
    ∃ x y z w : ℕ, 673 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 4, 20, 16, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_674 (ho : 674 % 2 = 1) :
    ∃ x y z w : ℕ, 674 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_675 (ho : 675 % 2 = 1) :
    ∃ x y z w : ℕ, 675 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 15, 15, 15, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_676 (ho : 676 % 2 = 1) :
    ∃ x y z w : ℕ, 676 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_677 (ho : 677 % 2 = 1) :
    ∃ x y z w : ℕ, 677 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 6, 20, 15, by norm_num, ⟨18, by norm_num⟩⟩
private theorem exists_678 (ho : 678 % 2 = 1) :
    ∃ x y z w : ℕ, 678 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_679 (ho : 679 % 2 = 1) :
    ∃ x y z w : ℕ, 679 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 19, 11, 14, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_680 (ho : 680 % 2 = 1) :
    ∃ x y z w : ℕ, 680 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_681 (ho : 681 % 2 = 1) :
    ∃ x y z w : ℕ, 681 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 4, 20, 16, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_682 (ho : 682 % 2 = 1) :
    ∃ x y z w : ℕ, 682 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_683 (ho : 683 % 2 = 1) :
    ∃ x y z w : ℕ, 683 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 11, 21, 11, by norm_num, ⟨40, by norm_num⟩⟩
private theorem exists_684 (ho : 684 % 2 = 1) :
    ∃ x y z w : ℕ, 684 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_685 (ho : 685 % 2 = 1) :
    ∃ x y z w : ℕ, 685 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 22, 14, 2, by norm_num, ⟨49, by norm_num⟩⟩
private theorem exists_686 (ho : 686 % 2 = 1) :
    ∃ x y z w : ℕ, 686 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_687 (ho : 687 % 2 = 1) :
    ∃ x y z w : ℕ, 687 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 15, 19, 10, by norm_num, ⟨41, by norm_num⟩⟩
private theorem exists_688 (ho : 688 % 2 = 1) :
    ∃ x y z w : ℕ, 688 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_689 (ho : 689 % 2 = 1) :
    ∃ x y z w : ℕ, 689 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨11, 18, 10, 12, by norm_num, ⟨21, by norm_num⟩⟩
private theorem exists_690 (ho : 690 % 2 = 1) :
    ∃ x y z w : ℕ, 690 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_691 (ho : 691 % 2 = 1) :
    ∃ x y z w : ℕ, 691 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 25, 1, 8, by norm_num, ⟨37, by norm_num⟩⟩
private theorem exists_692 (ho : 692 % 2 = 1) :
    ∃ x y z w : ℕ, 692 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_693 (ho : 693 % 2 = 1) :
    ∃ x y z w : ℕ, 693 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 26, 2, 2, by norm_num, ⟨45, by norm_num⟩⟩
private theorem exists_694 (ho : 694 % 2 = 1) :
    ∃ x y z w : ℕ, 694 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_695 (ho : 695 % 2 = 1) :
    ∃ x y z w : ℕ, 695 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 5, 21, 15, by norm_num, ⟨22, by norm_num⟩⟩
private theorem exists_696 (ho : 696 % 2 = 1) :
    ∃ x y z w : ℕ, 696 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_697 (ho : 697 % 2 = 1) :
    ∃ x y z w : ℕ, 697 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 12, 18, 15, by norm_num, ⟨16, by norm_num⟩⟩
private theorem exists_698 (ho : 698 % 2 = 1) :
    ∃ x y z w : ℕ, 698 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_699 (ho : 699 % 2 = 1) :
    ∃ x y z w : ℕ, 699 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 1, 23, 13, by norm_num, ⟨36, by norm_num⟩⟩
private theorem exists_700 (ho : 700 % 2 = 1) :
    ∃ x y z w : ℕ, 700 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_701 (ho : 701 % 2 = 1) :
    ∃ x y z w : ℕ, 701 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 2, 21, 16, by norm_num, ⟨13, by norm_num⟩⟩
private theorem exists_702 (ho : 702 % 2 = 1) :
    ∃ x y z w : ℕ, 702 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_703 (ho : 703 % 2 = 1) :
    ∃ x y z w : ℕ, 703 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 23, 2, 13, by norm_num, ⟨16, by norm_num⟩⟩
private theorem exists_704 (ho : 704 % 2 = 1) :
    ∃ x y z w : ℕ, 704 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_705 (ho : 705 % 2 = 1) :
    ∃ x y z w : ℕ, 705 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 22, 5, 14, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_706 (ho : 706 % 2 = 1) :
    ∃ x y z w : ℕ, 706 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_707 (ho : 707 % 2 = 1) :
    ∃ x y z w : ℕ, 707 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 1, 21, 16, by norm_num, ⟨13, by norm_num⟩⟩
private theorem exists_708 (ho : 708 % 2 = 1) :
    ∃ x y z w : ℕ, 708 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_709 (ho : 709 % 2 = 1) :
    ∃ x y z w : ℕ, 709 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 18, 15, 12, by norm_num, ⟨31, by norm_num⟩⟩
private theorem exists_710 (ho : 710 % 2 = 1) :
    ∃ x y z w : ℕ, 710 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_711 (ho : 711 % 2 = 1) :
    ∃ x y z w : ℕ, 711 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 21, 13, 10, by norm_num, ⟨37, by norm_num⟩⟩
private theorem exists_712 (ho : 712 % 2 = 1) :
    ∃ x y z w : ℕ, 712 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_713 (ho : 713 % 2 = 1) :
    ∃ x y z w : ℕ, 713 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 26, 6, 0, by norm_num, ⟨47, by norm_num⟩⟩
private theorem exists_714 (ho : 714 % 2 = 1) :
    ∃ x y z w : ℕ, 714 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_715 (ho : 715 % 2 = 1) :
    ∃ x y z w : ℕ, 715 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 13, 23, 4, by norm_num, ⟨55, by norm_num⟩⟩
private theorem exists_716 (ho : 716 % 2 = 1) :
    ∃ x y z w : ℕ, 716 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_717 (ho : 717 % 2 = 1) :
    ∃ x y z w : ℕ, 717 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 26, 5, 4, by norm_num, ⟨45, by norm_num⟩⟩
private theorem exists_718 (ho : 718 % 2 = 1) :
    ∃ x y z w : ℕ, 718 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_719 (ho : 719 % 2 = 1) :
    ∃ x y z w : ℕ, 719 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 17, 15, 13, by norm_num, ⟨26, by norm_num⟩⟩
private theorem exists_720 (ho : 720 % 2 = 1) :
    ∃ x y z w : ℕ, 720 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_721 (ho : 721 % 2 = 1) :
    ∃ x y z w : ℕ, 721 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 22, 5, 14, by norm_num, ⟨5, by norm_num⟩⟩
private theorem exists_722 (ho : 722 % 2 = 1) :
    ∃ x y z w : ℕ, 722 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_723 (ho : 723 % 2 = 1) :
    ∃ x y z w : ℕ, 723 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 19, 17, 8, by norm_num, ⟨45, by norm_num⟩⟩
private theorem exists_724 (ho : 724 % 2 = 1) :
    ∃ x y z w : ℕ, 724 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_725 (ho : 725 % 2 = 1) :
    ∃ x y z w : ℕ, 725 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 20, 15, 8, by norm_num, ⟨43, by norm_num⟩⟩
private theorem exists_726 (ho : 726 % 2 = 1) :
    ∃ x y z w : ℕ, 726 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_727 (ho : 727 % 2 = 1) :
    ∃ x y z w : ℕ, 727 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 19, 13, 14, by norm_num, ⟨19, by norm_num⟩⟩
private theorem exists_728 (ho : 728 % 2 = 1) :
    ∃ x y z w : ℕ, 728 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_729 (ho : 729 % 2 = 1) :
    ∃ x y z w : ℕ, 729 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 2, 23, 14, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_730 (ho : 730 % 2 = 1) :
    ∃ x y z w : ℕ, 730 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_731 (ho : 731 % 2 = 1) :
    ∃ x y z w : ℕ, 731 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 21, 11, 13, by norm_num, ⟨24, by norm_num⟩⟩
private theorem exists_732 (ho : 732 % 2 = 1) :
    ∃ x y z w : ℕ, 732 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_733 (ho : 733 % 2 = 1) :
    ∃ x y z w : ℕ, 733 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 24, 3, 12, by norm_num, ⟨25, by norm_num⟩⟩
private theorem exists_734 (ho : 734 % 2 = 1) :
    ∃ x y z w : ℕ, 734 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_735 (ho : 735 % 2 = 1) :
    ∃ x y z w : ℕ, 735 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 25, 10, 3, by norm_num, ⟨48, by norm_num⟩⟩
private theorem exists_736 (ho : 736 % 2 = 1) :
    ∃ x y z w : ℕ, 736 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_737 (ho : 737 % 2 = 1) :
    ∃ x y z w : ℕ, 737 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 24, 5, 10, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_738 (ho : 738 % 2 = 1) :
    ∃ x y z w : ℕ, 738 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_739 (ho : 739 % 2 = 1) :
    ∃ x y z w : ℕ, 739 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 11, 19, 16, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_740 (ho : 740 % 2 = 1) :
    ∃ x y z w : ℕ, 740 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_741 (ho : 741 % 2 = 1) :
    ∃ x y z w : ℕ, 741 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 26, 1, 8, by norm_num, ⟨39, by norm_num⟩⟩
private theorem exists_742 (ho : 742 % 2 = 1) :
    ∃ x y z w : ℕ, 742 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_743 (ho : 743 % 2 = 1) :
    ∃ x y z w : ℕ, 743 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 15, 17, 15, by norm_num, ⟨18, by norm_num⟩⟩
private theorem exists_744 (ho : 744 % 2 = 1) :
    ∃ x y z w : ℕ, 744 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_745 (ho : 745 % 2 = 1) :
    ∃ x y z w : ℕ, 745 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 18, 15, 14, by norm_num, ⟨23, by norm_num⟩⟩
private theorem exists_746 (ho : 746 % 2 = 1) :
    ∃ x y z w : ℕ, 746 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_747 (ho : 747 % 2 = 1) :
    ∃ x y z w : ℕ, 747 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 3, 27, 3, by norm_num, ⟨60, by norm_num⟩⟩
private theorem exists_748 (ho : 748 % 2 = 1) :
    ∃ x y z w : ℕ, 748 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_749 (ho : 749 % 2 = 1) :
    ∃ x y z w : ℕ, 749 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 18, 16, 13, by norm_num, ⟨30, by norm_num⟩⟩
private theorem exists_750 (ho : 750 % 2 = 1) :
    ∃ x y z w : ℕ, 750 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)

private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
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
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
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
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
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
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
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
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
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
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  interval_cases n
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

private theorem of_range (n : ℕ) (hlo : 601 ≤ n) (hN : n ≤ 750) (h0 : n % 2 = 1) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n hlo (Nat.lt_succ_iff.mp h626) h0
  rcases Nat.lt_or_ge n 651 with h651 | h651
  · exact block_626_650 n h626 (Nat.lt_succ_iff.mp h651) h0
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n h651 (Nat.lt_succ_iff.mp h676) h0
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701) h0
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726) h0
  exact block_726_750 n h726 hN h0

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 750 → n % 2 = 1 → ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ)

def H2 : Prop := ∀ n : ℕ, 750 < n → n % 2 = 1 → ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 601 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a271778_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 750
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a271778_R1_H2_R1_H1_R1_H2_R1
