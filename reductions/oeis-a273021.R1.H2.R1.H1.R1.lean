import OMAReductions.R_oeis_a273021_R1_H2_R1
import Mathlib

/-
  Explicit witnesses for 600 < n ≤ 900 of H1 of oeis-a273021.R1.H2.R1; cases excluded by side hypotheses are discharged by contradiction.
  The leftover is the same statement for n > 900.
-/

namespace OMA.R_oeis_a273021_R1_H2_R1_H1_R1

private theorem exists_601 (hp1 : 601 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 601 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 601 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 601 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨24, 5, by decide, by decide⟩ hp2
private theorem exists_602 (hp1 : 602 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 602 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 602 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 602 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_603 (hp1 : 603 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 603 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 603 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 603 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨3, 24, by decide, by decide⟩ hp3
private theorem exists_604 (hp1 : 604 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 604 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 604 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 604 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_605 (hp1 : 605 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 605 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 605 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 605 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨22, 11, by decide, by decide⟩ hp2
private theorem exists_606 (hp1 : 606 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 606 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 606 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 606 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_607 (hp1 : 607 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 607 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 607 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 607 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨13, 10, by decide, by decide⟩ hp3
private theorem exists_608 (hp1 : 608 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 608 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 608 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 608 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_609 (hp1 : 609 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 609 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 609 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 609 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨4, 4, 24, 1, by decide, by decide, by decide, ⟨10, by decide⟩⟩
private theorem exists_610 (hp1 : 610 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 610 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 610 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 610 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_611 (hp1 : 611 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 611 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 611 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 611 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨3, 24, 5, 1, by decide, by decide, by decide, ⟨16, by decide⟩⟩
private theorem exists_612 (hp1 : 612 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 612 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 612 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 612 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_613 (hp1 : 613 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 613 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 613 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 613 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨18, 17, by decide, by decide⟩ hp2
private theorem exists_614 (hp1 : 614 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 614 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 614 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 614 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_615 (hp1 : 615 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 615 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 615 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 615 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨1, 18, 17, 1, by decide, by decide, by decide, ⟨18, by decide⟩⟩
private theorem exists_616 (hp1 : 616 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 616 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 616 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 616 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_617 (hp1 : 617 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 617 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 617 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 617 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨19, 16, by decide, by decide⟩ hp2
private theorem exists_618 (hp1 : 618 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 618 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 618 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 618 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_619 (hp1 : 619 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 619 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 619 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 619 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨11, 16, by decide, by decide⟩ hp3
private theorem exists_620 (hp1 : 620 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 620 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 620 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 620 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_621 (hp1 : 621 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 621 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 621 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 621 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨16, 19, 0, 2, by decide, by decide, by decide, ⟨24, by decide⟩⟩
private theorem exists_622 (hp1 : 622 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 622 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 622 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 622 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_623 (hp1 : 623 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 623 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 623 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 623 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨17, 18, 1, 3, by decide, by decide, by decide, ⟨24, by decide⟩⟩
private theorem exists_624 (hp1 : 624 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 624 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 624 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 624 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_625 (hp1 : 625 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 625 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 625 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 625 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨24, 7, by decide, by decide⟩ hp2
private theorem exists_626 (hp1 : 626 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 626 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 626 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 626 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_627 (hp1 : 627 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 627 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 627 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 627 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨1, 25, 0, 1, by decide, by decide, by decide, ⟨7, by decide⟩⟩
private theorem exists_628 (hp1 : 628 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 628 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 628 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 628 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_629 (hp1 : 629 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 629 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 629 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 629 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨25, 2, by decide, by decide⟩ hp2
private theorem exists_630 (hp1 : 630 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 630 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 630 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 630 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_631 (hp1 : 631 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 631 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 631 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 631 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨7, 22, by decide, by decide⟩ hp3
private theorem exists_632 (hp1 : 632 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 632 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 632 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 632 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_633 (hp1 : 633 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 633 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 633 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 633 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨8, 21, by decide, by decide⟩ hp3
private theorem exists_634 (hp1 : 634 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 634 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 634 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 634 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_635 (hp1 : 635 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 635 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 635 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 635 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨3, 19, 16, 3, by decide, by decide, by decide, ⟨19, by decide⟩⟩
private theorem exists_636 (hp1 : 636 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 636 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 636 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 636 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_637 (hp1 : 637 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 637 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 637 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 637 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨21, 14, by decide, by decide⟩ hp2
private theorem exists_638 (hp1 : 638 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 638 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 638 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 638 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_639 (hp1 : 639 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 639 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 639 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 639 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨11, 15, 17, 2, by decide, by decide, by decide, ⟨23, by decide⟩⟩
private theorem exists_640 (hp1 : 640 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 640 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 640 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 640 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_641 (hp1 : 641 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 641 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 641 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 641 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨25, 4, by decide, by decide⟩ hp2
private theorem exists_642 (hp1 : 642 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 642 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 642 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 642 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_643 (hp1 : 643 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 643 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 643 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 643 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨9, 20, by decide, by decide⟩ hp3
private theorem exists_644 (hp1 : 644 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 644 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 644 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 644 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_645 (hp1 : 645 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 645 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 645 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 645 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨1, 22, 12, 4, by decide, by decide, by decide, ⟨16, by decide⟩⟩
private theorem exists_646 (hp1 : 646 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 646 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 646 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 646 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_647 (hp1 : 647 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 647 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 647 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 647 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨9, 22, 9, 1, by decide, by decide, by decide, ⟨24, by decide⟩⟩
private theorem exists_648 (hp1 : 648 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 648 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 648 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 648 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_649 (hp1 : 649 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 649 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 649 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 649 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨4, 10, 23, 2, by decide, by decide, by decide, ⟨16, by decide⟩⟩
private theorem exists_650 (hp1 : 650 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 650 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 650 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 650 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_651 (hp1 : 651 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 651 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 651 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 651 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨5, 24, by decide, by decide⟩ hp3
private theorem exists_652 (hp1 : 652 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 652 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 652 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 652 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_653 (hp1 : 653 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 653 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 653 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 653 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨22, 13, by decide, by decide⟩ hp2
private theorem exists_654 (hp1 : 654 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 654 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 654 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 654 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_655 (hp1 : 655 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 655 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 655 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 655 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨1, 13, 22, 1, by decide, by decide, by decide, ⟨17, by decide⟩⟩
private theorem exists_656 (hp1 : 656 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 656 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 656 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 656 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_657 (hp1 : 657 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 657 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 657 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 657 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨24, 9, by decide, by decide⟩ hp2
private theorem exists_658 (hp1 : 658 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 658 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 658 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 658 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_659 (hp1 : 659 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 659 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 659 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 659 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨9, 21, 11, 4, by decide, by decide, by decide, ⟨23, by decide⟩⟩
private theorem exists_660 (hp1 : 660 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 660 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 660 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 660 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_661 (hp1 : 661 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 661 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 661 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 661 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨25, 6, by decide, by decide⟩ hp2
private theorem exists_662 (hp1 : 662 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 662 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 662 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 662 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_663 (hp1 : 663 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 663 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 663 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 663 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨13, 18, 13, 1, by decide, by decide, by decide, ⟨26, by decide⟩⟩
private theorem exists_664 (hp1 : 664 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 664 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 664 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 664 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_665 (hp1 : 665 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 665 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 665 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 665 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨0, 6, 25, 2, by decide, by decide, by decide, ⟨10, by decide⟩⟩
private theorem exists_666 (hp1 : 666 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 666 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 666 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 666 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_667 (hp1 : 667 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 667 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 667 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 667 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨1, 19, 17, 4, by decide, by decide, by decide, ⟨17, by decide⟩⟩
private theorem exists_668 (hp1 : 668 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 668 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 668 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 668 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_669 (hp1 : 669 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 669 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 669 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 669 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨14, 9, by decide, by decide⟩ hp3
private theorem exists_670 (hp1 : 670 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 670 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 670 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 670 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_671 (hp1 : 671 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 671 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 671 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 671 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨3, 13, 22, 3, by decide, by decide, by decide, ⟨17, by decide⟩⟩
private theorem exists_672 (hp1 : 672 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 672 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 672 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 672 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_673 (hp1 : 673 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 673 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 673 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 673 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨23, 12, by decide, by decide⟩ hp2
private theorem exists_674 (hp1 : 674 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 674 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 674 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 674 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_675 (hp1 : 675 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 675 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 675 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 675 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨15, 0, by decide, by decide⟩ hp3
private theorem exists_676 (hp1 : 676 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 676 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 676 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 676 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_677 (hp1 : 677 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 677 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 677 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 677 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨26, 1, by decide, by decide⟩ hp2
private theorem exists_678 (hp1 : 678 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 678 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 678 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 678 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_679 (hp1 : 679 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 679 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 679 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 679 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨1, 26, by decide, by decide⟩ hp3
private theorem exists_680 (hp1 : 680 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 680 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 680 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 680 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_681 (hp1 : 681 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 681 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 681 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 681 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨2, 24, 10, 1, by decide, by decide, by decide, ⟨18, by decide⟩⟩
private theorem exists_682 (hp1 : 682 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 682 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 682 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 682 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_683 (hp1 : 683 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 683 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 683 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 683 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨0, 7, 25, 3, by decide, by decide, by decide, ⟨10, by decide⟩⟩
private theorem exists_684 (hp1 : 684 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 684 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 684 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 684 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_685 (hp1 : 685 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 685 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 685 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 685 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨26, 3, by decide, by decide⟩ hp2
private theorem exists_686 (hp1 : 686 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 686 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 686 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 686 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_687 (hp1 : 687 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 687 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 687 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 687 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨11, 18, by decide, by decide⟩ hp3
private theorem exists_688 (hp1 : 688 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 688 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 688 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 688 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_689 (hp1 : 689 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 689 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 689 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 689 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨25, 8, by decide, by decide⟩ hp2
private theorem exists_690 (hp1 : 690 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 690 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 690 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 690 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_691 (hp1 : 691 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 691 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 691 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 691 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨15, 4, by decide, by decide⟩ hp3
private theorem exists_692 (hp1 : 692 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 692 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 692 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 692 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_693 (hp1 : 693 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 693 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 693 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 693 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨0, 26, 4, 1, by decide, by decide, by decide, ⟨10, by decide⟩⟩
private theorem exists_694 (hp1 : 694 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 694 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 694 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 694 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_695 (hp1 : 695 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 695 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 695 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 695 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨9, 23, 2, 9, by decide, by decide, by decide, ⟨19, by decide⟩⟩
private theorem exists_696 (hp1 : 696 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 696 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 696 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 696 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_697 (hp1 : 697 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 697 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 697 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 697 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨24, 11, by decide, by decide⟩ hp2
private theorem exists_698 (hp1 : 698 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 698 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 698 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 698 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_699 (hp1 : 699 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 699 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 699 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 699 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨16, 21, 1, 1, by decide, by decide, by decide, ⟨26, by decide⟩⟩
private theorem exists_700 (hp1 : 700 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 700 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 700 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 700 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_701 (hp1 : 701 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 701 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 701 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 701 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨26, 5, by decide, by decide⟩ hp2
private theorem exists_702 (hp1 : 702 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 702 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 702 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 702 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_703 (hp1 : 703 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 703 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 703 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 703 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨3, 26, by decide, by decide⟩ hp3
private theorem exists_704 (hp1 : 704 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 704 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 704 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 704 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_705 (hp1 : 705 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 705 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 705 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 705 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨2, 11, 24, 2, by decide, by decide, by decide, ⟨16, by decide⟩⟩
private theorem exists_706 (hp1 : 706 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 706 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 706 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 706 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_707 (hp1 : 707 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 707 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 707 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 707 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨9, 25, 0, 1, by decide, by decide, by decide, ⟨21, by decide⟩⟩
private theorem exists_708 (hp1 : 708 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 708 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 708 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 708 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_709 (hp1 : 709 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 709 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 709 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 709 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨22, 15, by decide, by decide⟩ hp2
private theorem exists_710 (hp1 : 710 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 710 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 710 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 710 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_711 (hp1 : 711 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 711 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 711 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 711 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨15, 6, by decide, by decide⟩ hp3
private theorem exists_712 (hp1 : 712 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 712 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 712 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 712 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_713 (hp1 : 713 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 713 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 713 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 713 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨11, 24, 0, 4, by decide, by decide, by decide, ⟨22, by decide⟩⟩
private theorem exists_714 (hp1 : 714 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 714 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 714 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 714 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_715 (hp1 : 715 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 715 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 715 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 715 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨1, 23, 13, 4, by decide, by decide, by decide, ⟨17, by decide⟩⟩
private theorem exists_716 (hp1 : 716 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 716 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 716 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 716 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_717 (hp1 : 717 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 717 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 717 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 717 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨6, 26, 1, 2, by decide, by decide, by decide, ⟨18, by decide⟩⟩
private theorem exists_718 (hp1 : 718 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 718 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 718 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 718 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_719 (hp1 : 719 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 719 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 719 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 719 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨13, 17, 15, 6, by decide, by decide, by decide, ⟨23, by decide⟩⟩
private theorem exists_720 (hp1 : 720 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 720 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 720 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 720 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_721 (hp1 : 721 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 721 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 721 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 721 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨8, 23, by decide, by decide⟩ hp3
private theorem exists_722 (hp1 : 722 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 722 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 722 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 722 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_723 (hp1 : 723 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 723 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 723 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 723 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨7, 24, by decide, by decide⟩ hp3
private theorem exists_724 (hp1 : 724 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 724 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 724 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 724 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_725 (hp1 : 725 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 725 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 725 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 725 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨26, 7, by decide, by decide⟩ hp2
private theorem exists_726 (hp1 : 726 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 726 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 726 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 726 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_727 (hp1 : 727 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 727 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 727 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 727 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨9, 22, by decide, by decide⟩ hp3
private theorem exists_728 (hp1 : 728 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 728 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 728 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 728 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_729 (hp1 : 729 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 729 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 729 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 729 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨0, 27, by decide, by decide⟩ hp2
private theorem exists_730 (hp1 : 730 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 730 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 730 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 730 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_731 (hp1 : 731 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 731 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 731 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 731 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨0, 1, 27, 1, by decide, by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_732 (hp1 : 732 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 732 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 732 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 732 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_733 (hp1 : 733 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 733 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 733 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 733 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨27, 2, by decide, by decide⟩ hp2
private theorem exists_734 (hp1 : 734 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 734 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 734 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 734 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_735 (hp1 : 735 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 735 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 735 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 735 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨13, 21, 11, 2, by decide, by decide, by decide, ⟨27, by decide⟩⟩
private theorem exists_736 (hp1 : 736 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 736 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 736 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 736 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_737 (hp1 : 737 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 737 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 737 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 737 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨0, 2, 27, 2, by decide, by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_738 (hp1 : 738 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 738 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 738 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 738 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_739 (hp1 : 739 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 739 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 739 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 739 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨15, 8, by decide, by decide⟩ hp3
private theorem exists_740 (hp1 : 740 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 740 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 740 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 740 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_741 (hp1 : 741 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 741 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 741 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 741 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨2, 27, by decide, by decide⟩ hp3
private theorem exists_742 (hp1 : 742 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 742 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 742 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 742 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_743 (hp1 : 743 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 743 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 743 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 743 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨2, 3, 27, 1, by decide, by decide, by decide, ⟨8, by decide⟩⟩
private theorem exists_744 (hp1 : 744 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 744 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 744 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 744 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_745 (hp1 : 745 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 745 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 745 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 745 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨27, 4, by decide, by decide⟩ hp2
private theorem exists_746 (hp1 : 746 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 746 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 746 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 746 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_747 (hp1 : 747 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 747 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 747 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 747 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨19, 19, 4, 3, by decide, by decide, by decide, ⟨27, by decide⟩⟩
private theorem exists_748 (hp1 : 748 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 748 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 748 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 748 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_749 (hp1 : 749 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 749 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 749 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 749 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨6, 6, 26, 1, by decide, by decide, by decide, ⟨14, by decide⟩⟩
private theorem exists_750 (hp1 : 750 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 750 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 750 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 750 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_751 (hp1 : 751 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 751 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 751 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 751 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨5, 26, by decide, by decide⟩ hp3
private theorem exists_752 (hp1 : 752 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 752 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 752 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 752 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_753 (hp1 : 753 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 753 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 753 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 753 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨18, 19, 8, 2, by decide, by decide, by decide, ⟨28, by decide⟩⟩
private theorem exists_754 (hp1 : 754 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 754 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 754 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 754 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_755 (hp1 : 755 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 755 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 755 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 755 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨1, 27, 0, 5, by decide, by decide, by decide, ⟨7, by decide⟩⟩
private theorem exists_756 (hp1 : 756 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 756 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 756 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 756 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_757 (hp1 : 757 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 757 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 757 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 757 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨26, 9, by decide, by decide⟩ hp2
private theorem exists_758 (hp1 : 758 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 758 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 758 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 758 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_759 (hp1 : 759 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 759 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 759 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 759 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨9, 26, 1, 1, by decide, by decide, by decide, ⟨22, by decide⟩⟩
private theorem exists_760 (hp1 : 760 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 760 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 760 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 760 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_761 (hp1 : 761 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 761 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 761 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 761 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨20, 19, by decide, by decide⟩ hp2
private theorem exists_762 (hp1 : 762 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 762 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 762 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 762 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_763 (hp1 : 763 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 763 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 763 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 763 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨11, 20, by decide, by decide⟩ hp3
private theorem exists_764 (hp1 : 764 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 764 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 764 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 764 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_765 (hp1 : 765 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 765 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 765 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 765 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨27, 6, by decide, by decide⟩ hp2
private theorem exists_766 (hp1 : 766 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 766 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 766 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 766 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_767 (hp1 : 767 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 767 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 767 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 767 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨1, 26, 9, 3, by decide, by decide, by decide, ⟨16, by decide⟩⟩
private theorem exists_768 (hp1 : 768 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 768 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 768 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 768 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_769 (hp1 : 769 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 769 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 769 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 769 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨25, 12, by decide, by decide⟩ hp2
private theorem exists_770 (hp1 : 770 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 770 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 770 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 770 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_771 (hp1 : 771 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 771 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 771 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 771 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨4, 5, 27, 1, by decide, by decide, by decide, ⟨12, by decide⟩⟩
private theorem exists_772 (hp1 : 772 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 772 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 772 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 772 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_773 (hp1 : 773 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 773 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 773 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 773 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨22, 17, by decide, by decide⟩ hp2
private theorem exists_774 (hp1 : 774 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 774 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 774 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 774 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_775 (hp1 : 775 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 775 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 775 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 775 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨15, 10, by decide, by decide⟩ hp3
private theorem exists_776 (hp1 : 776 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 776 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 776 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 776 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_777 (hp1 : 777 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 777 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 777 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 777 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨4, 27, by decide, by decide⟩ hp3
private theorem exists_778 (hp1 : 778 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 778 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 778 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 778 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_779 (hp1 : 779 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 779 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 779 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 779 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨9, 24, 11, 1, by decide, by decide, by decide, ⟨26, by decide⟩⟩
private theorem exists_780 (hp1 : 780 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 780 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 780 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 780 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_781 (hp1 : 781 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 781 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 781 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 781 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨4, 19, 20, 2, by decide, by decide, by decide, ⟨22, by decide⟩⟩
private theorem exists_782 (hp1 : 782 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 782 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 782 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 782 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_783 (hp1 : 783 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 783 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 783 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 783 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨5, 5, 27, 2, by decide, by decide, by decide, ⟨11, by decide⟩⟩
private theorem exists_784 (hp1 : 784 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 784 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 784 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 784 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_785 (hp1 : 785 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 785 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 785 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 785 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨28, 1, by decide, by decide⟩ hp2
private theorem exists_786 (hp1 : 786 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 786 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 786 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 786 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_787 (hp1 : 787 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 787 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 787 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 787 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨1, 28, by decide, by decide⟩ hp3
private theorem exists_788 (hp1 : 788 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 788 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 788 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 788 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_789 (hp1 : 789 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 789 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 789 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 789 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨10, 22, 14, 3, by decide, by decide, by decide, ⟨26, by decide⟩⟩
private theorem exists_790 (hp1 : 790 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 790 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 790 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 790 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_791 (hp1 : 791 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 791 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 791 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 791 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨9, 25, 7, 6, by decide, by decide, by decide, ⟨23, by decide⟩⟩
private theorem exists_792 (hp1 : 792 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 792 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 792 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 792 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_793 (hp1 : 793 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 793 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 793 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 793 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨28, 3, by decide, by decide⟩ hp2
private theorem exists_794 (hp1 : 794 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 794 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 794 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 794 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_795 (hp1 : 795 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 795 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 795 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 795 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨9, 23, 13, 4, by decide, by decide, by decide, ⟨25, by decide⟩⟩
private theorem exists_796 (hp1 : 796 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 796 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 796 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 796 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_797 (hp1 : 797 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 797 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 797 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 797 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨26, 11, by decide, by decide⟩ hp2
private theorem exists_798 (hp1 : 798 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 798 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 798 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 798 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_799 (hp1 : 799 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 799 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 799 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 799 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨13, 22, 5, 11, by decide, by decide, by decide, ⟨22, by decide⟩⟩
private theorem exists_800 (hp1 : 800 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 800 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 800 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 800 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_801 (hp1 : 801 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 801 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 801 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 801 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨24, 15, by decide, by decide⟩ hp2
private theorem exists_802 (hp1 : 802 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 802 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 802 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 802 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_803 (hp1 : 803 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 803 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 803 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 803 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨0, 27, 5, 7, by decide, by decide, by decide, ⟨10, by decide⟩⟩
private theorem exists_804 (hp1 : 804 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 804 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 804 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 804 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_805 (hp1 : 805 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 805 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 805 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 805 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨1, 28, 2, 4, by decide, by decide, by decide, ⟨10, by decide⟩⟩
private theorem exists_806 (hp1 : 806 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 806 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 806 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 806 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_807 (hp1 : 807 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 807 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 807 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 807 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨5, 9, 26, 5, by decide, by decide, by decide, ⟨13, by decide⟩⟩
private theorem exists_808 (hp1 : 808 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 808 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 808 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 808 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_809 (hp1 : 809 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 809 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 809 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 809 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨28, 5, by decide, by decide⟩ hp2
private theorem exists_810 (hp1 : 810 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 810 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 810 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 810 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_811 (hp1 : 811 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 811 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 811 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 811 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨3, 28, by decide, by decide⟩ hp3
private theorem exists_812 (hp1 : 812 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 812 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 812 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 812 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_813 (hp1 : 813 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 813 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 813 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 813 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨14, 15, by decide, by decide⟩ hp3
private theorem exists_814 (hp1 : 814 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 814 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 814 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 814 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_815 (hp1 : 815 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 815 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 815 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 815 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨9, 27, 2, 1, by decide, by decide, by decide, ⟨23, by decide⟩⟩
private theorem exists_816 (hp1 : 816 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 816 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 816 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 816 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_817 (hp1 : 817 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 817 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 817 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 817 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨8, 25, by decide, by decide⟩ hp3
private theorem exists_818 (hp1 : 818 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 818 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 818 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 818 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_819 (hp1 : 819 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 819 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 819 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 819 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨9, 24, by decide, by decide⟩ hp3
private theorem exists_820 (hp1 : 820 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 820 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 820 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 820 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_821 (hp1 : 821 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 821 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 821 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 821 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨25, 14, by decide, by decide⟩ hp2
private theorem exists_822 (hp1 : 822 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 822 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 822 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 822 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_823 (hp1 : 823 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 823 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 823 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 823 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨7, 26, by decide, by decide⟩ hp3
private theorem exists_824 (hp1 : 824 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 824 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 824 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 824 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_825 (hp1 : 825 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 825 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 825 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 825 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨10, 25, 0, 10, by decide, by decide, by decide, ⟨20, by decide⟩⟩
private theorem exists_826 (hp1 : 826 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 826 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 826 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 826 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_827 (hp1 : 827 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 827 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 827 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 827 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨0, 7, 27, 7, by decide, by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_828 (hp1 : 828 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 828 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 828 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 828 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_829 (hp1 : 829 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 829 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 829 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 829 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨27, 10, by decide, by decide⟩ hp2
private theorem exists_830 (hp1 : 830 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 830 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 830 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 830 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_831 (hp1 : 831 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 831 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 831 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 831 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨13, 18, by decide, by decide⟩ hp3
private theorem exists_832 (hp1 : 832 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 832 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 832 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 832 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_833 (hp1 : 833 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 833 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 833 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 833 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨28, 7, by decide, by decide⟩ hp2
private theorem exists_834 (hp1 : 834 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 834 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 834 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 834 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_835 (hp1 : 835 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 835 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 835 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 835 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨9, 27, 0, 5, by decide, by decide, by decide, ⟨21, by decide⟩⟩
private theorem exists_836 (hp1 : 836 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 836 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 836 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 836 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_837 (hp1 : 837 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 837 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 837 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 837 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨6, 27, by decide, by decide⟩ hp3
private theorem exists_838 (hp1 : 838 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 838 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 838 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 838 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_839 (hp1 : 839 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 839 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 839 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 839 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨9, 9, 26, 1, by decide, by decide, by decide, ⟨19, by decide⟩⟩
private theorem exists_840 (hp1 : 840 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 840 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 840 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 840 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_841 (hp1 : 841 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 841 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 841 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 841 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨21, 20, by decide, by decide⟩ hp2
private theorem exists_842 (hp1 : 842 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 842 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 842 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 842 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_843 (hp1 : 843 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 843 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 843 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 843 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨1, 21, 20, 1, by decide, by decide, by decide, ⟨21, by decide⟩⟩
private theorem exists_844 (hp1 : 844 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 844 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 844 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 844 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_845 (hp1 : 845 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 845 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 845 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 845 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨29, 2, by decide, by decide⟩ hp2
private theorem exists_846 (hp1 : 846 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 846 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 846 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 846 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_847 (hp1 : 847 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 847 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 847 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 847 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨11, 22, by decide, by decide⟩ hp3
private theorem exists_848 (hp1 : 848 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 848 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 848 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 848 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_849 (hp1 : 849 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 849 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 849 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 849 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨16, 9, by decide, by decide⟩ hp3
private theorem exists_850 (hp1 : 850 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 850 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 850 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 850 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_851 (hp1 : 851 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 851 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 851 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 851 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨9, 25, 12, 1, by decide, by decide, by decide, ⟨27, by decide⟩⟩
private theorem exists_852 (hp1 : 852 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 852 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 852 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 852 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_853 (hp1 : 853 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 853 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 853 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 853 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨23, 18, by decide, by decide⟩ hp2
private theorem exists_854 (hp1 : 854 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 854 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 854 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 854 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_855 (hp1 : 855 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 855 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 855 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 855 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨18, 19, 13, 1, by decide, by decide, by decide, ⟨30, by decide⟩⟩
private theorem exists_856 (hp1 : 856 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 856 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 856 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 856 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_857 (hp1 : 857 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 857 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 857 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 857 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨29, 4, by decide, by decide⟩ hp2
private theorem exists_858 (hp1 : 858 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 858 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 858 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 858 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_859 (hp1 : 859 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 859 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 859 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 859 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨5, 28, by decide, by decide⟩ hp3
private theorem exists_860 (hp1 : 860 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 860 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 860 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 860 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_861 (hp1 : 861 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 861 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 861 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 861 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨8, 14, 24, 5, by decide, by decide, by decide, ⟨20, by decide⟩⟩
private theorem exists_862 (hp1 : 862 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 862 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 862 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 862 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_863 (hp1 : 863 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 863 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 863 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 863 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨3, 22, 19, 3, by decide, by decide, by decide, ⟨22, by decide⟩⟩
private theorem exists_864 (hp1 : 864 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 864 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 864 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 864 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_865 (hp1 : 865 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 865 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 865 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 865 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨28, 9, by decide, by decide⟩ hp2
private theorem exists_866 (hp1 : 866 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 866 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 866 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 866 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_867 (hp1 : 867 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 867 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 867 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 867 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨17, 0, by decide, by decide⟩ hp3
private theorem exists_868 (hp1 : 868 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 868 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 868 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 868 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_869 (hp1 : 869 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 869 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 869 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 869 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨10, 18, 21, 2, by decide, by decide, by decide, ⟨26, by decide⟩⟩
private theorem exists_870 (hp1 : 870 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 870 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 870 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 870 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_871 (hp1 : 871 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 871 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 871 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 871 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨15, 14, by decide, by decide⟩ hp3
private theorem exists_872 (hp1 : 872 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 872 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 872 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 872 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_873 (hp1 : 873 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 873 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 873 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 873 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨27, 12, by decide, by decide⟩ hp2
private theorem exists_874 (hp1 : 874 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 874 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 874 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 874 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_875 (hp1 : 875 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 875 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 875 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 875 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨9, 28, 3, 1, by decide, by decide, by decide, ⟨24, by decide⟩⟩
private theorem exists_876 (hp1 : 876 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 876 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 876 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 876 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_877 (hp1 : 877 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 877 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 877 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 877 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨29, 6, by decide, by decide⟩ hp2
private theorem exists_878 (hp1 : 878 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 878 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 878 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 878 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_879 (hp1 : 879 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 879 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 879 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 879 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨1, 29, 6, 1, by decide, by decide, by decide, ⟨15, by decide⟩⟩
private theorem exists_880 (hp1 : 880 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 880 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 880 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 880 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_881 (hp1 : 881 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 881 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 881 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 881 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨25, 16, by decide, by decide⟩ hp2
private theorem exists_882 (hp1 : 882 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 882 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 882 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 882 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_883 (hp1 : 883 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 883 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 883 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 883 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨17, 4, by decide, by decide⟩ hp3
private theorem exists_884 (hp1 : 884 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 884 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 884 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 884 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_885 (hp1 : 885 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 885 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 885 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 885 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨10, 12, 25, 4, by decide, by decide, by decide, ⟨20, by decide⟩⟩
private theorem exists_886 (hp1 : 886 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 886 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 886 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 886 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_887 (hp1 : 887 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 887 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 887 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 887 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨1, 29, 3, 6, by decide, by decide, by decide, ⟨11, by decide⟩⟩
private theorem exists_888 (hp1 : 888 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 888 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 888 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 888 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_889 (hp1 : 889 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 889 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 889 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 889 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact absurd ⟨4, 29, by decide, by decide⟩ hp3
private theorem exists_890 (hp1 : 890 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 890 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 890 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 890 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_891 (hp1 : 891 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 891 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 891 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 891 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨0, 29, 7, 1, by decide, by decide, by decide, ⟨14, by decide⟩⟩
private theorem exists_892 (hp1 : 892 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 892 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 892 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 892 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_893 (hp1 : 893 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 893 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 893 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 893 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨0, 10, 28, 3, by decide, by decide, by decide, ⟨14, by decide⟩⟩
private theorem exists_894 (hp1 : 894 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 894 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 894 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 894 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_895 (hp1 : 895 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 895 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 895 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 895 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨18, 21, 11, 3, by decide, by decide, by decide, ⟨30, by decide⟩⟩
private theorem exists_896 (hp1 : 896 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 896 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 896 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 896 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_897 (hp1 : 897 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 897 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 897 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 897 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨20, 22, 3, 2, by decide, by decide, by decide, ⟨30, by decide⟩⟩
private theorem exists_898 (hp1 : 898 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 898 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 898 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 898 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_899 (hp1 : 899 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 899 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 899 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 899 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by exact ⟨0, 13, 27, 1, by decide, by decide, by decide, ⟨18, by decide⟩⟩
private theorem exists_900 (hp1 : 900 % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 900 = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ 900 = 3*a^2+b^2)) : ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ 900 = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_block_601_620 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 620) (hp1 : n % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ n = 3*a^2+b^2)) :
    ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) := by
  interval_cases n
  · exact exists_601 hp1 hp2 hp3
  · exact exists_602 hp1 hp2 hp3
  · exact exists_603 hp1 hp2 hp3
  · exact exists_604 hp1 hp2 hp3
  · exact exists_605 hp1 hp2 hp3
  · exact exists_606 hp1 hp2 hp3
  · exact exists_607 hp1 hp2 hp3
  · exact exists_608 hp1 hp2 hp3
  · exact exists_609 hp1 hp2 hp3
  · exact exists_610 hp1 hp2 hp3
  · exact exists_611 hp1 hp2 hp3
  · exact exists_612 hp1 hp2 hp3
  · exact exists_613 hp1 hp2 hp3
  · exact exists_614 hp1 hp2 hp3
  · exact exists_615 hp1 hp2 hp3
  · exact exists_616 hp1 hp2 hp3
  · exact exists_617 hp1 hp2 hp3
  · exact exists_618 hp1 hp2 hp3
  · exact exists_619 hp1 hp2 hp3
  · exact exists_620 hp1 hp2 hp3
private theorem exists_block_621_640 (n : ℕ) (hlo : 621 ≤ n) (hhi : n ≤ 640) (hp1 : n % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ n = 3*a^2+b^2)) :
    ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) := by
  interval_cases n
  · exact exists_621 hp1 hp2 hp3
  · exact exists_622 hp1 hp2 hp3
  · exact exists_623 hp1 hp2 hp3
  · exact exists_624 hp1 hp2 hp3
  · exact exists_625 hp1 hp2 hp3
  · exact exists_626 hp1 hp2 hp3
  · exact exists_627 hp1 hp2 hp3
  · exact exists_628 hp1 hp2 hp3
  · exact exists_629 hp1 hp2 hp3
  · exact exists_630 hp1 hp2 hp3
  · exact exists_631 hp1 hp2 hp3
  · exact exists_632 hp1 hp2 hp3
  · exact exists_633 hp1 hp2 hp3
  · exact exists_634 hp1 hp2 hp3
  · exact exists_635 hp1 hp2 hp3
  · exact exists_636 hp1 hp2 hp3
  · exact exists_637 hp1 hp2 hp3
  · exact exists_638 hp1 hp2 hp3
  · exact exists_639 hp1 hp2 hp3
  · exact exists_640 hp1 hp2 hp3
private theorem exists_block_641_660 (n : ℕ) (hlo : 641 ≤ n) (hhi : n ≤ 660) (hp1 : n % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ n = 3*a^2+b^2)) :
    ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) := by
  interval_cases n
  · exact exists_641 hp1 hp2 hp3
  · exact exists_642 hp1 hp2 hp3
  · exact exists_643 hp1 hp2 hp3
  · exact exists_644 hp1 hp2 hp3
  · exact exists_645 hp1 hp2 hp3
  · exact exists_646 hp1 hp2 hp3
  · exact exists_647 hp1 hp2 hp3
  · exact exists_648 hp1 hp2 hp3
  · exact exists_649 hp1 hp2 hp3
  · exact exists_650 hp1 hp2 hp3
  · exact exists_651 hp1 hp2 hp3
  · exact exists_652 hp1 hp2 hp3
  · exact exists_653 hp1 hp2 hp3
  · exact exists_654 hp1 hp2 hp3
  · exact exists_655 hp1 hp2 hp3
  · exact exists_656 hp1 hp2 hp3
  · exact exists_657 hp1 hp2 hp3
  · exact exists_658 hp1 hp2 hp3
  · exact exists_659 hp1 hp2 hp3
  · exact exists_660 hp1 hp2 hp3
private theorem exists_block_661_680 (n : ℕ) (hlo : 661 ≤ n) (hhi : n ≤ 680) (hp1 : n % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ n = 3*a^2+b^2)) :
    ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) := by
  interval_cases n
  · exact exists_661 hp1 hp2 hp3
  · exact exists_662 hp1 hp2 hp3
  · exact exists_663 hp1 hp2 hp3
  · exact exists_664 hp1 hp2 hp3
  · exact exists_665 hp1 hp2 hp3
  · exact exists_666 hp1 hp2 hp3
  · exact exists_667 hp1 hp2 hp3
  · exact exists_668 hp1 hp2 hp3
  · exact exists_669 hp1 hp2 hp3
  · exact exists_670 hp1 hp2 hp3
  · exact exists_671 hp1 hp2 hp3
  · exact exists_672 hp1 hp2 hp3
  · exact exists_673 hp1 hp2 hp3
  · exact exists_674 hp1 hp2 hp3
  · exact exists_675 hp1 hp2 hp3
  · exact exists_676 hp1 hp2 hp3
  · exact exists_677 hp1 hp2 hp3
  · exact exists_678 hp1 hp2 hp3
  · exact exists_679 hp1 hp2 hp3
  · exact exists_680 hp1 hp2 hp3
private theorem exists_block_681_700 (n : ℕ) (hlo : 681 ≤ n) (hhi : n ≤ 700) (hp1 : n % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ n = 3*a^2+b^2)) :
    ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) := by
  interval_cases n
  · exact exists_681 hp1 hp2 hp3
  · exact exists_682 hp1 hp2 hp3
  · exact exists_683 hp1 hp2 hp3
  · exact exists_684 hp1 hp2 hp3
  · exact exists_685 hp1 hp2 hp3
  · exact exists_686 hp1 hp2 hp3
  · exact exists_687 hp1 hp2 hp3
  · exact exists_688 hp1 hp2 hp3
  · exact exists_689 hp1 hp2 hp3
  · exact exists_690 hp1 hp2 hp3
  · exact exists_691 hp1 hp2 hp3
  · exact exists_692 hp1 hp2 hp3
  · exact exists_693 hp1 hp2 hp3
  · exact exists_694 hp1 hp2 hp3
  · exact exists_695 hp1 hp2 hp3
  · exact exists_696 hp1 hp2 hp3
  · exact exists_697 hp1 hp2 hp3
  · exact exists_698 hp1 hp2 hp3
  · exact exists_699 hp1 hp2 hp3
  · exact exists_700 hp1 hp2 hp3
private theorem exists_block_701_720 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 720) (hp1 : n % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ n = 3*a^2+b^2)) :
    ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) := by
  interval_cases n
  · exact exists_701 hp1 hp2 hp3
  · exact exists_702 hp1 hp2 hp3
  · exact exists_703 hp1 hp2 hp3
  · exact exists_704 hp1 hp2 hp3
  · exact exists_705 hp1 hp2 hp3
  · exact exists_706 hp1 hp2 hp3
  · exact exists_707 hp1 hp2 hp3
  · exact exists_708 hp1 hp2 hp3
  · exact exists_709 hp1 hp2 hp3
  · exact exists_710 hp1 hp2 hp3
  · exact exists_711 hp1 hp2 hp3
  · exact exists_712 hp1 hp2 hp3
  · exact exists_713 hp1 hp2 hp3
  · exact exists_714 hp1 hp2 hp3
  · exact exists_715 hp1 hp2 hp3
  · exact exists_716 hp1 hp2 hp3
  · exact exists_717 hp1 hp2 hp3
  · exact exists_718 hp1 hp2 hp3
  · exact exists_719 hp1 hp2 hp3
  · exact exists_720 hp1 hp2 hp3
private theorem exists_block_721_740 (n : ℕ) (hlo : 721 ≤ n) (hhi : n ≤ 740) (hp1 : n % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ n = 3*a^2+b^2)) :
    ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) := by
  interval_cases n
  · exact exists_721 hp1 hp2 hp3
  · exact exists_722 hp1 hp2 hp3
  · exact exists_723 hp1 hp2 hp3
  · exact exists_724 hp1 hp2 hp3
  · exact exists_725 hp1 hp2 hp3
  · exact exists_726 hp1 hp2 hp3
  · exact exists_727 hp1 hp2 hp3
  · exact exists_728 hp1 hp2 hp3
  · exact exists_729 hp1 hp2 hp3
  · exact exists_730 hp1 hp2 hp3
  · exact exists_731 hp1 hp2 hp3
  · exact exists_732 hp1 hp2 hp3
  · exact exists_733 hp1 hp2 hp3
  · exact exists_734 hp1 hp2 hp3
  · exact exists_735 hp1 hp2 hp3
  · exact exists_736 hp1 hp2 hp3
  · exact exists_737 hp1 hp2 hp3
  · exact exists_738 hp1 hp2 hp3
  · exact exists_739 hp1 hp2 hp3
  · exact exists_740 hp1 hp2 hp3
private theorem exists_block_741_760 (n : ℕ) (hlo : 741 ≤ n) (hhi : n ≤ 760) (hp1 : n % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ n = 3*a^2+b^2)) :
    ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) := by
  interval_cases n
  · exact exists_741 hp1 hp2 hp3
  · exact exists_742 hp1 hp2 hp3
  · exact exists_743 hp1 hp2 hp3
  · exact exists_744 hp1 hp2 hp3
  · exact exists_745 hp1 hp2 hp3
  · exact exists_746 hp1 hp2 hp3
  · exact exists_747 hp1 hp2 hp3
  · exact exists_748 hp1 hp2 hp3
  · exact exists_749 hp1 hp2 hp3
  · exact exists_750 hp1 hp2 hp3
  · exact exists_751 hp1 hp2 hp3
  · exact exists_752 hp1 hp2 hp3
  · exact exists_753 hp1 hp2 hp3
  · exact exists_754 hp1 hp2 hp3
  · exact exists_755 hp1 hp2 hp3
  · exact exists_756 hp1 hp2 hp3
  · exact exists_757 hp1 hp2 hp3
  · exact exists_758 hp1 hp2 hp3
  · exact exists_759 hp1 hp2 hp3
  · exact exists_760 hp1 hp2 hp3
private theorem exists_block_761_780 (n : ℕ) (hlo : 761 ≤ n) (hhi : n ≤ 780) (hp1 : n % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ n = 3*a^2+b^2)) :
    ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) := by
  interval_cases n
  · exact exists_761 hp1 hp2 hp3
  · exact exists_762 hp1 hp2 hp3
  · exact exists_763 hp1 hp2 hp3
  · exact exists_764 hp1 hp2 hp3
  · exact exists_765 hp1 hp2 hp3
  · exact exists_766 hp1 hp2 hp3
  · exact exists_767 hp1 hp2 hp3
  · exact exists_768 hp1 hp2 hp3
  · exact exists_769 hp1 hp2 hp3
  · exact exists_770 hp1 hp2 hp3
  · exact exists_771 hp1 hp2 hp3
  · exact exists_772 hp1 hp2 hp3
  · exact exists_773 hp1 hp2 hp3
  · exact exists_774 hp1 hp2 hp3
  · exact exists_775 hp1 hp2 hp3
  · exact exists_776 hp1 hp2 hp3
  · exact exists_777 hp1 hp2 hp3
  · exact exists_778 hp1 hp2 hp3
  · exact exists_779 hp1 hp2 hp3
  · exact exists_780 hp1 hp2 hp3
private theorem exists_block_781_800 (n : ℕ) (hlo : 781 ≤ n) (hhi : n ≤ 800) (hp1 : n % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ n = 3*a^2+b^2)) :
    ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) := by
  interval_cases n
  · exact exists_781 hp1 hp2 hp3
  · exact exists_782 hp1 hp2 hp3
  · exact exists_783 hp1 hp2 hp3
  · exact exists_784 hp1 hp2 hp3
  · exact exists_785 hp1 hp2 hp3
  · exact exists_786 hp1 hp2 hp3
  · exact exists_787 hp1 hp2 hp3
  · exact exists_788 hp1 hp2 hp3
  · exact exists_789 hp1 hp2 hp3
  · exact exists_790 hp1 hp2 hp3
  · exact exists_791 hp1 hp2 hp3
  · exact exists_792 hp1 hp2 hp3
  · exact exists_793 hp1 hp2 hp3
  · exact exists_794 hp1 hp2 hp3
  · exact exists_795 hp1 hp2 hp3
  · exact exists_796 hp1 hp2 hp3
  · exact exists_797 hp1 hp2 hp3
  · exact exists_798 hp1 hp2 hp3
  · exact exists_799 hp1 hp2 hp3
  · exact exists_800 hp1 hp2 hp3
private theorem exists_block_801_820 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 820) (hp1 : n % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ n = 3*a^2+b^2)) :
    ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) := by
  interval_cases n
  · exact exists_801 hp1 hp2 hp3
  · exact exists_802 hp1 hp2 hp3
  · exact exists_803 hp1 hp2 hp3
  · exact exists_804 hp1 hp2 hp3
  · exact exists_805 hp1 hp2 hp3
  · exact exists_806 hp1 hp2 hp3
  · exact exists_807 hp1 hp2 hp3
  · exact exists_808 hp1 hp2 hp3
  · exact exists_809 hp1 hp2 hp3
  · exact exists_810 hp1 hp2 hp3
  · exact exists_811 hp1 hp2 hp3
  · exact exists_812 hp1 hp2 hp3
  · exact exists_813 hp1 hp2 hp3
  · exact exists_814 hp1 hp2 hp3
  · exact exists_815 hp1 hp2 hp3
  · exact exists_816 hp1 hp2 hp3
  · exact exists_817 hp1 hp2 hp3
  · exact exists_818 hp1 hp2 hp3
  · exact exists_819 hp1 hp2 hp3
  · exact exists_820 hp1 hp2 hp3
private theorem exists_block_821_840 (n : ℕ) (hlo : 821 ≤ n) (hhi : n ≤ 840) (hp1 : n % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ n = 3*a^2+b^2)) :
    ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) := by
  interval_cases n
  · exact exists_821 hp1 hp2 hp3
  · exact exists_822 hp1 hp2 hp3
  · exact exists_823 hp1 hp2 hp3
  · exact exists_824 hp1 hp2 hp3
  · exact exists_825 hp1 hp2 hp3
  · exact exists_826 hp1 hp2 hp3
  · exact exists_827 hp1 hp2 hp3
  · exact exists_828 hp1 hp2 hp3
  · exact exists_829 hp1 hp2 hp3
  · exact exists_830 hp1 hp2 hp3
  · exact exists_831 hp1 hp2 hp3
  · exact exists_832 hp1 hp2 hp3
  · exact exists_833 hp1 hp2 hp3
  · exact exists_834 hp1 hp2 hp3
  · exact exists_835 hp1 hp2 hp3
  · exact exists_836 hp1 hp2 hp3
  · exact exists_837 hp1 hp2 hp3
  · exact exists_838 hp1 hp2 hp3
  · exact exists_839 hp1 hp2 hp3
  · exact exists_840 hp1 hp2 hp3
private theorem exists_block_841_860 (n : ℕ) (hlo : 841 ≤ n) (hhi : n ≤ 860) (hp1 : n % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ n = 3*a^2+b^2)) :
    ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) := by
  interval_cases n
  · exact exists_841 hp1 hp2 hp3
  · exact exists_842 hp1 hp2 hp3
  · exact exists_843 hp1 hp2 hp3
  · exact exists_844 hp1 hp2 hp3
  · exact exists_845 hp1 hp2 hp3
  · exact exists_846 hp1 hp2 hp3
  · exact exists_847 hp1 hp2 hp3
  · exact exists_848 hp1 hp2 hp3
  · exact exists_849 hp1 hp2 hp3
  · exact exists_850 hp1 hp2 hp3
  · exact exists_851 hp1 hp2 hp3
  · exact exists_852 hp1 hp2 hp3
  · exact exists_853 hp1 hp2 hp3
  · exact exists_854 hp1 hp2 hp3
  · exact exists_855 hp1 hp2 hp3
  · exact exists_856 hp1 hp2 hp3
  · exact exists_857 hp1 hp2 hp3
  · exact exists_858 hp1 hp2 hp3
  · exact exists_859 hp1 hp2 hp3
  · exact exists_860 hp1 hp2 hp3
private theorem exists_block_861_880 (n : ℕ) (hlo : 861 ≤ n) (hhi : n ≤ 880) (hp1 : n % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ n = 3*a^2+b^2)) :
    ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) := by
  interval_cases n
  · exact exists_861 hp1 hp2 hp3
  · exact exists_862 hp1 hp2 hp3
  · exact exists_863 hp1 hp2 hp3
  · exact exists_864 hp1 hp2 hp3
  · exact exists_865 hp1 hp2 hp3
  · exact exists_866 hp1 hp2 hp3
  · exact exists_867 hp1 hp2 hp3
  · exact exists_868 hp1 hp2 hp3
  · exact exists_869 hp1 hp2 hp3
  · exact exists_870 hp1 hp2 hp3
  · exact exists_871 hp1 hp2 hp3
  · exact exists_872 hp1 hp2 hp3
  · exact exists_873 hp1 hp2 hp3
  · exact exists_874 hp1 hp2 hp3
  · exact exists_875 hp1 hp2 hp3
  · exact exists_876 hp1 hp2 hp3
  · exact exists_877 hp1 hp2 hp3
  · exact exists_878 hp1 hp2 hp3
  · exact exists_879 hp1 hp2 hp3
  · exact exists_880 hp1 hp2 hp3
private theorem exists_block_881_900 (n : ℕ) (hlo : 881 ≤ n) (hhi : n ≤ 900) (hp1 : n % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ n = 3*a^2+b^2)) :
    ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) := by
  interval_cases n
  · exact exists_881 hp1 hp2 hp3
  · exact exists_882 hp1 hp2 hp3
  · exact exists_883 hp1 hp2 hp3
  · exact exists_884 hp1 hp2 hp3
  · exact exists_885 hp1 hp2 hp3
  · exact exists_886 hp1 hp2 hp3
  · exact exists_887 hp1 hp2 hp3
  · exact exists_888 hp1 hp2 hp3
  · exact exists_889 hp1 hp2 hp3
  · exact exists_890 hp1 hp2 hp3
  · exact exists_891 hp1 hp2 hp3
  · exact exists_892 hp1 hp2 hp3
  · exact exists_893 hp1 hp2 hp3
  · exact exists_894 hp1 hp2 hp3
  · exact exists_895 hp1 hp2 hp3
  · exact exists_896 hp1 hp2 hp3
  · exact exists_897 hp1 hp2 hp3
  · exact exists_898 hp1 hp2 hp3
  · exact exists_899 hp1 hp2 hp3
  · exact exists_900 hp1 hp2 hp3

private theorem exists_of_range (n : ℕ) (hn : 600 < n) (hN : n ≤ 900) (hp1 : n % 2 = 1) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ a b : ℕ, 0 < a ∧ n = 3*a^2+b^2)) :
    ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ) := by
  rcases Nat.lt_or_ge n 621 with h621 | h621
  · exact exists_block_601_620 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h621) hp1 hp2 hp3
  rcases Nat.lt_or_ge n 641 with h641 | h641
  · exact exists_block_621_640 n h621 (Nat.lt_succ_iff.mp h641) hp1 hp2 hp3
  rcases Nat.lt_or_ge n 661 with h661 | h661
  · exact exists_block_641_660 n h641 (Nat.lt_succ_iff.mp h661) hp1 hp2 hp3
  rcases Nat.lt_or_ge n 681 with h681 | h681
  · exact exists_block_661_680 n h661 (Nat.lt_succ_iff.mp h681) hp1 hp2 hp3
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact exists_block_681_700 n h681 (Nat.lt_succ_iff.mp h701) hp1 hp2 hp3
  rcases Nat.lt_or_ge n 721 with h721 | h721
  · exact exists_block_701_720 n h701 (Nat.lt_succ_iff.mp h721) hp1 hp2 hp3
  rcases Nat.lt_or_ge n 741 with h741 | h741
  · exact exists_block_721_740 n h721 (Nat.lt_succ_iff.mp h741) hp1 hp2 hp3
  rcases Nat.lt_or_ge n 761 with h761 | h761
  · exact exists_block_741_760 n h741 (Nat.lt_succ_iff.mp h761) hp1 hp2 hp3
  rcases Nat.lt_or_ge n 781 with h781 | h781
  · exact exists_block_761_780 n h761 (Nat.lt_succ_iff.mp h781) hp1 hp2 hp3
  rcases Nat.lt_or_ge n 801 with h801 | h801
  · exact exists_block_781_800 n h781 (Nat.lt_succ_iff.mp h801) hp1 hp2 hp3
  rcases Nat.lt_or_ge n 821 with h821 | h821
  · exact exists_block_801_820 n h801 (Nat.lt_succ_iff.mp h821) hp1 hp2 hp3
  rcases Nat.lt_or_ge n 841 with h841 | h841
  · exact exists_block_821_840 n h821 (Nat.lt_succ_iff.mp h841) hp1 hp2 hp3
  rcases Nat.lt_or_ge n 861 with h861 | h861
  · exact exists_block_841_860 n h841 (Nat.lt_succ_iff.mp h861) hp1 hp2 hp3
  rcases Nat.lt_or_ge n 881 with h881 | h881
  · exact exists_block_861_880 n h861 (Nat.lt_succ_iff.mp h881) hp1 hp2 hp3
  exact exists_block_881_900 n h881 hN hp1 hp2 hp3

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 900 → n % 2 = 1 → (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2) → (¬ ∃ a b : ℕ, 0 < a ∧ n = 3*a^2+b^2) → ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 900 < n → n % 2 = 1 → (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2) → (¬ ∃ a b : ℕ, 0 < a ∧ n = 3*a^2+b^2) → ∃ x y z w : ℕ, 0 < w ∧ x ≤ y ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (2*x*y+y*z-z*w-w*x : ℤ)

theorem H1_holds : H1 := by
  intro n hn hN hp1 hp2 hp3
  exact exists_of_range n hn hN hp1 hp2 hp3

theorem main : H1 → H2 → OMA.R_oeis_a273021_R1_H2_R1.H1 := by
  intro h1 h2 n hn hp1 hp2 hp3
  rcases Nat.lt_or_ge 900 n with h | h
  · exact h2 n h hp1 hp2 hp3
  · exact h1 n hn h hp1 hp2 hp3

end OMA.R_oeis_a273021_R1_H2_R1_H1_R1
