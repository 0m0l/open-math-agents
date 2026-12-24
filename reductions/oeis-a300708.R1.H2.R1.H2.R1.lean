import OMAReductions.R_oeis_a300708_R1_H2_R1
import Mathlib

/-
  Explicit witnesses for 599 < n ≤ 900 of H2 of oeis-a300708.R1.H2.R1; cases excluded by side hypotheses are discharged by contradiction.
  The leftover is the same statement for n > 900.
-/

namespace OMA.R_oeis_a300708_R1_H2_R1_H2_R1

private theorem exists_600 (hp1 : 600 % 2 = 0) (hp3 : 600 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 600 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 600 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨4, 0, 10, 22, by decide, by decide, Or.inl ⟨2, by decide⟩, ⟨2, by decide⟩⟩
private theorem exists_601 (hp1 : 601 % 2 = 0) (hp3 : 601 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 601 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 601 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_602 (hp1 : 602 % 2 = 0) (hp3 : 602 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 602 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 602 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨4, 3, 9, by decide⟩ hp2
private theorem exists_603 (hp1 : 603 % 2 = 0) (hp3 : 603 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 603 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 603 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_604 (hp1 : 604 % 2 = 0) (hp3 : 604 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 604 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 604 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨3, 1, 21, by decide⟩ hp2
private theorem exists_605 (hp1 : 605 % 2 = 0) (hp3 : 605 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 605 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 605 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_606 (hp1 : 606 % 2 = 0) (hp3 : 606 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 606 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 606 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨1, 0, 11, 22, by decide, by decide, Or.inl ⟨1, by decide⟩, ⟨1, by decide⟩⟩
private theorem exists_607 (hp1 : 607 % 2 = 0) (hp3 : 607 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 607 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 607 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_608 (hp1 : 608 % 2 = 0) (hp3 : 608 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 608 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 608 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_609 (hp1 : 609 % 2 = 0) (hp3 : 609 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 609 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 609 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_610 (hp1 : 610 % 2 = 0) (hp3 : 610 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 610 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 610 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 9, 23, by decide⟩ hp2
private theorem exists_611 (hp1 : 611 % 2 = 0) (hp3 : 611 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 611 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 611 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_612 (hp1 : 612 % 2 = 0) (hp3 : 612 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 612 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 612 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 6, 24, by decide⟩ hp2
private theorem exists_613 (hp1 : 613 % 2 = 0) (hp3 : 613 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 613 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 613 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_614 (hp1 : 614 % 2 = 0) (hp3 : 614 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 614 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 614 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 6, 24, by decide⟩ hp2
private theorem exists_615 (hp1 : 615 % 2 = 0) (hp3 : 615 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 615 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 615 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_616 (hp1 : 616 % 2 = 0) (hp3 : 616 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 616 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 616 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨2, 10, 22, by decide⟩ hp2
private theorem exists_617 (hp1 : 617 % 2 = 0) (hp3 : 617 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 617 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 617 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_618 (hp1 : 618 % 2 = 0) (hp3 : 618 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 618 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 618 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨2, 15, 19, by decide⟩ hp2
private theorem exists_619 (hp1 : 619 % 2 = 0) (hp3 : 619 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 619 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 619 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_620 (hp1 : 620 % 2 = 0) (hp3 : 620 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 620 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 620 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨3, 13, 17, by decide⟩ hp2
private theorem exists_621 (hp1 : 621 % 2 = 0) (hp3 : 621 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 621 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 621 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_622 (hp1 : 622 % 2 = 0) (hp3 : 622 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 622 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 622 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨2, 1, 16, 19, by decide, by decide, Or.inr ⟨1, by decide⟩, ⟨1, by decide⟩⟩
private theorem exists_623 (hp1 : 623 % 2 = 0) (hp3 : 623 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 623 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 623 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_624 (hp1 : 624 % 2 = 0) (hp3 : 624 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 624 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 624 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_625 (hp1 : 625 % 2 = 0) (hp3 : 625 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 625 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 625 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_626 (hp1 : 626 % 2 = 0) (hp3 : 626 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 626 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 626 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 1, 25, by decide⟩ hp2
private theorem exists_627 (hp1 : 627 % 2 = 0) (hp3 : 627 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 627 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 627 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_628 (hp1 : 628 % 2 = 0) (hp3 : 628 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 628 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 628 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 12, 22, by decide⟩ hp2
private theorem exists_629 (hp1 : 629 % 2 = 0) (hp3 : 629 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 629 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 629 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_630 (hp1 : 630 % 2 = 0) (hp3 : 630 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 630 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 630 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 12, 22, by decide⟩ hp2
private theorem exists_631 (hp1 : 631 % 2 = 0) (hp3 : 631 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 631 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 631 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_632 (hp1 : 632 % 2 = 0) (hp3 : 632 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 632 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 632 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨16, 12, 6, 14, by decide, by decide, Or.inl ⟨4, by decide⟩, ⟨2, by decide⟩⟩
private theorem exists_633 (hp1 : 633 % 2 = 0) (hp3 : 633 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 633 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 633 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_634 (hp1 : 634 % 2 = 0) (hp3 : 634 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 634 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 634 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 3, 25, by decide⟩ hp2
private theorem exists_635 (hp1 : 635 % 2 = 0) (hp3 : 635 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 635 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 635 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_636 (hp1 : 636 % 2 = 0) (hp3 : 636 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 636 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 636 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 3, 25, by decide⟩ hp2
private theorem exists_637 (hp1 : 637 % 2 = 0) (hp3 : 637 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 637 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 637 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_638 (hp1 : 638 % 2 = 0) (hp3 : 638 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 638 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 638 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨1, 0, 14, 21, by decide, by decide, Or.inl ⟨1, by decide⟩, ⟨1, by decide⟩⟩
private theorem exists_639 (hp1 : 639 % 2 = 0) (hp3 : 639 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 639 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 639 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_640 (hp1 : 640 % 2 = 0) (hp3 : 640 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 640 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 640 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_641 (hp1 : 641 % 2 = 0) (hp3 : 641 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 641 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 641 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_642 (hp1 : 642 % 2 = 0) (hp3 : 642 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 642 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 642 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 8, 24, by decide⟩ hp2
private theorem exists_643 (hp1 : 643 % 2 = 0) (hp3 : 643 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 643 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 643 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_644 (hp1 : 644 % 2 = 0) (hp3 : 644 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 644 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 644 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨2, 6, 24, by decide⟩ hp2
private theorem exists_645 (hp1 : 645 % 2 = 0) (hp3 : 645 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 645 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 645 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_646 (hp1 : 646 % 2 = 0) (hp3 : 646 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 646 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 646 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨3, 0, 22, by decide⟩ hp2
private theorem exists_647 (hp1 : 647 % 2 = 0) (hp3 : 647 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 647 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 647 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_648 (hp1 : 648 % 2 = 0) (hp3 : 648 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 648 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 648 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 18, 18, by decide⟩ hp2
private theorem exists_649 (hp1 : 649 % 2 = 0) (hp3 : 649 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 649 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 649 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_650 (hp1 : 650 % 2 = 0) (hp3 : 650 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 650 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 650 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 5, 25, by decide⟩ hp2
private theorem exists_651 (hp1 : 651 % 2 = 0) (hp3 : 651 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 651 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 651 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_652 (hp1 : 652 % 2 = 0) (hp3 : 652 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 652 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 652 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 5, 25, by decide⟩ hp2
private theorem exists_653 (hp1 : 653 % 2 = 0) (hp3 : 653 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 653 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 653 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_654 (hp1 : 654 % 2 = 0) (hp3 : 654 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 654 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 654 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨1, 0, 13, 22, by decide, by decide, Or.inl ⟨1, by decide⟩, ⟨1, by decide⟩⟩
private theorem exists_655 (hp1 : 655 % 2 = 0) (hp3 : 655 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 655 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 655 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_656 (hp1 : 656 % 2 = 0) (hp3 : 656 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 656 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 656 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_657 (hp1 : 657 % 2 = 0) (hp3 : 657 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 657 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 657 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_658 (hp1 : 658 % 2 = 0) (hp3 : 658 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 658 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 658 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 16, 20, by decide⟩ hp2
private theorem exists_659 (hp1 : 659 % 2 = 0) (hp3 : 659 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 659 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 659 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_660 (hp1 : 660 % 2 = 0) (hp3 : 660 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 660 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 660 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨2, 12, 22, by decide⟩ hp2
private theorem exists_661 (hp1 : 661 % 2 = 0) (hp3 : 661 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 661 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 661 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_662 (hp1 : 662 % 2 = 0) (hp3 : 662 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 662 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 662 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨3, 4, 22, by decide⟩ hp2
private theorem exists_663 (hp1 : 663 % 2 = 0) (hp3 : 663 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 663 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 663 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_664 (hp1 : 664 % 2 = 0) (hp3 : 664 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 664 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 664 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨4, 0, 18, 18, by decide, by decide, Or.inl ⟨2, by decide⟩, ⟨2, by decide⟩⟩
private theorem exists_665 (hp1 : 665 % 2 = 0) (hp3 : 665 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 665 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 665 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_666 (hp1 : 666 % 2 = 0) (hp3 : 666 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 666 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 666 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 15, 21, by decide⟩ hp2
private theorem exists_667 (hp1 : 667 % 2 = 0) (hp3 : 667 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 667 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 667 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_668 (hp1 : 668 % 2 = 0) (hp3 : 668 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 668 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 668 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 15, 21, by decide⟩ hp2
private theorem exists_669 (hp1 : 669 % 2 = 0) (hp3 : 669 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 669 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 669 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_670 (hp1 : 670 % 2 = 0) (hp3 : 670 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 670 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 670 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨5, 4, 2, 25, by decide, by decide, Or.inr ⟨2, by decide⟩, ⟨1, by decide⟩⟩
private theorem exists_671 (hp1 : 671 % 2 = 0) (hp3 : 671 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 671 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 671 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_672 (hp1 : 672 % 2 = 0) (hp3 : 672 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 672 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 672 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_673 (hp1 : 673 % 2 = 0) (hp3 : 673 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 673 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 673 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_674 (hp1 : 674 % 2 = 0) (hp3 : 674 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 674 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 674 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 7, 25, by decide⟩ hp2
private theorem exists_675 (hp1 : 675 % 2 = 0) (hp3 : 675 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 675 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 675 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_676 (hp1 : 676 % 2 = 0) (hp3 : 676 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 676 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 676 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 0, 26, by decide⟩ hp2
private theorem exists_677 (hp1 : 677 % 2 = 0) (hp3 : 677 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 677 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 677 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_678 (hp1 : 678 % 2 = 0) (hp3 : 678 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 678 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 678 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 0, 26, by decide⟩ hp2
private theorem exists_679 (hp1 : 679 % 2 = 0) (hp3 : 679 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 679 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 679 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_680 (hp1 : 680 % 2 = 0) (hp3 : 680 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 680 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 680 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 2, 26, by decide⟩ hp2
private theorem exists_681 (hp1 : 681 % 2 = 0) (hp3 : 681 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 681 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 681 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_682 (hp1 : 682 % 2 = 0) (hp3 : 682 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 682 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 682 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 2, 26, by decide⟩ hp2
private theorem exists_683 (hp1 : 683 % 2 = 0) (hp3 : 683 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 683 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 683 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_684 (hp1 : 684 % 2 = 0) (hp3 : 684 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 684 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 684 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨3, 9, 21, by decide⟩ hp2
private theorem exists_685 (hp1 : 685 % 2 = 0) (hp3 : 685 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 685 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 685 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_686 (hp1 : 686 % 2 = 0) (hp3 : 686 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 686 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 686 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨1, 0, 3, 26, by decide, by decide, Or.inl ⟨1, by decide⟩, ⟨1, by decide⟩⟩
private theorem exists_687 (hp1 : 687 % 2 = 0) (hp3 : 687 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 687 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 687 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_688 (hp1 : 688 % 2 = 0) (hp3 : 688 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 688 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 688 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_689 (hp1 : 689 % 2 = 0) (hp3 : 689 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 689 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 689 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_690 (hp1 : 690 % 2 = 0) (hp3 : 690 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 690 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 690 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨4, 3, 13, by decide⟩ hp2
private theorem exists_691 (hp1 : 691 % 2 = 0) (hp3 : 691 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 691 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 691 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_692 (hp1 : 692 % 2 = 0) (hp3 : 692 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 692 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 692 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 4, 26, by decide⟩ hp2
private theorem exists_693 (hp1 : 693 % 2 = 0) (hp3 : 693 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 693 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 693 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_694 (hp1 : 694 % 2 = 0) (hp3 : 694 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 694 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 694 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 4, 26, by decide⟩ hp2
private theorem exists_695 (hp1 : 695 % 2 = 0) (hp3 : 695 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 695 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 695 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_696 (hp1 : 696 % 2 = 0) (hp3 : 696 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 696 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 696 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨4, 0, 2, 26, by decide, by decide, Or.inl ⟨2, by decide⟩, ⟨2, by decide⟩⟩
private theorem exists_697 (hp1 : 697 % 2 = 0) (hp3 : 697 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 697 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 697 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_698 (hp1 : 698 % 2 = 0) (hp3 : 698 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 698 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 698 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 13, 23, by decide⟩ hp2
private theorem exists_699 (hp1 : 699 % 2 = 0) (hp3 : 699 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 699 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 699 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_700 (hp1 : 700 % 2 = 0) (hp3 : 700 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 700 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 700 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 13, 23, by decide⟩ hp2
private theorem exists_701 (hp1 : 701 % 2 = 0) (hp3 : 701 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 701 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 701 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_702 (hp1 : 702 % 2 = 0) (hp3 : 702 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 702 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 702 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨1, 0, 5, 26, by decide, by decide, Or.inl ⟨1, by decide⟩, ⟨1, by decide⟩⟩
private theorem exists_703 (hp1 : 703 % 2 = 0) (hp3 : 703 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 703 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 703 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_704 (hp1 : 704 % 2 = 0) (hp3 : 704 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 704 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 704 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_705 (hp1 : 705 % 2 = 0) (hp3 : 705 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 705 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 705 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_706 (hp1 : 706 % 2 = 0) (hp3 : 706 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 706 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 706 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 9, 25, by decide⟩ hp2
private theorem exists_707 (hp1 : 707 % 2 = 0) (hp3 : 707 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 707 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 707 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_708 (hp1 : 708 % 2 = 0) (hp3 : 708 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 708 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 708 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 9, 25, by decide⟩ hp2
private theorem exists_709 (hp1 : 709 % 2 = 0) (hp3 : 709 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 709 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 709 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_710 (hp1 : 710 % 2 = 0) (hp3 : 710 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 710 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 710 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨3, 8, 22, by decide⟩ hp2
private theorem exists_711 (hp1 : 711 % 2 = 0) (hp3 : 711 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 711 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 711 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_712 (hp1 : 712 % 2 = 0) (hp3 : 712 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 712 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 712 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 6, 26, by decide⟩ hp2
private theorem exists_713 (hp1 : 713 % 2 = 0) (hp3 : 713 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 713 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 713 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_714 (hp1 : 714 % 2 = 0) (hp3 : 714 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 714 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 714 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 6, 26, by decide⟩ hp2
private theorem exists_715 (hp1 : 715 % 2 = 0) (hp3 : 715 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 715 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 715 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_716 (hp1 : 716 % 2 = 0) (hp3 : 716 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 716 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 716 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨3, 5, 23, by decide⟩ hp2
private theorem exists_717 (hp1 : 717 % 2 = 0) (hp3 : 717 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 717 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 717 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_718 (hp1 : 718 % 2 = 0) (hp3 : 718 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 718 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 718 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨5, 1, 4, 26, by decide, by decide, Or.inr ⟨1, by decide⟩, ⟨2, by decide⟩⟩
private theorem exists_719 (hp1 : 719 % 2 = 0) (hp3 : 719 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 719 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 719 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_720 (hp1 : 720 % 2 = 0) (hp3 : 720 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 720 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 720 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_721 (hp1 : 721 % 2 = 0) (hp3 : 721 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 721 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 721 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_722 (hp1 : 722 % 2 = 0) (hp3 : 722 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 722 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 722 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 19, 19, by decide⟩ hp2
private theorem exists_723 (hp1 : 723 % 2 = 0) (hp3 : 723 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 723 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 723 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_724 (hp1 : 724 % 2 = 0) (hp3 : 724 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 724 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 724 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 18, 20, by decide⟩ hp2
private theorem exists_725 (hp1 : 725 % 2 = 0) (hp3 : 725 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 725 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 725 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_726 (hp1 : 726 % 2 = 0) (hp3 : 726 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 726 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 726 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 18, 20, by decide⟩ hp2
private theorem exists_727 (hp1 : 727 % 2 = 0) (hp3 : 727 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 727 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 727 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_728 (hp1 : 728 % 2 = 0) (hp3 : 728 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 728 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 728 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨4, 0, 6, 26, by decide, by decide, Or.inl ⟨2, by decide⟩, ⟨2, by decide⟩⟩
private theorem exists_729 (hp1 : 729 % 2 = 0) (hp3 : 729 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 729 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 729 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_730 (hp1 : 730 % 2 = 0) (hp3 : 730 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 730 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 730 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 1, 27, by decide⟩ hp2
private theorem exists_731 (hp1 : 731 % 2 = 0) (hp3 : 731 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 731 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 731 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_732 (hp1 : 732 % 2 = 0) (hp3 : 732 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 732 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 732 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 1, 27, by decide⟩ hp2
private theorem exists_733 (hp1 : 733 % 2 = 0) (hp3 : 733 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 733 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 733 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_734 (hp1 : 734 % 2 = 0) (hp3 : 734 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 734 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 734 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨1, 0, 2, 27, by decide, by decide, Or.inl ⟨1, by decide⟩, ⟨1, by decide⟩⟩
private theorem exists_735 (hp1 : 735 % 2 = 0) (hp3 : 735 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 735 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 735 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_736 (hp1 : 736 % 2 = 0) (hp3 : 736 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 736 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 736 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_737 (hp1 : 737 % 2 = 0) (hp3 : 737 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 737 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 737 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_738 (hp1 : 738 % 2 = 0) (hp3 : 738 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 738 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 738 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 3, 27, by decide⟩ hp2
private theorem exists_739 (hp1 : 739 % 2 = 0) (hp3 : 739 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 739 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 739 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_740 (hp1 : 740 % 2 = 0) (hp3 : 740 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 740 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 740 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 8, 26, by decide⟩ hp2
private theorem exists_741 (hp1 : 741 % 2 = 0) (hp3 : 741 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 741 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 741 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_742 (hp1 : 742 % 2 = 0) (hp3 : 742 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 742 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 742 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 8, 26, by decide⟩ hp2
private theorem exists_743 (hp1 : 743 % 2 = 0) (hp3 : 743 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 743 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 743 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_744 (hp1 : 744 % 2 = 0) (hp3 : 744 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 744 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 744 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨2, 6, 26, by decide⟩ hp2
private theorem exists_745 (hp1 : 745 % 2 = 0) (hp3 : 745 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 745 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 745 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_746 (hp1 : 746 % 2 = 0) (hp3 : 746 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 746 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 746 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 11, 25, by decide⟩ hp2
private theorem exists_747 (hp1 : 747 % 2 = 0) (hp3 : 747 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 747 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 747 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_748 (hp1 : 748 % 2 = 0) (hp3 : 748 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 748 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 748 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 11, 25, by decide⟩ hp2
private theorem exists_749 (hp1 : 749 % 2 = 0) (hp3 : 749 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 749 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 749 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_750 (hp1 : 750 % 2 = 0) (hp3 : 750 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 750 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 750 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨2, 1, 4, 27, by decide, by decide, Or.inr ⟨1, by decide⟩, ⟨1, by decide⟩⟩
private theorem exists_751 (hp1 : 751 % 2 = 0) (hp3 : 751 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 751 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 751 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_752 (hp1 : 752 % 2 = 0) (hp3 : 752 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 752 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 752 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_753 (hp1 : 753 % 2 = 0) (hp3 : 753 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 753 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 753 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_754 (hp1 : 754 % 2 = 0) (hp3 : 754 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 754 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 754 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 5, 27, by decide⟩ hp2
private theorem exists_755 (hp1 : 755 % 2 = 0) (hp3 : 755 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 755 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 755 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_756 (hp1 : 756 % 2 = 0) (hp3 : 756 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 756 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 756 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 5, 27, by decide⟩ hp2
private theorem exists_757 (hp1 : 757 % 2 = 0) (hp3 : 757 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 757 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 757 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_758 (hp1 : 758 % 2 = 0) (hp3 : 758 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 758 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 758 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨3, 14, 20, by decide⟩ hp2
private theorem exists_759 (hp1 : 759 % 2 = 0) (hp3 : 759 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 759 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 759 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_760 (hp1 : 760 % 2 = 0) (hp3 : 760 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 760 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 760 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨8, 4, 2, 26, by decide, by decide, Or.inr ⟨2, by decide⟩, ⟨2, by decide⟩⟩
private theorem exists_761 (hp1 : 761 % 2 = 0) (hp3 : 761 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 761 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 761 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_762 (hp1 : 762 % 2 = 0) (hp3 : 762 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 762 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 762 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨2, 1, 27, by decide⟩ hp2
private theorem exists_763 (hp1 : 763 % 2 = 0) (hp3 : 763 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 763 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 763 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_764 (hp1 : 764 % 2 = 0) (hp3 : 764 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 764 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 764 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨5, 1, 3, 27, by decide, by decide, Or.inr ⟨1, by decide⟩, ⟨2, by decide⟩⟩
private theorem exists_765 (hp1 : 765 % 2 = 0) (hp3 : 765 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 765 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 765 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_766 (hp1 : 766 % 2 = 0) (hp3 : 766 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 766 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 766 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨1, 0, 6, 27, by decide, by decide, Or.inl ⟨1, by decide⟩, ⟨1, by decide⟩⟩
private theorem exists_767 (hp1 : 767 % 2 = 0) (hp3 : 767 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 767 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 767 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_768 (hp1 : 768 % 2 = 0) (hp3 : 768 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 768 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 768 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_769 (hp1 : 769 % 2 = 0) (hp3 : 769 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 769 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 769 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_770 (hp1 : 770 % 2 = 0) (hp3 : 770 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 770 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 770 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨2, 3, 27, by decide⟩ hp2
private theorem exists_771 (hp1 : 771 % 2 = 0) (hp3 : 771 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 771 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 771 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_772 (hp1 : 772 % 2 = 0) (hp3 : 772 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 772 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 772 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 14, 24, by decide⟩ hp2
private theorem exists_773 (hp1 : 773 % 2 = 0) (hp3 : 773 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 773 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 773 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_774 (hp1 : 774 % 2 = 0) (hp3 : 774 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 774 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 774 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 14, 24, by decide⟩ hp2
private theorem exists_775 (hp1 : 775 % 2 = 0) (hp3 : 775 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 775 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 775 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_776 (hp1 : 776 % 2 = 0) (hp3 : 776 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 776 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 776 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 10, 26, by decide⟩ hp2
private theorem exists_777 (hp1 : 777 % 2 = 0) (hp3 : 777 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 777 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 777 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_778 (hp1 : 778 % 2 = 0) (hp3 : 778 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 778 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 778 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 7, 27, by decide⟩ hp2
private theorem exists_779 (hp1 : 779 % 2 = 0) (hp3 : 779 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 779 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 779 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_780 (hp1 : 780 % 2 = 0) (hp3 : 780 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 780 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 780 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 7, 27, by decide⟩ hp2
private theorem exists_781 (hp1 : 781 % 2 = 0) (hp3 : 781 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 781 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 781 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_782 (hp1 : 782 % 2 = 0) (hp3 : 782 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 782 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 782 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨4, 3, 9, 26, by decide, by decide, Or.inl ⟨2, by decide⟩, ⟨1, by decide⟩⟩
private theorem exists_783 (hp1 : 783 % 2 = 0) (hp3 : 783 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 783 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 783 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_784 (hp1 : 784 % 2 = 0) (hp3 : 784 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 784 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 784 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_785 (hp1 : 785 % 2 = 0) (hp3 : 785 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 785 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 785 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_786 (hp1 : 786 % 2 = 0) (hp3 : 786 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 786 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 786 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 0, 28, by decide⟩ hp2
private theorem exists_787 (hp1 : 787 % 2 = 0) (hp3 : 787 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 787 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 787 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_788 (hp1 : 788 % 2 = 0) (hp3 : 788 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 788 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 788 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 2, 28, by decide⟩ hp2
private theorem exists_789 (hp1 : 789 % 2 = 0) (hp3 : 789 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 789 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 789 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_790 (hp1 : 790 % 2 = 0) (hp3 : 790 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 790 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 790 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 2, 28, by decide⟩ hp2
private theorem exists_791 (hp1 : 791 % 2 = 0) (hp3 : 791 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 791 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 791 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_792 (hp1 : 792 % 2 = 0) (hp3 : 792 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 792 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 792 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨4, 0, 10, 26, by decide, by decide, Or.inl ⟨2, by decide⟩, ⟨2, by decide⟩⟩
private theorem exists_793 (hp1 : 793 % 2 = 0) (hp3 : 793 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 793 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 793 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_794 (hp1 : 794 % 2 = 0) (hp3 : 794 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 794 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 794 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 13, 25, by decide⟩ hp2
private theorem exists_795 (hp1 : 795 % 2 = 0) (hp3 : 795 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 795 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 795 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_796 (hp1 : 796 % 2 = 0) (hp3 : 796 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 796 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 796 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 13, 25, by decide⟩ hp2
private theorem exists_797 (hp1 : 797 % 2 = 0) (hp3 : 797 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 797 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 797 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_798 (hp1 : 798 % 2 = 0) (hp3 : 798 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 798 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 798 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨1, 0, 11, 26, by decide, by decide, Or.inl ⟨1, by decide⟩, ⟨1, by decide⟩⟩
private theorem exists_799 (hp1 : 799 % 2 = 0) (hp3 : 799 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 799 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 799 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_800 (hp1 : 800 % 2 = 0) (hp3 : 800 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 800 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 800 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_801 (hp1 : 801 % 2 = 0) (hp3 : 801 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 801 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 801 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_802 (hp1 : 802 % 2 = 0) (hp3 : 802 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 802 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 802 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 19, 21, by decide⟩ hp2
private theorem exists_803 (hp1 : 803 % 2 = 0) (hp3 : 803 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 803 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 803 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_804 (hp1 : 804 % 2 = 0) (hp3 : 804 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 804 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 804 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 19, 21, by decide⟩ hp2
private theorem exists_805 (hp1 : 805 % 2 = 0) (hp3 : 805 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 805 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 805 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_806 (hp1 : 806 % 2 = 0) (hp3 : 806 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 806 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 806 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨2, 1, 15, 24, by decide, by decide, Or.inr ⟨1, by decide⟩, ⟨1, by decide⟩⟩
private theorem exists_807 (hp1 : 807 % 2 = 0) (hp3 : 807 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 807 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 807 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_808 (hp1 : 808 % 2 = 0) (hp3 : 808 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 808 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 808 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 18, 22, by decide⟩ hp2
private theorem exists_809 (hp1 : 809 % 2 = 0) (hp3 : 809 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 809 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 809 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_810 (hp1 : 810 % 2 = 0) (hp3 : 810 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 810 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 810 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 9, 27, by decide⟩ hp2
private theorem exists_811 (hp1 : 811 % 2 = 0) (hp3 : 811 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 811 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 811 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_812 (hp1 : 812 % 2 = 0) (hp3 : 812 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 812 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 812 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 9, 27, by decide⟩ hp2
private theorem exists_813 (hp1 : 813 % 2 = 0) (hp3 : 813 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 813 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 813 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_814 (hp1 : 814 % 2 = 0) (hp3 : 814 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 814 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 814 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨2, 1, 5, 28, by decide, by decide, Or.inr ⟨1, by decide⟩, ⟨1, by decide⟩⟩
private theorem exists_815 (hp1 : 815 % 2 = 0) (hp3 : 815 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 815 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 815 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_816 (hp1 : 816 % 2 = 0) (hp3 : 816 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 816 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 816 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_817 (hp1 : 817 % 2 = 0) (hp3 : 817 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 817 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 817 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_818 (hp1 : 818 % 2 = 0) (hp3 : 818 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 818 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 818 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 17, 23, by decide⟩ hp2
private theorem exists_819 (hp1 : 819 % 2 = 0) (hp3 : 819 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 819 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 819 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_820 (hp1 : 820 % 2 = 0) (hp3 : 820 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 820 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 820 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 6, 28, by decide⟩ hp2
private theorem exists_821 (hp1 : 821 % 2 = 0) (hp3 : 821 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 821 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 821 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_822 (hp1 : 822 % 2 = 0) (hp3 : 822 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 822 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 822 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 6, 28, by decide⟩ hp2
private theorem exists_823 (hp1 : 823 % 2 = 0) (hp3 : 823 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 823 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 823 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_824 (hp1 : 824 % 2 = 0) (hp3 : 824 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 824 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 824 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨4, 0, 18, 22, by decide, by decide, Or.inl ⟨2, by decide⟩, ⟨2, by decide⟩⟩
private theorem exists_825 (hp1 : 825 % 2 = 0) (hp3 : 825 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 825 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 825 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_826 (hp1 : 826 % 2 = 0) (hp3 : 826 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 826 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 826 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨2, 13, 25, by decide⟩ hp2
private theorem exists_827 (hp1 : 827 % 2 = 0) (hp3 : 827 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 827 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 827 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_828 (hp1 : 828 % 2 = 0) (hp3 : 828 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 828 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 828 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨3, 15, 21, by decide⟩ hp2
private theorem exists_829 (hp1 : 829 % 2 = 0) (hp3 : 829 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 829 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 829 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_830 (hp1 : 830 % 2 = 0) (hp3 : 830 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 830 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 830 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨1, 0, 10, 27, by decide, by decide, Or.inl ⟨1, by decide⟩, ⟨1, by decide⟩⟩
private theorem exists_831 (hp1 : 831 % 2 = 0) (hp3 : 831 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 831 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 831 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_832 (hp1 : 832 % 2 = 0) (hp3 : 832 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 832 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 832 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_833 (hp1 : 833 % 2 = 0) (hp3 : 833 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 833 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 833 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_834 (hp1 : 834 % 2 = 0) (hp3 : 834 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 834 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 834 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 16, 24, by decide⟩ hp2
private theorem exists_835 (hp1 : 835 % 2 = 0) (hp3 : 835 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 835 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 835 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_836 (hp1 : 836 % 2 = 0) (hp3 : 836 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 836 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 836 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨3, 7, 25, by decide⟩ hp2
private theorem exists_837 (hp1 : 837 % 2 = 0) (hp3 : 837 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 837 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 837 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_838 (hp1 : 838 % 2 = 0) (hp3 : 838 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 838 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 838 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨3, 0, 26, by decide⟩ hp2
private theorem exists_839 (hp1 : 839 % 2 = 0) (hp3 : 839 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 839 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 839 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_840 (hp1 : 840 % 2 = 0) (hp3 : 840 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 840 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 840 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨2, 18, 22, by decide⟩ hp2
private theorem exists_841 (hp1 : 841 % 2 = 0) (hp3 : 841 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 841 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 841 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_842 (hp1 : 842 % 2 = 0) (hp3 : 842 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 842 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 842 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 1, 29, by decide⟩ hp2
private theorem exists_843 (hp1 : 843 % 2 = 0) (hp3 : 843 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 843 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 843 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_844 (hp1 : 844 % 2 = 0) (hp3 : 844 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 844 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 844 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 1, 29, by decide⟩ hp2
private theorem exists_845 (hp1 : 845 % 2 = 0) (hp3 : 845 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 845 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 845 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_846 (hp1 : 846 % 2 = 0) (hp3 : 846 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 846 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 846 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨1, 0, 2, 29, by decide, by decide, Or.inl ⟨1, by decide⟩, ⟨1, by decide⟩⟩
private theorem exists_847 (hp1 : 847 % 2 = 0) (hp3 : 847 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 847 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 847 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_848 (hp1 : 848 % 2 = 0) (hp3 : 848 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 848 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 848 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_849 (hp1 : 849 % 2 = 0) (hp3 : 849 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 849 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 849 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_850 (hp1 : 850 % 2 = 0) (hp3 : 850 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 850 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 850 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 3, 29, by decide⟩ hp2
private theorem exists_851 (hp1 : 851 % 2 = 0) (hp3 : 851 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 851 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 851 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_852 (hp1 : 852 % 2 = 0) (hp3 : 852 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 852 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 852 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 3, 29, by decide⟩ hp2
private theorem exists_853 (hp1 : 853 % 2 = 0) (hp3 : 853 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 853 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 853 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_854 (hp1 : 854 % 2 = 0) (hp3 : 854 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 854 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 854 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨3, 4, 26, by decide⟩ hp2
private theorem exists_855 (hp1 : 855 % 2 = 0) (hp3 : 855 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 855 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 855 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_856 (hp1 : 856 % 2 = 0) (hp3 : 856 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 856 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 856 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨8, 4, 10, 26, by decide, by decide, Or.inr ⟨2, by decide⟩, ⟨2, by decide⟩⟩
private theorem exists_857 (hp1 : 857 % 2 = 0) (hp3 : 857 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 857 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 857 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_858 (hp1 : 858 % 2 = 0) (hp3 : 858 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 858 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 858 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨4, 11, 15, by decide⟩ hp2
private theorem exists_859 (hp1 : 859 % 2 = 0) (hp3 : 859 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 859 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 859 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_860 (hp1 : 860 % 2 = 0) (hp3 : 860 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 860 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 860 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨3, 13, 23, by decide⟩ hp2
private theorem exists_861 (hp1 : 861 % 2 = 0) (hp3 : 861 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 861 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 861 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_862 (hp1 : 862 % 2 = 0) (hp3 : 862 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 862 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 862 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨2, 1, 4, 29, by decide, by decide, Or.inr ⟨1, by decide⟩, ⟨1, by decide⟩⟩
private theorem exists_863 (hp1 : 863 % 2 = 0) (hp3 : 863 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 863 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 863 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_864 (hp1 : 864 % 2 = 0) (hp3 : 864 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 864 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 864 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_865 (hp1 : 865 % 2 = 0) (hp3 : 865 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 865 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 865 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_866 (hp1 : 866 % 2 = 0) (hp3 : 866 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 866 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 866 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 5, 29, by decide⟩ hp2
private theorem exists_867 (hp1 : 867 % 2 = 0) (hp3 : 867 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 867 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 867 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_868 (hp1 : 868 % 2 = 0) (hp3 : 868 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 868 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 868 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 5, 29, by decide⟩ hp2
private theorem exists_869 (hp1 : 869 % 2 = 0) (hp3 : 869 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 869 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 869 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_870 (hp1 : 870 % 2 = 0) (hp3 : 870 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 870 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 870 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨2, 1, 9, 28, by decide, by decide, Or.inr ⟨1, by decide⟩, ⟨1, by decide⟩⟩
private theorem exists_871 (hp1 : 871 % 2 = 0) (hp3 : 871 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 871 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 871 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_872 (hp1 : 872 % 2 = 0) (hp3 : 872 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 872 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 872 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 14, 26, by decide⟩ hp2
private theorem exists_873 (hp1 : 873 % 2 = 0) (hp3 : 873 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 873 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 873 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_874 (hp1 : 874 % 2 = 0) (hp3 : 874 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 874 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 874 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 14, 26, by decide⟩ hp2
private theorem exists_875 (hp1 : 875 % 2 = 0) (hp3 : 875 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 875 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 875 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_876 (hp1 : 876 % 2 = 0) (hp3 : 876 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 876 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 876 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨5, 1, 3, 29, by decide, by decide, Or.inr ⟨1, by decide⟩, ⟨2, by decide⟩⟩
private theorem exists_877 (hp1 : 877 % 2 = 0) (hp3 : 877 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 877 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 877 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_878 (hp1 : 878 % 2 = 0) (hp3 : 878 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 878 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 878 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨1, 0, 6, 29, by decide, by decide, Or.inl ⟨1, by decide⟩, ⟨1, by decide⟩⟩
private theorem exists_879 (hp1 : 879 % 2 = 0) (hp3 : 879 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 879 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 879 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_880 (hp1 : 880 % 2 = 0) (hp3 : 880 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 880 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 880 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_881 (hp1 : 881 % 2 = 0) (hp3 : 881 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 881 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 881 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_882 (hp1 : 882 % 2 = 0) (hp3 : 882 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 882 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 882 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 21, 21, by decide⟩ hp2
private theorem exists_883 (hp1 : 883 % 2 = 0) (hp3 : 883 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 883 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 883 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_884 (hp1 : 884 % 2 = 0) (hp3 : 884 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 884 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 884 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 10, 28, by decide⟩ hp2
private theorem exists_885 (hp1 : 885 % 2 = 0) (hp3 : 885 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 885 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 885 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_886 (hp1 : 886 % 2 = 0) (hp3 : 886 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 886 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 886 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 10, 28, by decide⟩ hp2
private theorem exists_887 (hp1 : 887 % 2 = 0) (hp3 : 887 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 887 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 887 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_888 (hp1 : 888 % 2 = 0) (hp3 : 888 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 888 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 888 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨4, 0, 14, 26, by decide, by decide, Or.inl ⟨2, by decide⟩, ⟨2, by decide⟩⟩
private theorem exists_889 (hp1 : 889 % 2 = 0) (hp3 : 889 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 889 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 889 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_890 (hp1 : 890 % 2 = 0) (hp3 : 890 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 890 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 890 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 7, 29, by decide⟩ hp2
private theorem exists_891 (hp1 : 891 % 2 = 0) (hp3 : 891 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 891 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 891 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_892 (hp1 : 892 % 2 = 0) (hp3 : 892 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 892 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 892 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨1, 7, 29, by decide⟩ hp2
private theorem exists_893 (hp1 : 893 % 2 = 0) (hp3 : 893 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 893 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 893 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_894 (hp1 : 894 % 2 = 0) (hp3 : 894 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 894 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 894 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact ⟨5, 4, 18, 23, by decide, by decide, Or.inr ⟨2, by decide⟩, ⟨1, by decide⟩⟩
private theorem exists_895 (hp1 : 895 % 2 = 0) (hp3 : 895 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 895 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 895 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_896 (hp1 : 896 % 2 = 0) (hp3 : 896 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 896 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 896 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) hp3
private theorem exists_897 (hp1 : 897 % 2 = 0) (hp3 : 897 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 897 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 897 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_898 (hp1 : 898 % 2 = 0) (hp3 : 898 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 898 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 898 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 13, 27, by decide⟩ hp2
private theorem exists_899 (hp1 : 899 % 2 = 0) (hp3 : 899 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 899 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 899 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_900 (hp1 : 900 % 2 = 0) (hp3 : 900 % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, 900 = 2*u^4+v^2+w^2)) : ∃ x y z w : ℕ, z ≤ w ∧ 900 = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) :=
  by exact absurd ⟨0, 0, 30, by decide⟩ hp2
private theorem exists_block_600_619 (n : ℕ) (hlo : 600 ≤ n) (hhi : n ≤ 619) (hp1 : n % 2 = 0) (hp3 : n % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, n = 2*u^4+v^2+w^2)) :
    ∃ x y z w : ℕ, z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) := by
  interval_cases n
  · exact exists_600 hp1 hp3 hp2
  · exact exists_601 hp1 hp3 hp2
  · exact exists_602 hp1 hp3 hp2
  · exact exists_603 hp1 hp3 hp2
  · exact exists_604 hp1 hp3 hp2
  · exact exists_605 hp1 hp3 hp2
  · exact exists_606 hp1 hp3 hp2
  · exact exists_607 hp1 hp3 hp2
  · exact exists_608 hp1 hp3 hp2
  · exact exists_609 hp1 hp3 hp2
  · exact exists_610 hp1 hp3 hp2
  · exact exists_611 hp1 hp3 hp2
  · exact exists_612 hp1 hp3 hp2
  · exact exists_613 hp1 hp3 hp2
  · exact exists_614 hp1 hp3 hp2
  · exact exists_615 hp1 hp3 hp2
  · exact exists_616 hp1 hp3 hp2
  · exact exists_617 hp1 hp3 hp2
  · exact exists_618 hp1 hp3 hp2
  · exact exists_619 hp1 hp3 hp2
private theorem exists_block_620_639 (n : ℕ) (hlo : 620 ≤ n) (hhi : n ≤ 639) (hp1 : n % 2 = 0) (hp3 : n % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, n = 2*u^4+v^2+w^2)) :
    ∃ x y z w : ℕ, z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) := by
  interval_cases n
  · exact exists_620 hp1 hp3 hp2
  · exact exists_621 hp1 hp3 hp2
  · exact exists_622 hp1 hp3 hp2
  · exact exists_623 hp1 hp3 hp2
  · exact exists_624 hp1 hp3 hp2
  · exact exists_625 hp1 hp3 hp2
  · exact exists_626 hp1 hp3 hp2
  · exact exists_627 hp1 hp3 hp2
  · exact exists_628 hp1 hp3 hp2
  · exact exists_629 hp1 hp3 hp2
  · exact exists_630 hp1 hp3 hp2
  · exact exists_631 hp1 hp3 hp2
  · exact exists_632 hp1 hp3 hp2
  · exact exists_633 hp1 hp3 hp2
  · exact exists_634 hp1 hp3 hp2
  · exact exists_635 hp1 hp3 hp2
  · exact exists_636 hp1 hp3 hp2
  · exact exists_637 hp1 hp3 hp2
  · exact exists_638 hp1 hp3 hp2
  · exact exists_639 hp1 hp3 hp2
private theorem exists_block_640_659 (n : ℕ) (hlo : 640 ≤ n) (hhi : n ≤ 659) (hp1 : n % 2 = 0) (hp3 : n % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, n = 2*u^4+v^2+w^2)) :
    ∃ x y z w : ℕ, z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) := by
  interval_cases n
  · exact exists_640 hp1 hp3 hp2
  · exact exists_641 hp1 hp3 hp2
  · exact exists_642 hp1 hp3 hp2
  · exact exists_643 hp1 hp3 hp2
  · exact exists_644 hp1 hp3 hp2
  · exact exists_645 hp1 hp3 hp2
  · exact exists_646 hp1 hp3 hp2
  · exact exists_647 hp1 hp3 hp2
  · exact exists_648 hp1 hp3 hp2
  · exact exists_649 hp1 hp3 hp2
  · exact exists_650 hp1 hp3 hp2
  · exact exists_651 hp1 hp3 hp2
  · exact exists_652 hp1 hp3 hp2
  · exact exists_653 hp1 hp3 hp2
  · exact exists_654 hp1 hp3 hp2
  · exact exists_655 hp1 hp3 hp2
  · exact exists_656 hp1 hp3 hp2
  · exact exists_657 hp1 hp3 hp2
  · exact exists_658 hp1 hp3 hp2
  · exact exists_659 hp1 hp3 hp2
private theorem exists_block_660_679 (n : ℕ) (hlo : 660 ≤ n) (hhi : n ≤ 679) (hp1 : n % 2 = 0) (hp3 : n % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, n = 2*u^4+v^2+w^2)) :
    ∃ x y z w : ℕ, z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) := by
  interval_cases n
  · exact exists_660 hp1 hp3 hp2
  · exact exists_661 hp1 hp3 hp2
  · exact exists_662 hp1 hp3 hp2
  · exact exists_663 hp1 hp3 hp2
  · exact exists_664 hp1 hp3 hp2
  · exact exists_665 hp1 hp3 hp2
  · exact exists_666 hp1 hp3 hp2
  · exact exists_667 hp1 hp3 hp2
  · exact exists_668 hp1 hp3 hp2
  · exact exists_669 hp1 hp3 hp2
  · exact exists_670 hp1 hp3 hp2
  · exact exists_671 hp1 hp3 hp2
  · exact exists_672 hp1 hp3 hp2
  · exact exists_673 hp1 hp3 hp2
  · exact exists_674 hp1 hp3 hp2
  · exact exists_675 hp1 hp3 hp2
  · exact exists_676 hp1 hp3 hp2
  · exact exists_677 hp1 hp3 hp2
  · exact exists_678 hp1 hp3 hp2
  · exact exists_679 hp1 hp3 hp2
private theorem exists_block_680_699 (n : ℕ) (hlo : 680 ≤ n) (hhi : n ≤ 699) (hp1 : n % 2 = 0) (hp3 : n % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, n = 2*u^4+v^2+w^2)) :
    ∃ x y z w : ℕ, z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) := by
  interval_cases n
  · exact exists_680 hp1 hp3 hp2
  · exact exists_681 hp1 hp3 hp2
  · exact exists_682 hp1 hp3 hp2
  · exact exists_683 hp1 hp3 hp2
  · exact exists_684 hp1 hp3 hp2
  · exact exists_685 hp1 hp3 hp2
  · exact exists_686 hp1 hp3 hp2
  · exact exists_687 hp1 hp3 hp2
  · exact exists_688 hp1 hp3 hp2
  · exact exists_689 hp1 hp3 hp2
  · exact exists_690 hp1 hp3 hp2
  · exact exists_691 hp1 hp3 hp2
  · exact exists_692 hp1 hp3 hp2
  · exact exists_693 hp1 hp3 hp2
  · exact exists_694 hp1 hp3 hp2
  · exact exists_695 hp1 hp3 hp2
  · exact exists_696 hp1 hp3 hp2
  · exact exists_697 hp1 hp3 hp2
  · exact exists_698 hp1 hp3 hp2
  · exact exists_699 hp1 hp3 hp2
private theorem exists_block_700_719 (n : ℕ) (hlo : 700 ≤ n) (hhi : n ≤ 719) (hp1 : n % 2 = 0) (hp3 : n % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, n = 2*u^4+v^2+w^2)) :
    ∃ x y z w : ℕ, z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) := by
  interval_cases n
  · exact exists_700 hp1 hp3 hp2
  · exact exists_701 hp1 hp3 hp2
  · exact exists_702 hp1 hp3 hp2
  · exact exists_703 hp1 hp3 hp2
  · exact exists_704 hp1 hp3 hp2
  · exact exists_705 hp1 hp3 hp2
  · exact exists_706 hp1 hp3 hp2
  · exact exists_707 hp1 hp3 hp2
  · exact exists_708 hp1 hp3 hp2
  · exact exists_709 hp1 hp3 hp2
  · exact exists_710 hp1 hp3 hp2
  · exact exists_711 hp1 hp3 hp2
  · exact exists_712 hp1 hp3 hp2
  · exact exists_713 hp1 hp3 hp2
  · exact exists_714 hp1 hp3 hp2
  · exact exists_715 hp1 hp3 hp2
  · exact exists_716 hp1 hp3 hp2
  · exact exists_717 hp1 hp3 hp2
  · exact exists_718 hp1 hp3 hp2
  · exact exists_719 hp1 hp3 hp2
private theorem exists_block_720_739 (n : ℕ) (hlo : 720 ≤ n) (hhi : n ≤ 739) (hp1 : n % 2 = 0) (hp3 : n % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, n = 2*u^4+v^2+w^2)) :
    ∃ x y z w : ℕ, z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) := by
  interval_cases n
  · exact exists_720 hp1 hp3 hp2
  · exact exists_721 hp1 hp3 hp2
  · exact exists_722 hp1 hp3 hp2
  · exact exists_723 hp1 hp3 hp2
  · exact exists_724 hp1 hp3 hp2
  · exact exists_725 hp1 hp3 hp2
  · exact exists_726 hp1 hp3 hp2
  · exact exists_727 hp1 hp3 hp2
  · exact exists_728 hp1 hp3 hp2
  · exact exists_729 hp1 hp3 hp2
  · exact exists_730 hp1 hp3 hp2
  · exact exists_731 hp1 hp3 hp2
  · exact exists_732 hp1 hp3 hp2
  · exact exists_733 hp1 hp3 hp2
  · exact exists_734 hp1 hp3 hp2
  · exact exists_735 hp1 hp3 hp2
  · exact exists_736 hp1 hp3 hp2
  · exact exists_737 hp1 hp3 hp2
  · exact exists_738 hp1 hp3 hp2
  · exact exists_739 hp1 hp3 hp2
private theorem exists_block_740_759 (n : ℕ) (hlo : 740 ≤ n) (hhi : n ≤ 759) (hp1 : n % 2 = 0) (hp3 : n % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, n = 2*u^4+v^2+w^2)) :
    ∃ x y z w : ℕ, z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) := by
  interval_cases n
  · exact exists_740 hp1 hp3 hp2
  · exact exists_741 hp1 hp3 hp2
  · exact exists_742 hp1 hp3 hp2
  · exact exists_743 hp1 hp3 hp2
  · exact exists_744 hp1 hp3 hp2
  · exact exists_745 hp1 hp3 hp2
  · exact exists_746 hp1 hp3 hp2
  · exact exists_747 hp1 hp3 hp2
  · exact exists_748 hp1 hp3 hp2
  · exact exists_749 hp1 hp3 hp2
  · exact exists_750 hp1 hp3 hp2
  · exact exists_751 hp1 hp3 hp2
  · exact exists_752 hp1 hp3 hp2
  · exact exists_753 hp1 hp3 hp2
  · exact exists_754 hp1 hp3 hp2
  · exact exists_755 hp1 hp3 hp2
  · exact exists_756 hp1 hp3 hp2
  · exact exists_757 hp1 hp3 hp2
  · exact exists_758 hp1 hp3 hp2
  · exact exists_759 hp1 hp3 hp2
private theorem exists_block_760_779 (n : ℕ) (hlo : 760 ≤ n) (hhi : n ≤ 779) (hp1 : n % 2 = 0) (hp3 : n % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, n = 2*u^4+v^2+w^2)) :
    ∃ x y z w : ℕ, z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) := by
  interval_cases n
  · exact exists_760 hp1 hp3 hp2
  · exact exists_761 hp1 hp3 hp2
  · exact exists_762 hp1 hp3 hp2
  · exact exists_763 hp1 hp3 hp2
  · exact exists_764 hp1 hp3 hp2
  · exact exists_765 hp1 hp3 hp2
  · exact exists_766 hp1 hp3 hp2
  · exact exists_767 hp1 hp3 hp2
  · exact exists_768 hp1 hp3 hp2
  · exact exists_769 hp1 hp3 hp2
  · exact exists_770 hp1 hp3 hp2
  · exact exists_771 hp1 hp3 hp2
  · exact exists_772 hp1 hp3 hp2
  · exact exists_773 hp1 hp3 hp2
  · exact exists_774 hp1 hp3 hp2
  · exact exists_775 hp1 hp3 hp2
  · exact exists_776 hp1 hp3 hp2
  · exact exists_777 hp1 hp3 hp2
  · exact exists_778 hp1 hp3 hp2
  · exact exists_779 hp1 hp3 hp2
private theorem exists_block_780_799 (n : ℕ) (hlo : 780 ≤ n) (hhi : n ≤ 799) (hp1 : n % 2 = 0) (hp3 : n % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, n = 2*u^4+v^2+w^2)) :
    ∃ x y z w : ℕ, z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) := by
  interval_cases n
  · exact exists_780 hp1 hp3 hp2
  · exact exists_781 hp1 hp3 hp2
  · exact exists_782 hp1 hp3 hp2
  · exact exists_783 hp1 hp3 hp2
  · exact exists_784 hp1 hp3 hp2
  · exact exists_785 hp1 hp3 hp2
  · exact exists_786 hp1 hp3 hp2
  · exact exists_787 hp1 hp3 hp2
  · exact exists_788 hp1 hp3 hp2
  · exact exists_789 hp1 hp3 hp2
  · exact exists_790 hp1 hp3 hp2
  · exact exists_791 hp1 hp3 hp2
  · exact exists_792 hp1 hp3 hp2
  · exact exists_793 hp1 hp3 hp2
  · exact exists_794 hp1 hp3 hp2
  · exact exists_795 hp1 hp3 hp2
  · exact exists_796 hp1 hp3 hp2
  · exact exists_797 hp1 hp3 hp2
  · exact exists_798 hp1 hp3 hp2
  · exact exists_799 hp1 hp3 hp2
private theorem exists_block_800_819 (n : ℕ) (hlo : 800 ≤ n) (hhi : n ≤ 819) (hp1 : n % 2 = 0) (hp3 : n % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, n = 2*u^4+v^2+w^2)) :
    ∃ x y z w : ℕ, z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) := by
  interval_cases n
  · exact exists_800 hp1 hp3 hp2
  · exact exists_801 hp1 hp3 hp2
  · exact exists_802 hp1 hp3 hp2
  · exact exists_803 hp1 hp3 hp2
  · exact exists_804 hp1 hp3 hp2
  · exact exists_805 hp1 hp3 hp2
  · exact exists_806 hp1 hp3 hp2
  · exact exists_807 hp1 hp3 hp2
  · exact exists_808 hp1 hp3 hp2
  · exact exists_809 hp1 hp3 hp2
  · exact exists_810 hp1 hp3 hp2
  · exact exists_811 hp1 hp3 hp2
  · exact exists_812 hp1 hp3 hp2
  · exact exists_813 hp1 hp3 hp2
  · exact exists_814 hp1 hp3 hp2
  · exact exists_815 hp1 hp3 hp2
  · exact exists_816 hp1 hp3 hp2
  · exact exists_817 hp1 hp3 hp2
  · exact exists_818 hp1 hp3 hp2
  · exact exists_819 hp1 hp3 hp2
private theorem exists_block_820_839 (n : ℕ) (hlo : 820 ≤ n) (hhi : n ≤ 839) (hp1 : n % 2 = 0) (hp3 : n % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, n = 2*u^4+v^2+w^2)) :
    ∃ x y z w : ℕ, z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) := by
  interval_cases n
  · exact exists_820 hp1 hp3 hp2
  · exact exists_821 hp1 hp3 hp2
  · exact exists_822 hp1 hp3 hp2
  · exact exists_823 hp1 hp3 hp2
  · exact exists_824 hp1 hp3 hp2
  · exact exists_825 hp1 hp3 hp2
  · exact exists_826 hp1 hp3 hp2
  · exact exists_827 hp1 hp3 hp2
  · exact exists_828 hp1 hp3 hp2
  · exact exists_829 hp1 hp3 hp2
  · exact exists_830 hp1 hp3 hp2
  · exact exists_831 hp1 hp3 hp2
  · exact exists_832 hp1 hp3 hp2
  · exact exists_833 hp1 hp3 hp2
  · exact exists_834 hp1 hp3 hp2
  · exact exists_835 hp1 hp3 hp2
  · exact exists_836 hp1 hp3 hp2
  · exact exists_837 hp1 hp3 hp2
  · exact exists_838 hp1 hp3 hp2
  · exact exists_839 hp1 hp3 hp2
private theorem exists_block_840_859 (n : ℕ) (hlo : 840 ≤ n) (hhi : n ≤ 859) (hp1 : n % 2 = 0) (hp3 : n % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, n = 2*u^4+v^2+w^2)) :
    ∃ x y z w : ℕ, z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) := by
  interval_cases n
  · exact exists_840 hp1 hp3 hp2
  · exact exists_841 hp1 hp3 hp2
  · exact exists_842 hp1 hp3 hp2
  · exact exists_843 hp1 hp3 hp2
  · exact exists_844 hp1 hp3 hp2
  · exact exists_845 hp1 hp3 hp2
  · exact exists_846 hp1 hp3 hp2
  · exact exists_847 hp1 hp3 hp2
  · exact exists_848 hp1 hp3 hp2
  · exact exists_849 hp1 hp3 hp2
  · exact exists_850 hp1 hp3 hp2
  · exact exists_851 hp1 hp3 hp2
  · exact exists_852 hp1 hp3 hp2
  · exact exists_853 hp1 hp3 hp2
  · exact exists_854 hp1 hp3 hp2
  · exact exists_855 hp1 hp3 hp2
  · exact exists_856 hp1 hp3 hp2
  · exact exists_857 hp1 hp3 hp2
  · exact exists_858 hp1 hp3 hp2
  · exact exists_859 hp1 hp3 hp2
private theorem exists_block_860_879 (n : ℕ) (hlo : 860 ≤ n) (hhi : n ≤ 879) (hp1 : n % 2 = 0) (hp3 : n % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, n = 2*u^4+v^2+w^2)) :
    ∃ x y z w : ℕ, z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) := by
  interval_cases n
  · exact exists_860 hp1 hp3 hp2
  · exact exists_861 hp1 hp3 hp2
  · exact exists_862 hp1 hp3 hp2
  · exact exists_863 hp1 hp3 hp2
  · exact exists_864 hp1 hp3 hp2
  · exact exists_865 hp1 hp3 hp2
  · exact exists_866 hp1 hp3 hp2
  · exact exists_867 hp1 hp3 hp2
  · exact exists_868 hp1 hp3 hp2
  · exact exists_869 hp1 hp3 hp2
  · exact exists_870 hp1 hp3 hp2
  · exact exists_871 hp1 hp3 hp2
  · exact exists_872 hp1 hp3 hp2
  · exact exists_873 hp1 hp3 hp2
  · exact exists_874 hp1 hp3 hp2
  · exact exists_875 hp1 hp3 hp2
  · exact exists_876 hp1 hp3 hp2
  · exact exists_877 hp1 hp3 hp2
  · exact exists_878 hp1 hp3 hp2
  · exact exists_879 hp1 hp3 hp2
private theorem exists_block_880_899 (n : ℕ) (hlo : 880 ≤ n) (hhi : n ≤ 899) (hp1 : n % 2 = 0) (hp3 : n % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, n = 2*u^4+v^2+w^2)) :
    ∃ x y z w : ℕ, z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) := by
  interval_cases n
  · exact exists_880 hp1 hp3 hp2
  · exact exists_881 hp1 hp3 hp2
  · exact exists_882 hp1 hp3 hp2
  · exact exists_883 hp1 hp3 hp2
  · exact exists_884 hp1 hp3 hp2
  · exact exists_885 hp1 hp3 hp2
  · exact exists_886 hp1 hp3 hp2
  · exact exists_887 hp1 hp3 hp2
  · exact exists_888 hp1 hp3 hp2
  · exact exists_889 hp1 hp3 hp2
  · exact exists_890 hp1 hp3 hp2
  · exact exists_891 hp1 hp3 hp2
  · exact exists_892 hp1 hp3 hp2
  · exact exists_893 hp1 hp3 hp2
  · exact exists_894 hp1 hp3 hp2
  · exact exists_895 hp1 hp3 hp2
  · exact exists_896 hp1 hp3 hp2
  · exact exists_897 hp1 hp3 hp2
  · exact exists_898 hp1 hp3 hp2
  · exact exists_899 hp1 hp3 hp2
private theorem exists_block_900_900 (n : ℕ) (hlo : 900 ≤ n) (hhi : n ≤ 900) (hp1 : n % 2 = 0) (hp3 : n % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, n = 2*u^4+v^2+w^2)) :
    ∃ x y z w : ℕ, z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) := by
  interval_cases n
  · exact exists_900 hp1 hp3 hp2

private theorem exists_of_range (n : ℕ) (hn : 599 < n) (hN : n ≤ 900) (hp1 : n % 2 = 0) (hp3 : n % 16 ≠ 0) (hp2 : (¬ ∃ u v w : ℕ, n = 2*u^4+v^2+w^2)) :
    ∃ x y z w : ℕ, z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ) := by
  rcases Nat.lt_or_ge n 620 with h620 | h620
  · exact exists_block_600_619 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h620) hp1 hp3 hp2
  rcases Nat.lt_or_ge n 640 with h640 | h640
  · exact exists_block_620_639 n h620 (Nat.lt_succ_iff.mp h640) hp1 hp3 hp2
  rcases Nat.lt_or_ge n 660 with h660 | h660
  · exact exists_block_640_659 n h640 (Nat.lt_succ_iff.mp h660) hp1 hp3 hp2
  rcases Nat.lt_or_ge n 680 with h680 | h680
  · exact exists_block_660_679 n h660 (Nat.lt_succ_iff.mp h680) hp1 hp3 hp2
  rcases Nat.lt_or_ge n 700 with h700 | h700
  · exact exists_block_680_699 n h680 (Nat.lt_succ_iff.mp h700) hp1 hp3 hp2
  rcases Nat.lt_or_ge n 720 with h720 | h720
  · exact exists_block_700_719 n h700 (Nat.lt_succ_iff.mp h720) hp1 hp3 hp2
  rcases Nat.lt_or_ge n 740 with h740 | h740
  · exact exists_block_720_739 n h720 (Nat.lt_succ_iff.mp h740) hp1 hp3 hp2
  rcases Nat.lt_or_ge n 760 with h760 | h760
  · exact exists_block_740_759 n h740 (Nat.lt_succ_iff.mp h760) hp1 hp3 hp2
  rcases Nat.lt_or_ge n 780 with h780 | h780
  · exact exists_block_760_779 n h760 (Nat.lt_succ_iff.mp h780) hp1 hp3 hp2
  rcases Nat.lt_or_ge n 800 with h800 | h800
  · exact exists_block_780_799 n h780 (Nat.lt_succ_iff.mp h800) hp1 hp3 hp2
  rcases Nat.lt_or_ge n 820 with h820 | h820
  · exact exists_block_800_819 n h800 (Nat.lt_succ_iff.mp h820) hp1 hp3 hp2
  rcases Nat.lt_or_ge n 840 with h840 | h840
  · exact exists_block_820_839 n h820 (Nat.lt_succ_iff.mp h840) hp1 hp3 hp2
  rcases Nat.lt_or_ge n 860 with h860 | h860
  · exact exists_block_840_859 n h840 (Nat.lt_succ_iff.mp h860) hp1 hp3 hp2
  rcases Nat.lt_or_ge n 880 with h880 | h880
  · exact exists_block_860_879 n h860 (Nat.lt_succ_iff.mp h880) hp1 hp3 hp2
  rcases Nat.lt_or_ge n 900 with h900 | h900
  · exact exists_block_880_899 n h880 (Nat.lt_succ_iff.mp h900) hp1 hp3 hp2
  exact exists_block_900_900 n h900 hN hp1 hp3 hp2

def H1 : Prop :=
  ∀ n : ℕ, 599 < n → n ≤ 900 → n % 2 = 0 → n % 16 ≠ 0 → (¬ ∃ u v w : ℕ, n = 2*u^4+v^2+w^2) → ∃ x y z w : ℕ, z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 900 < n → n % 2 = 0 → n % 16 ≠ 0 → (¬ ∃ u v w : ℕ, n = 2*u^4+v^2+w^2) → ∃ x y z w : ℕ, z ≤ w ∧ n = x^2+y^2+z^2+w^2 ∧ (IsSquare x ∨ IsSquare y) ∧ IsSquare (x-y : ℤ)

theorem H1_holds : H1 := by
  intro n hn hN hp1 hp3 hp2
  exact exists_of_range n hn hN hp1 hp3 hp2

theorem main : H1 → H2 → OMA.R_oeis_a300708_R1_H2_R1.H2 := by
  intro h1 h2 n hn hp1 hp3 hp2
  rcases Nat.lt_or_ge 900 n with h | h
  · exact h2 n h hp1 hp3 hp2
  · exact h1 n hn h hp1 hp3 hp2

end OMA.R_oeis_a300708_R1_H2_R1_H2_R1
