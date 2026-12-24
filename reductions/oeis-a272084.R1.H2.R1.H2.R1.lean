import OMAReductions.R_oeis_a272084_R1_H2_R1
import Mathlib

/-
  Explicit witnesses for 600 < n ≤ 900 of H2 of oeis-a272084.R1.H2.R1; cases excluded by side hypotheses are discharged by contradiction.
  The leftover is the same statement for n > 900.
-/

namespace OMA.R_oeis_a272084_R1_H2_R1_H2_R1

private theorem exists_601 (hp1 : 601 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 601 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 601 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 601 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_602 (hp1 : 602 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 602 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 602 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 602 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨11, 16, 0, 15, by decide, by decide, ⟨42, by decide⟩⟩
private theorem exists_603 (hp1 : 603 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 603 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 603 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 603 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_604 (hp1 : 604 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 604 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 604 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 604 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_605 (hp1 : 605 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 605 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 605 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 605 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_606 (hp1 : 606 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 606 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 606 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 606 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨13, 17, 2, 12, by decide, by decide, ⟨51, by decide⟩⟩
private theorem exists_607 (hp1 : 607 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 607 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 607 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 607 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_608 (hp1 : 608 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 608 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 608 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 608 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_609 (hp1 : 609 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 609 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 609 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 609 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_610 (hp1 : 610 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 610 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 610 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 610 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact absurd ⟨23, 9, by decide, by decide⟩ hp2
private theorem exists_611 (hp1 : 611 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 611 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 611 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 611 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_612 (hp1 : 612 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 612 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 612 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 612 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_613 (hp1 : 613 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 613 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 613 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 613 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_614 (hp1 : 614 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 614 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 614 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 614 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨17, 17, 0, 6, by decide, by decide, ⟨51, by decide⟩⟩
private theorem exists_615 (hp1 : 615 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 615 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 615 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 615 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_616 (hp1 : 616 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 616 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 616 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 616 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_617 (hp1 : 617 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 617 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 617 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 617 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_618 (hp1 : 618 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 618 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 618 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 618 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨19, 0, 1, 16, by decide, by decide, ⟨42, by decide⟩⟩
private theorem exists_619 (hp1 : 619 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 619 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 619 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 619 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_620 (hp1 : 620 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 620 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 620 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 620 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_621 (hp1 : 621 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 621 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 621 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 621 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_622 (hp1 : 622 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 622 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 622 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 622 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨4, 22, 1, 11, by decide, by decide, ⟨52, by decide⟩⟩
private theorem exists_623 (hp1 : 623 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 623 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 623 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 623 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_624 (hp1 : 624 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 624 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 624 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 624 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_625 (hp1 : 625 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 625 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 625 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 625 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_626 (hp1 : 626 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 626 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 626 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 626 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact absurd ⟨25, 1, by decide, by decide⟩ hp2
private theorem exists_627 (hp1 : 627 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 627 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 627 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 627 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_628 (hp1 : 628 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 628 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 628 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 628 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_629 (hp1 : 629 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 629 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 629 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 629 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_630 (hp1 : 630 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 630 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 630 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 630 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨17, 1, 4, 18, by decide, by decide, ⟨51, by decide⟩⟩
private theorem exists_631 (hp1 : 631 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 631 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 631 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 631 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_632 (hp1 : 632 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 632 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 632 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 632 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_633 (hp1 : 633 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 633 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 633 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 633 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_634 (hp1 : 634 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 634 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 634 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 634 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact absurd ⟨25, 3, by decide, by decide⟩ hp2
private theorem exists_635 (hp1 : 635 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 635 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 635 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 635 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_636 (hp1 : 636 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 636 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 636 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 636 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_637 (hp1 : 637 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 637 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 637 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 637 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_638 (hp1 : 638 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 638 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 638 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 638 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨1, 21, 0, 14, by decide, by decide, ⟨47, by decide⟩⟩
private theorem exists_639 (hp1 : 639 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 639 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 639 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 639 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_640 (hp1 : 640 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 640 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 640 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 640 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_641 (hp1 : 641 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 641 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 641 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 641 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_642 (hp1 : 642 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 642 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 642 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 642 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨17, 17, 0, 8, by decide, by decide, ⟨51, by decide⟩⟩
private theorem exists_643 (hp1 : 643 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 643 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 643 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 643 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_644 (hp1 : 644 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 644 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 644 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 644 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_645 (hp1 : 645 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 645 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 645 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 645 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_646 (hp1 : 646 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 646 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 646 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 646 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨15, 15, 0, 14, by decide, by decide, ⟨45, by decide⟩⟩
private theorem exists_647 (hp1 : 647 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 647 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 647 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 647 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_648 (hp1 : 648 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 648 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 648 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 648 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_649 (hp1 : 649 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 649 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 649 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 649 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_650 (hp1 : 650 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 650 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 650 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 650 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact absurd ⟨25, 5, by decide, by decide⟩ hp2
private theorem exists_651 (hp1 : 651 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 651 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 651 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 651 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_652 (hp1 : 652 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 652 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 652 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 652 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_653 (hp1 : 653 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 653 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 653 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 653 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_654 (hp1 : 654 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 654 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 654 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 654 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨11, 7, 0, 22, by decide, by decide, ⟨27, by decide⟩⟩
private theorem exists_655 (hp1 : 655 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 655 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 655 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 655 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_656 (hp1 : 656 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 656 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 656 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 656 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_657 (hp1 : 657 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 657 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 657 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 657 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_658 (hp1 : 658 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 658 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 658 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 658 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨13, 22, 1, 2, by decide, by decide, ⟨56, by decide⟩⟩
private theorem exists_659 (hp1 : 659 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 659 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 659 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 659 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_660 (hp1 : 660 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 660 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 660 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 660 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_661 (hp1 : 661 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 661 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 661 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 661 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_662 (hp1 : 662 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 662 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 662 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 662 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨13, 13, 0, 18, by decide, by decide, ⟨39, by decide⟩⟩
private theorem exists_663 (hp1 : 663 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 663 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 663 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 663 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_664 (hp1 : 664 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 664 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 664 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 664 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_665 (hp1 : 665 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 665 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 665 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 665 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_666 (hp1 : 666 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 666 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 666 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 666 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact absurd ⟨21, 15, by decide, by decide⟩ hp2
private theorem exists_667 (hp1 : 667 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 667 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 667 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 667 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_668 (hp1 : 668 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 668 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 668 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 668 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_669 (hp1 : 669 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 669 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 669 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 669 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_670 (hp1 : 670 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 670 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 670 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 670 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨17, 11, 2, 16, by decide, by decide, ⟨49, by decide⟩⟩
private theorem exists_671 (hp1 : 671 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 671 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 671 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 671 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_672 (hp1 : 672 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 672 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 672 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 672 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_673 (hp1 : 673 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 673 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 673 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 673 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_674 (hp1 : 674 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 674 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 674 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 674 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact absurd ⟨25, 7, by decide, by decide⟩ hp2
private theorem exists_675 (hp1 : 675 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 675 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 675 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 675 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_676 (hp1 : 676 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 676 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 676 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 676 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_677 (hp1 : 677 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 677 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 677 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 677 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_678 (hp1 : 678 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 678 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 678 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 678 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨17, 17, 0, 10, by decide, by decide, ⟨51, by decide⟩⟩
private theorem exists_679 (hp1 : 679 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 679 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 679 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 679 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_680 (hp1 : 680 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 680 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 680 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 680 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_681 (hp1 : 681 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 681 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 681 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 681 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_682 (hp1 : 682 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 682 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 682 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 682 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨1, 22, 1, 14, by decide, by decide, ⟨52, by decide⟩⟩
private theorem exists_683 (hp1 : 683 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 683 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 683 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 683 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_684 (hp1 : 684 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 684 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 684 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 684 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_685 (hp1 : 685 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 685 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 685 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 685 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_686 (hp1 : 686 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 686 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 686 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 686 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨7, 21, 0, 14, by decide, by decide, ⟨49, by decide⟩⟩
private theorem exists_687 (hp1 : 687 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 687 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 687 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 687 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_688 (hp1 : 688 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 688 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 688 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 688 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_689 (hp1 : 689 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 689 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 689 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 689 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_690 (hp1 : 690 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 690 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 690 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 690 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨1, 8, 0, 25, by decide, by decide, ⟨18, by decide⟩⟩
private theorem exists_691 (hp1 : 691 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 691 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 691 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 691 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_692 (hp1 : 692 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 692 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 692 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 692 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_693 (hp1 : 693 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 693 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 693 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 693 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_694 (hp1 : 694 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 694 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 694 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 694 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨3, 3, 0, 26, by decide, by decide, ⟨9, by decide⟩⟩
private theorem exists_695 (hp1 : 695 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 695 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 695 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 695 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_696 (hp1 : 696 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 696 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 696 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 696 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_697 (hp1 : 697 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 697 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 697 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 697 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_698 (hp1 : 698 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 698 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 698 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 698 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact absurd ⟨23, 13, by decide, by decide⟩ hp2
private theorem exists_699 (hp1 : 699 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 699 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 699 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 699 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_700 (hp1 : 700 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 700 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 700 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 700 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_701 (hp1 : 701 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 701 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 701 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 701 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_702 (hp1 : 702 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 702 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 702 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 702 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨12, 14, 1, 19, by decide, by decide, ⟨44, by decide⟩⟩
private theorem exists_703 (hp1 : 703 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 703 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 703 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 703 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_704 (hp1 : 704 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 704 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 704 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 704 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_705 (hp1 : 705 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 705 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 705 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 705 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_706 (hp1 : 706 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 706 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 706 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 706 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact absurd ⟨25, 9, by decide, by decide⟩ hp2
private theorem exists_707 (hp1 : 707 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 707 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 707 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 707 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_708 (hp1 : 708 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 708 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 708 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 708 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_709 (hp1 : 709 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 709 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 709 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 709 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_710 (hp1 : 710 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 710 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 710 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 710 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨16, 2, 3, 21, by decide, by decide, ⟨48, by decide⟩⟩
private theorem exists_711 (hp1 : 711 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 711 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 711 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 711 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_712 (hp1 : 712 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 712 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 712 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 712 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_713 (hp1 : 713 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 713 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 713 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 713 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_714 (hp1 : 714 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 714 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 714 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 714 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨19, 8, 0, 17, by decide, by decide, ⟨42, by decide⟩⟩
private theorem exists_715 (hp1 : 715 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 715 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 715 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 715 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_716 (hp1 : 716 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 716 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 716 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 716 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_717 (hp1 : 717 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 717 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 717 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 717 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_718 (hp1 : 718 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 718 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 718 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 718 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨13, 23, 2, 4, by decide, by decide, ⟨59, by decide⟩⟩
private theorem exists_719 (hp1 : 719 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 719 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 719 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 719 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_720 (hp1 : 720 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 720 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 720 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 720 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_721 (hp1 : 721 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 721 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 721 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 721 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_722 (hp1 : 722 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 722 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 722 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 722 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact absurd ⟨19, 19, by decide, by decide⟩ hp2
private theorem exists_723 (hp1 : 723 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 723 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 723 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 723 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_724 (hp1 : 724 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 724 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 724 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 724 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_725 (hp1 : 725 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 725 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 725 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 725 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_726 (hp1 : 726 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 726 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 726 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 726 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨19, 19, 0, 2, by decide, by decide, ⟨57, by decide⟩⟩
private theorem exists_727 (hp1 : 727 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 727 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 727 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 727 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_728 (hp1 : 728 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 728 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 728 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 728 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_729 (hp1 : 729 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 729 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 729 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 729 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_730 (hp1 : 730 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 730 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 730 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 730 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact absurd ⟨27, 1, by decide, by decide⟩ hp2
private theorem exists_731 (hp1 : 731 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 731 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 731 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 731 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_732 (hp1 : 732 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 732 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 732 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 732 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_733 (hp1 : 733 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 733 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 733 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 733 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_734 (hp1 : 734 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 734 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 734 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 734 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨5, 15, 0, 22, by decide, by decide, ⟨35, by decide⟩⟩
private theorem exists_735 (hp1 : 735 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 735 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 735 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 735 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_736 (hp1 : 736 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 736 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 736 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 736 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_737 (hp1 : 737 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 737 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 737 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 737 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_738 (hp1 : 738 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 738 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 738 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 738 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact absurd ⟨27, 3, by decide, by decide⟩ hp2
private theorem exists_739 (hp1 : 739 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 739 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 739 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 739 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_740 (hp1 : 740 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 740 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 740 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 740 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_741 (hp1 : 741 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 741 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 741 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 741 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_742 (hp1 : 742 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 742 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 742 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 742 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨7, 9, 6, 24, by decide, by decide, ⟨59, by decide⟩⟩
private theorem exists_743 (hp1 : 743 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 743 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 743 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 743 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_744 (hp1 : 744 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 744 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 744 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 744 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_745 (hp1 : 745 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 745 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 745 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 745 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_746 (hp1 : 746 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 746 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 746 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 746 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact absurd ⟨25, 11, by decide, by decide⟩ hp2
private theorem exists_747 (hp1 : 747 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 747 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 747 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 747 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_748 (hp1 : 748 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 748 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 748 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 748 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_749 (hp1 : 749 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 749 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 749 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 749 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_750 (hp1 : 750 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 750 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 750 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 750 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨20, 10, 5, 15, by decide, by decide, ⟨60, by decide⟩⟩
private theorem exists_751 (hp1 : 751 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 751 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 751 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 751 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_752 (hp1 : 752 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 752 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 752 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 752 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_753 (hp1 : 753 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 753 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 753 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 753 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_754 (hp1 : 754 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 754 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 754 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 754 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact absurd ⟨27, 5, by decide, by decide⟩ hp2
private theorem exists_755 (hp1 : 755 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 755 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 755 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 755 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_756 (hp1 : 756 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 756 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 756 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 756 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_757 (hp1 : 757 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 757 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 757 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 757 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_758 (hp1 : 758 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 758 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 758 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 758 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨19, 19, 0, 6, by decide, by decide, ⟨57, by decide⟩⟩
private theorem exists_759 (hp1 : 759 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 759 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 759 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 759 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_760 (hp1 : 760 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 760 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 760 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 760 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_761 (hp1 : 761 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 761 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 761 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 761 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_762 (hp1 : 762 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 762 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 762 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 762 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨16, 8, 1, 21, by decide, by decide, ⟨42, by decide⟩⟩
private theorem exists_763 (hp1 : 763 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 763 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 763 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 763 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_764 (hp1 : 764 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 764 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 764 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 764 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_765 (hp1 : 765 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 765 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 765 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 765 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_766 (hp1 : 766 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 766 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 766 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 766 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨1, 21, 0, 18, by decide, by decide, ⟨47, by decide⟩⟩
private theorem exists_767 (hp1 : 767 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 767 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 767 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 767 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_768 (hp1 : 768 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 768 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 768 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 768 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_769 (hp1 : 769 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 769 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 769 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 769 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_770 (hp1 : 770 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 770 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 770 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 770 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨27, 6, 1, 2, by decide, by decide, ⟨56, by decide⟩⟩
private theorem exists_771 (hp1 : 771 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 771 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 771 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 771 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_772 (hp1 : 772 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 772 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 772 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 772 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_773 (hp1 : 773 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 773 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 773 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 773 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_774 (hp1 : 774 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 774 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 774 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 774 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨17, 17, 0, 14, by decide, by decide, ⟨51, by decide⟩⟩
private theorem exists_775 (hp1 : 775 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 775 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 775 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 775 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_776 (hp1 : 776 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 776 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 776 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 776 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_777 (hp1 : 777 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 777 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 777 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 777 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_778 (hp1 : 778 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 778 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 778 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 778 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact absurd ⟨27, 7, by decide, by decide⟩ hp2
private theorem exists_779 (hp1 : 779 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 779 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 779 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 779 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_780 (hp1 : 780 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 780 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 780 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 780 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_781 (hp1 : 781 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 781 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 781 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 781 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_782 (hp1 : 782 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 782 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 782 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 782 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨4, 6, 1, 27, by decide, by decide, ⟨28, by decide⟩⟩
private theorem exists_783 (hp1 : 783 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 783 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 783 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 783 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_784 (hp1 : 784 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 784 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 784 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 784 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_785 (hp1 : 785 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 785 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 785 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 785 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_786 (hp1 : 786 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 786 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 786 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 786 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨19, 19, 0, 8, by decide, by decide, ⟨57, by decide⟩⟩
private theorem exists_787 (hp1 : 787 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 787 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 787 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 787 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_788 (hp1 : 788 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 788 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 788 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 788 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_789 (hp1 : 789 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 789 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 789 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 789 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_790 (hp1 : 790 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 790 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 790 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 790 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨17, 17, 4, 14, by decide, by decide, ⟨61, by decide⟩⟩
private theorem exists_791 (hp1 : 791 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 791 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 791 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 791 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_792 (hp1 : 792 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 792 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 792 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 792 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_793 (hp1 : 793 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 793 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 793 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 793 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_794 (hp1 : 794 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 794 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 794 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 794 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact absurd ⟨25, 13, by decide, by decide⟩ hp2
private theorem exists_795 (hp1 : 795 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 795 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 795 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 795 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_796 (hp1 : 796 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 796 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 796 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 796 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_797 (hp1 : 797 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 797 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 797 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 797 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_798 (hp1 : 798 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 798 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 798 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 798 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨0, 26, 1, 11, by decide, by decide, ⟨60, by decide⟩⟩
private theorem exists_799 (hp1 : 799 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 799 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 799 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 799 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_800 (hp1 : 800 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 800 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 800 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 800 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_801 (hp1 : 801 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 801 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 801 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 801 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_802 (hp1 : 802 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 802 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 802 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 802 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact absurd ⟨21, 19, by decide, by decide⟩ hp2
private theorem exists_803 (hp1 : 803 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 803 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 803 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 803 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_804 (hp1 : 804 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 804 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 804 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 804 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_805 (hp1 : 805 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 805 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 805 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 805 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_806 (hp1 : 806 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 806 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 806 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 806 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨11, 3, 0, 26, by decide, by decide, ⟨23, by decide⟩⟩
private theorem exists_807 (hp1 : 807 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 807 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 807 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 807 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_808 (hp1 : 808 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 808 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 808 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 808 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_809 (hp1 : 809 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 809 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 809 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 809 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_810 (hp1 : 810 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 810 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 810 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 810 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact absurd ⟨27, 9, by decide, by decide⟩ hp2
private theorem exists_811 (hp1 : 811 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 811 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 811 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 811 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_812 (hp1 : 812 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 812 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 812 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 812 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_813 (hp1 : 813 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 813 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 813 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 813 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_814 (hp1 : 814 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 814 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 814 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 814 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨9, 27, 0, 2, by decide, by decide, ⟨63, by decide⟩⟩
private theorem exists_815 (hp1 : 815 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 815 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 815 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 815 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_816 (hp1 : 816 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 816 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 816 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 816 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_817 (hp1 : 817 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 817 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 817 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 817 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_818 (hp1 : 818 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 818 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 818 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 818 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact absurd ⟨23, 17, by decide, by decide⟩ hp2
private theorem exists_819 (hp1 : 819 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 819 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 819 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 819 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_820 (hp1 : 820 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 820 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 820 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 820 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_821 (hp1 : 821 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 821 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 821 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 821 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_822 (hp1 : 822 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 822 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 822 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 822 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨19, 19, 0, 10, by decide, by decide, ⟨57, by decide⟩⟩
private theorem exists_823 (hp1 : 823 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 823 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 823 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 823 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_824 (hp1 : 824 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 824 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 824 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 824 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_825 (hp1 : 825 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 825 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 825 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 825 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_826 (hp1 : 826 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 826 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 826 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 826 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨9, 27, 0, 4, by decide, by decide, ⟨63, by decide⟩⟩
private theorem exists_827 (hp1 : 827 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 827 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 827 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 827 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_828 (hp1 : 828 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 828 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 828 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 828 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_829 (hp1 : 829 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 829 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 829 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 829 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_830 (hp1 : 830 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 830 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 830 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 830 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨27, 9, 2, 4, by decide, by decide, ⟨59, by decide⟩⟩
private theorem exists_831 (hp1 : 831 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 831 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 831 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 831 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_832 (hp1 : 832 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 832 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 832 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 832 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_833 (hp1 : 833 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 833 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 833 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 833 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_834 (hp1 : 834 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 834 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 834 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 834 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨17, 17, 0, 16, by decide, by decide, ⟨51, by decide⟩⟩
private theorem exists_835 (hp1 : 835 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 835 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 835 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 835 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_836 (hp1 : 836 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 836 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 836 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 836 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_837 (hp1 : 837 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 837 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 837 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 837 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_838 (hp1 : 838 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 838 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 838 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 838 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨9, 9, 0, 26, by decide, by decide, ⟨27, by decide⟩⟩
private theorem exists_839 (hp1 : 839 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 839 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 839 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 839 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_840 (hp1 : 840 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 840 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 840 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 840 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_841 (hp1 : 841 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 841 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 841 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 841 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_842 (hp1 : 842 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 842 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 842 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 842 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact absurd ⟨29, 1, by decide, by decide⟩ hp2
private theorem exists_843 (hp1 : 843 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 843 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 843 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 843 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_844 (hp1 : 844 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 844 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 844 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 844 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_845 (hp1 : 845 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 845 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 845 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 845 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_846 (hp1 : 846 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 846 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 846 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 846 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨9, 27, 0, 6, by decide, by decide, ⟨63, by decide⟩⟩
private theorem exists_847 (hp1 : 847 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 847 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 847 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 847 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_848 (hp1 : 848 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 848 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 848 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 848 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_849 (hp1 : 849 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 849 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 849 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 849 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_850 (hp1 : 850 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 850 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 850 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 850 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact absurd ⟨29, 3, by decide, by decide⟩ hp2
private theorem exists_851 (hp1 : 851 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 851 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 851 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 851 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_852 (hp1 : 852 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 852 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 852 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 852 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_853 (hp1 : 853 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 853 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 853 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 853 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_854 (hp1 : 854 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 854 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 854 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 854 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨14, 24, 1, 9, by decide, by decide, ⟨62, by decide⟩⟩
private theorem exists_855 (hp1 : 855 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 855 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 855 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 855 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_856 (hp1 : 856 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 856 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 856 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 856 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_857 (hp1 : 857 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 857 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 857 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 857 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_858 (hp1 : 858 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 858 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 858 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 858 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨21, 20, 1, 4, by decide, by decide, ⟨62, by decide⟩⟩
private theorem exists_859 (hp1 : 859 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 859 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 859 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 859 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_860 (hp1 : 860 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 860 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 860 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 860 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_861 (hp1 : 861 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 861 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 861 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 861 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_862 (hp1 : 862 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 862 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 862 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 862 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨2, 4, 1, 29, by decide, by decide, ⟨26, by decide⟩⟩
private theorem exists_863 (hp1 : 863 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 863 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 863 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 863 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_864 (hp1 : 864 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 864 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 864 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 864 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_865 (hp1 : 865 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 865 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 865 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 865 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_866 (hp1 : 866 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 866 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 866 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 866 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact absurd ⟨29, 5, by decide, by decide⟩ hp2
private theorem exists_867 (hp1 : 867 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 867 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 867 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 867 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_868 (hp1 : 868 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 868 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 868 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 868 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_869 (hp1 : 869 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 869 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 869 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 869 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_870 (hp1 : 870 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 870 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 870 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 870 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨12, 26, 1, 7, by decide, by decide, ⟨64, by decide⟩⟩
private theorem exists_871 (hp1 : 871 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 871 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 871 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 871 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_872 (hp1 : 872 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 872 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 872 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 872 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_873 (hp1 : 873 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 873 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 873 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 873 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_874 (hp1 : 874 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 874 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 874 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 874 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨9, 27, 0, 8, by decide, by decide, ⟨63, by decide⟩⟩
private theorem exists_875 (hp1 : 875 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 875 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 875 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 875 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_876 (hp1 : 876 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 876 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 876 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 876 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_877 (hp1 : 877 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 877 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 877 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 877 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_878 (hp1 : 878 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 878 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 878 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 878 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨26, 12, 3, 7, by decide, by decide, ⟨62, by decide⟩⟩
private theorem exists_879 (hp1 : 879 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 879 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 879 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 879 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_880 (hp1 : 880 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 880 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 880 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 880 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_881 (hp1 : 881 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 881 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 881 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 881 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_882 (hp1 : 882 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 882 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 882 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 882 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact absurd ⟨21, 21, by decide, by decide⟩ hp2
private theorem exists_883 (hp1 : 883 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 883 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 883 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 883 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_884 (hp1 : 884 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 884 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 884 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 884 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_885 (hp1 : 885 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 885 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 885 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 885 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_886 (hp1 : 886 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 886 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 886 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 886 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨21, 21, 0, 2, by decide, by decide, ⟨63, by decide⟩⟩
private theorem exists_887 (hp1 : 887 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 887 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 887 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 887 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_888 (hp1 : 888 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 888 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 888 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 888 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_889 (hp1 : 889 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 889 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 889 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 889 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_890 (hp1 : 890 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 890 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 890 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 890 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact absurd ⟨29, 7, by decide, by decide⟩ hp2
private theorem exists_891 (hp1 : 891 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 891 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 891 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 891 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_892 (hp1 : 892 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 892 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 892 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 892 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_893 (hp1 : 893 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 893 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 893 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 893 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_894 (hp1 : 894 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 894 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 894 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 894 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact ⟨8, 10, 1, 27, by decide, by decide, ⟨36, by decide⟩⟩
private theorem exists_895 (hp1 : 895 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 895 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 895 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 895 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_896 (hp1 : 896 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 896 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 896 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 896 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_897 (hp1 : 897 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 897 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 897 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 897 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_898 (hp1 : 898 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 898 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 898 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 898 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by exact absurd ⟨27, 13, by decide, by decide⟩ hp2
private theorem exists_899 (hp1 : 899 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 899 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 899 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 899 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_900 (hp1 : 900 % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ 900 = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ 900 = 21*u^2)) : ∃ x y z w : ℕ, z < w ∧ 900 = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_block_601_620 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 620) (hp1 : n % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ n = 21*u^2)) :
    ∃ x y z w : ℕ, z < w ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) := by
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
private theorem exists_block_621_640 (n : ℕ) (hlo : 621 ≤ n) (hhi : n ≤ 640) (hp1 : n % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ n = 21*u^2)) :
    ∃ x y z w : ℕ, z < w ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) := by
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
private theorem exists_block_641_660 (n : ℕ) (hlo : 641 ≤ n) (hhi : n ≤ 660) (hp1 : n % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ n = 21*u^2)) :
    ∃ x y z w : ℕ, z < w ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) := by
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
private theorem exists_block_661_680 (n : ℕ) (hlo : 661 ≤ n) (hhi : n ≤ 680) (hp1 : n % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ n = 21*u^2)) :
    ∃ x y z w : ℕ, z < w ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) := by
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
private theorem exists_block_681_700 (n : ℕ) (hlo : 681 ≤ n) (hhi : n ≤ 700) (hp1 : n % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ n = 21*u^2)) :
    ∃ x y z w : ℕ, z < w ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) := by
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
private theorem exists_block_701_720 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 720) (hp1 : n % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ n = 21*u^2)) :
    ∃ x y z w : ℕ, z < w ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) := by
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
private theorem exists_block_721_740 (n : ℕ) (hlo : 721 ≤ n) (hhi : n ≤ 740) (hp1 : n % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ n = 21*u^2)) :
    ∃ x y z w : ℕ, z < w ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) := by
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
private theorem exists_block_741_760 (n : ℕ) (hlo : 741 ≤ n) (hhi : n ≤ 760) (hp1 : n % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ n = 21*u^2)) :
    ∃ x y z w : ℕ, z < w ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) := by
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
private theorem exists_block_761_780 (n : ℕ) (hlo : 761 ≤ n) (hhi : n ≤ 780) (hp1 : n % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ n = 21*u^2)) :
    ∃ x y z w : ℕ, z < w ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) := by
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
private theorem exists_block_781_800 (n : ℕ) (hlo : 781 ≤ n) (hhi : n ≤ 800) (hp1 : n % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ n = 21*u^2)) :
    ∃ x y z w : ℕ, z < w ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) := by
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
private theorem exists_block_801_820 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 820) (hp1 : n % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ n = 21*u^2)) :
    ∃ x y z w : ℕ, z < w ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) := by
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
private theorem exists_block_821_840 (n : ℕ) (hlo : 821 ≤ n) (hhi : n ≤ 840) (hp1 : n % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ n = 21*u^2)) :
    ∃ x y z w : ℕ, z < w ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) := by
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
private theorem exists_block_841_860 (n : ℕ) (hlo : 841 ≤ n) (hhi : n ≤ 860) (hp1 : n % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ n = 21*u^2)) :
    ∃ x y z w : ℕ, z < w ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) := by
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
private theorem exists_block_861_880 (n : ℕ) (hlo : 861 ≤ n) (hhi : n ≤ 880) (hp1 : n % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ n = 21*u^2)) :
    ∃ x y z w : ℕ, z < w ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) := by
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
private theorem exists_block_881_900 (n : ℕ) (hlo : 881 ≤ n) (hhi : n ≤ 900) (hp1 : n % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ n = 21*u^2)) :
    ∃ x y z w : ℕ, z < w ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) := by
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

private theorem exists_of_range (n : ℕ) (hn : 600 < n) (hN : n ≤ 900) (hp1 : n % 4 = 2) (hp2 : (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2)) (hp3 : (¬ ∃ u : ℕ, 0 < u ∧ n = 21*u^2)) :
    ∃ x y z w : ℕ, z < w ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w) := by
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
  ∀ n : ℕ, 600 < n → n ≤ 900 → n % 4 = 2 → (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2) → (¬ ∃ u : ℕ, 0 < u ∧ n = 21*u^2) → ∃ x y z w : ℕ, z < w ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w)

def H2 : Prop :=
  ∀ n : ℕ, 900 < n → n % 4 = 2 → (¬ ∃ a b : ℕ, 0 < b ∧ n = a^2+b^2) → (¬ ∃ u : ℕ, 0 < u ∧ n = 21*u^2) → ∃ x y z w : ℕ, z < w ∧ n = x^2+y^2+z^2+w^2 ∧ IsSquare (4*x^2+5*y^2+20*z*w)

theorem H1_holds : H1 := by
  intro n hn hN hp1 hp2 hp3
  exact exists_of_range n hn hN hp1 hp2 hp3

theorem main : H1 → H2 → OMA.R_oeis_a272084_R1_H2_R1.H2 := by
  intro h1 h2 n hn hp1 hp2 hp3
  rcases Nat.lt_or_ge 900 n with h | h
  · exact h2 n h hp1 hp2 hp3
  · exact h1 n hn h hp1 hp2 hp3

end OMA.R_oeis_a272084_R1_H2_R1_H2_R1
