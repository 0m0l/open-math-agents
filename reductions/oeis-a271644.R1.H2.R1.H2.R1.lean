import OMAReductions.R_oeis_a271644_R1_H2_R1
import Mathlib

/-
  Explicit witnesses for 600 < n ≤ 900 of H2 of oeis-a271644.R1.H2.R1; cases excluded by side hypotheses are discharged by contradiction.
  The leftover is the same statement for n > 900.
-/

namespace OMA.R_oeis_a271644_R1_H2_R1_H2_R1

private theorem exists_601 (hp1 : 601 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 601 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 601 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 601 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_602 (hp1 : 602 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 602 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 602 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 602 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨1, 4, 21, 12, by decide, by decide, ⟨26, by decide⟩⟩
private theorem exists_603 (hp1 : 603 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 603 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 603 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 603 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_604 (hp1 : 604 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 604 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 604 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 604 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_605 (hp1 : 605 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 605 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 605 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 605 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_606 (hp1 : 606 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 606 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 606 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 606 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inr ⟨1, 11, by decide, by decide⟩) hp2
private theorem exists_607 (hp1 : 607 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 607 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 607 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 607 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_608 (hp1 : 608 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 608 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 608 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 608 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_609 (hp1 : 609 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 609 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 609 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 609 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_610 (hp1 : 610 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 610 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 610 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 610 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨1, 8, 4, 23, by decide, by decide, ⟨16, by decide⟩⟩
private theorem exists_611 (hp1 : 611 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 611 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 611 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 611 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_612 (hp1 : 612 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 612 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 612 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 612 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_613 (hp1 : 613 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 613 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 613 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 613 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_614 (hp1 : 614 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 614 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 614 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 614 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inr ⟨3, 11, by decide, by decide⟩) hp2
private theorem exists_615 (hp1 : 615 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 615 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 615 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 615 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_616 (hp1 : 616 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 616 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 616 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 616 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_617 (hp1 : 617 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 617 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 617 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 617 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_618 (hp1 : 618 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 618 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 618 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 618 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨1, 16, 0, 19, by decide, by decide, ⟨4, by decide⟩⟩
private theorem exists_619 (hp1 : 619 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 619 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 619 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 619 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_620 (hp1 : 620 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 620 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 620 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 620 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_621 (hp1 : 621 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 621 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 621 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 621 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_622 (hp1 : 622 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 622 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 622 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 622 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨1, 4, 11, 22, by decide, by decide, ⟨24, by decide⟩⟩
private theorem exists_623 (hp1 : 623 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 623 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 623 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 623 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_624 (hp1 : 624 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 624 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 624 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 624 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_625 (hp1 : 625 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 625 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 625 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 625 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_626 (hp1 : 626 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 626 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 626 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 626 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inl ⟨5, 24, by decide, by decide⟩) hp2
private theorem exists_627 (hp1 : 627 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 627 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 627 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 627 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_628 (hp1 : 628 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 628 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 628 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 628 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_629 (hp1 : 629 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 629 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 629 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 629 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_630 (hp1 : 630 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 630 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 630 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 630 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inr ⟨5, 11, by decide, by decide⟩) hp2
private theorem exists_631 (hp1 : 631 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 631 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 631 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 631 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_632 (hp1 : 632 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 632 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 632 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 632 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_633 (hp1 : 633 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 633 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 633 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 633 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_634 (hp1 : 634 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 634 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 634 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 634 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨2, 13, 19, 10, by decide, by decide, ⟨30, by decide⟩⟩
private theorem exists_635 (hp1 : 635 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 635 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 635 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 635 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_636 (hp1 : 636 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 636 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 636 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 636 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_637 (hp1 : 637 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 637 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 637 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 637 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_638 (hp1 : 638 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 638 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 638 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 638 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨1, 24, 5, 6, by decide, by decide, ⟨18, by decide⟩⟩
private theorem exists_639 (hp1 : 639 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 639 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 639 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 639 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_640 (hp1 : 640 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 640 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 640 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 640 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_641 (hp1 : 641 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 641 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 641 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 641 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_642 (hp1 : 642 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 642 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 642 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 642 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inl ⟨11, 20, by decide, by decide⟩) hp2
private theorem exists_643 (hp1 : 643 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 643 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 643 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 643 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_644 (hp1 : 644 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 644 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 644 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 644 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_645 (hp1 : 645 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 645 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 645 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 645 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_646 (hp1 : 646 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 646 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 646 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 646 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inl ⟨9, 22, by decide, by decide⟩) hp2
private theorem exists_647 (hp1 : 647 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 647 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 647 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 647 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_648 (hp1 : 648 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 648 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 648 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 648 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_649 (hp1 : 649 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 649 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 649 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 649 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_650 (hp1 : 650 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 650 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 650 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 650 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨2, 9, 9, 22, by decide, by decide, ⟨24, by decide⟩⟩
private theorem exists_651 (hp1 : 651 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 651 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 651 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 651 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_652 (hp1 : 652 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 652 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 652 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 652 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_653 (hp1 : 653 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 653 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 653 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 653 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_654 (hp1 : 654 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 654 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 654 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 654 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inr ⟨7, 11, by decide, by decide⟩) hp2
private theorem exists_655 (hp1 : 655 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 655 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 655 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 655 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_656 (hp1 : 656 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 656 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 656 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 656 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_657 (hp1 : 657 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 657 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 657 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 657 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_658 (hp1 : 658 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 658 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 658 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 658 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨1, 9, 0, 24, by decide, by decide, ⟨3, by decide⟩⟩
private theorem exists_659 (hp1 : 659 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 659 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 659 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 659 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_660 (hp1 : 660 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 660 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 660 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 660 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_661 (hp1 : 661 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 661 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 661 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 661 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_662 (hp1 : 662 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 662 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 662 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 662 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inl ⟨13, 18, by decide, by decide⟩) hp2
private theorem exists_663 (hp1 : 663 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 663 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 663 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 663 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_664 (hp1 : 664 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 664 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 664 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 664 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_665 (hp1 : 665 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 665 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 665 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 665 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_666 (hp1 : 666 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 666 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 666 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 666 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨4, 25, 0, 5, by decide, by decide, ⟨10, by decide⟩⟩
private theorem exists_667 (hp1 : 667 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 667 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 667 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 667 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_668 (hp1 : 668 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 668 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 668 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 668 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_669 (hp1 : 669 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 669 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 669 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 669 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_670 (hp1 : 670 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 670 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 670 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 670 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inr ⟨25, 3, by decide, by decide⟩) hp2
private theorem exists_671 (hp1 : 671 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 671 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 671 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 671 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_672 (hp1 : 672 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 672 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 672 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 672 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_673 (hp1 : 673 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 673 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 673 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 673 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_674 (hp1 : 674 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 674 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 674 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 674 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inl ⟨7, 24, by decide, by decide⟩) hp2
private theorem exists_675 (hp1 : 675 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 675 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 675 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 675 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_676 (hp1 : 676 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 676 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 676 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 676 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_677 (hp1 : 677 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 677 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 677 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 677 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_678 (hp1 : 678 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 678 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 678 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 678 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inl ⟨1, 26, by decide, by decide⟩) hp2
private theorem exists_679 (hp1 : 679 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 679 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 679 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 679 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_680 (hp1 : 680 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 680 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 680 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 680 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_681 (hp1 : 681 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 681 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 681 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 681 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_682 (hp1 : 682 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 682 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 682 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 682 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨1, 16, 8, 19, by decide, by decide, ⟨24, by decide⟩⟩
private theorem exists_683 (hp1 : 683 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 683 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 683 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 683 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_684 (hp1 : 684 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 684 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 684 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 684 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_685 (hp1 : 685 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 685 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 685 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 685 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_686 (hp1 : 686 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 686 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 686 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 686 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inr ⟨9, 11, by decide, by decide⟩) hp2
private theorem exists_687 (hp1 : 687 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 687 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 687 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 687 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_688 (hp1 : 688 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 688 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 688 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 688 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_689 (hp1 : 689 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 689 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 689 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 689 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_690 (hp1 : 690 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 690 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 690 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 690 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨1, 0, 8, 25, by decide, by decide, ⟨20, by decide⟩⟩
private theorem exists_691 (hp1 : 691 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 691 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 691 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 691 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_692 (hp1 : 692 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 692 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 692 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 692 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_693 (hp1 : 693 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 693 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 693 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 693 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_694 (hp1 : 694 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 694 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 694 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 694 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inl ⟨3, 26, by decide, by decide⟩) hp2
private theorem exists_695 (hp1 : 695 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 695 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 695 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 695 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_696 (hp1 : 696 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 696 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 696 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 696 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_697 (hp1 : 697 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 697 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 697 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 697 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_698 (hp1 : 698 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 698 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 698 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 698 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨1, 16, 0, 21, by decide, by decide, ⟨4, by decide⟩⟩
private theorem exists_699 (hp1 : 699 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 699 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 699 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 699 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_700 (hp1 : 700 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 700 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 700 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 700 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_701 (hp1 : 701 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 701 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 701 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 701 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_702 (hp1 : 702 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 702 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 702 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 702 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨1, 21, 2, 16, by decide, by decide, ⟨13, by decide⟩⟩
private theorem exists_703 (hp1 : 703 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 703 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 703 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 703 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_704 (hp1 : 704 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 704 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 704 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 704 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_705 (hp1 : 705 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 705 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 705 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 705 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_706 (hp1 : 706 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 706 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 706 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 706 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inl ⟨15, 16, by decide, by decide⟩) hp2
private theorem exists_707 (hp1 : 707 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 707 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 707 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 707 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_708 (hp1 : 708 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 708 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 708 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 708 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_709 (hp1 : 709 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 709 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 709 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 709 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_710 (hp1 : 710 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 710 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 710 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 710 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨3, 11, 16, 18, by decide, by decide, ⟨31, by decide⟩⟩
private theorem exists_711 (hp1 : 711 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 711 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 711 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 711 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_712 (hp1 : 712 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 712 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 712 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 712 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_713 (hp1 : 713 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 713 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 713 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 713 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_714 (hp1 : 714 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 714 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 714 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 714 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨2, 5, 3, 26, by decide, by decide, ⟨14, by decide⟩⟩
private theorem exists_715 (hp1 : 715 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 715 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 715 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 715 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_716 (hp1 : 716 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 716 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 716 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 716 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_717 (hp1 : 717 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 717 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 717 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 717 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_718 (hp1 : 718 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 718 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 718 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 718 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨4, 13, 2, 23, by decide, by decide, ⟨14, by decide⟩⟩
private theorem exists_719 (hp1 : 719 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 719 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 719 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 719 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_720 (hp1 : 720 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 720 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 720 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 720 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_721 (hp1 : 721 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 721 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 721 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 721 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_722 (hp1 : 722 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 722 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 722 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 722 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inl ⟨17, 12, by decide, by decide⟩) hp2
private theorem exists_723 (hp1 : 723 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 723 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 723 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 723 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_724 (hp1 : 724 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 724 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 724 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 724 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_725 (hp1 : 725 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 725 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 725 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 725 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_726 (hp1 : 726 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 726 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 726 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 726 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inl ⟨5, 26, by decide, by decide⟩) hp2
private theorem exists_727 (hp1 : 727 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 727 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 727 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 727 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_728 (hp1 : 728 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 728 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 728 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 728 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_729 (hp1 : 729 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 729 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 729 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 729 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_730 (hp1 : 730 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 730 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 730 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 730 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨1, 0, 0, 27, by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_731 (hp1 : 731 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 731 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 731 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 731 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_732 (hp1 : 732 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 732 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 732 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 732 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_733 (hp1 : 733 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 733 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 733 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 733 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_734 (hp1 : 734 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 734 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 734 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 734 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inr ⟨27, 1, by decide, by decide⟩) hp2
private theorem exists_735 (hp1 : 735 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 735 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 735 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 735 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_736 (hp1 : 736 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 736 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 736 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 736 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_737 (hp1 : 737 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 737 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 737 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 737 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_738 (hp1 : 738 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 738 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 738 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 738 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inl ⟨9, 24, by decide, by decide⟩) hp2
private theorem exists_739 (hp1 : 739 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 739 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 739 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 739 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_740 (hp1 : 740 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 740 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 740 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 740 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_741 (hp1 : 741 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 741 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 741 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 741 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_742 (hp1 : 742 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 742 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 742 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 742 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨1, 4, 26, 7, by decide, by decide, ⟨24, by decide⟩⟩
private theorem exists_743 (hp1 : 743 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 743 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 743 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 743 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_744 (hp1 : 744 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 744 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 744 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 744 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_745 (hp1 : 745 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 745 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 745 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 745 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_746 (hp1 : 746 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 746 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 746 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 746 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨1, 4, 0, 27, by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_747 (hp1 : 747 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 747 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 747 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 747 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_748 (hp1 : 748 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 748 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 748 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 748 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_749 (hp1 : 749 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 749 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 749 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 749 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_750 (hp1 : 750 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 750 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 750 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 750 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inr ⟨25, 5, by decide, by decide⟩) hp2
private theorem exists_751 (hp1 : 751 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 751 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 751 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 751 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_752 (hp1 : 752 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 752 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 752 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 752 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_753 (hp1 : 753 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 753 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 753 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 753 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_754 (hp1 : 754 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 754 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 754 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 754 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨2, 19, 17, 10, by decide, by decide, ⟨32, by decide⟩⟩
private theorem exists_755 (hp1 : 755 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 755 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 755 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 755 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_756 (hp1 : 756 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 756 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 756 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 756 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_757 (hp1 : 757 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 757 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 757 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 757 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_758 (hp1 : 758 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 758 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 758 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 758 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inl ⟨19, 6, by decide, by decide⟩) hp2
private theorem exists_759 (hp1 : 759 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 759 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 759 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 759 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_760 (hp1 : 760 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 760 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 760 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 760 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_761 (hp1 : 761 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 761 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 761 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 761 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_762 (hp1 : 762 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 762 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 762 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 762 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨1, 16, 21, 8, by decide, by decide, ⟨32, by decide⟩⟩
private theorem exists_763 (hp1 : 763 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 763 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 763 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 763 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_764 (hp1 : 764 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 764 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 764 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 764 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_765 (hp1 : 765 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 765 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 765 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 765 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_766 (hp1 : 766 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 766 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 766 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 766 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inr ⟨19, 9, by decide, by decide⟩) hp2
private theorem exists_767 (hp1 : 767 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 767 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 767 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 767 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_768 (hp1 : 768 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 768 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 768 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 768 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_769 (hp1 : 769 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 769 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 769 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 769 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_770 (hp1 : 770 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 770 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 770 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 770 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨1, 25, 0, 12, by decide, by decide, ⟨5, by decide⟩⟩
private theorem exists_771 (hp1 : 771 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 771 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 771 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 771 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_772 (hp1 : 772 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 772 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 772 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 772 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_773 (hp1 : 773 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 773 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 773 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 773 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_774 (hp1 : 774 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 774 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 774 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 774 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inl ⟨7, 26, by decide, by decide⟩) hp2
private theorem exists_775 (hp1 : 775 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 775 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 775 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 775 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_776 (hp1 : 776 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 776 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 776 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 776 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_777 (hp1 : 777 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 777 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 777 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 777 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_778 (hp1 : 778 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 778 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 778 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 778 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨2, 1, 17, 22, by decide, by decide, ⟨28, by decide⟩⟩
private theorem exists_779 (hp1 : 779 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 779 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 779 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 779 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_780 (hp1 : 780 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 780 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 780 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 780 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_781 (hp1 : 781 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 781 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 781 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 781 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_782 (hp1 : 782 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 782 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 782 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 782 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨9, 4, 26, 3, by decide, by decide, ⟨20, by decide⟩⟩
private theorem exists_783 (hp1 : 783 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 783 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 783 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 783 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_784 (hp1 : 784 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 784 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 784 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 784 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_785 (hp1 : 785 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 785 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 785 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 785 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_786 (hp1 : 786 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 786 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 786 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 786 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inl ⟨1, 28, by decide, by decide⟩) hp2
private theorem exists_787 (hp1 : 787 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 787 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 787 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 787 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_788 (hp1 : 788 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 788 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 788 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 788 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_789 (hp1 : 789 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 789 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 789 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 789 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_790 (hp1 : 790 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 790 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 790 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 790 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨1, 1, 28, 2, by decide, by decide, ⟨13, by decide⟩⟩
private theorem exists_791 (hp1 : 791 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 791 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 791 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 791 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_792 (hp1 : 792 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 792 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 792 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 792 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_793 (hp1 : 793 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 793 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 793 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 793 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_794 (hp1 : 794 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 794 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 794 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 794 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨1, 28, 3, 0, by decide, by decide, ⟨14, by decide⟩⟩
private theorem exists_795 (hp1 : 795 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 795 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 795 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 795 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_796 (hp1 : 796 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 796 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 796 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 796 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_797 (hp1 : 797 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 797 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 797 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 797 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_798 (hp1 : 798 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 798 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 798 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 798 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨2, 13, 25, 0, by decide, by decide, ⟨26, by decide⟩⟩
private theorem exists_799 (hp1 : 799 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 799 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 799 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 799 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_800 (hp1 : 800 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 800 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 800 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 800 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_801 (hp1 : 801 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 801 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 801 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 801 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_802 (hp1 : 802 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 802 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 802 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 802 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inl ⟨3, 28, by decide, by decide⟩) hp2
private theorem exists_803 (hp1 : 803 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 803 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 803 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 803 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_804 (hp1 : 804 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 804 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 804 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 804 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_805 (hp1 : 805 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 805 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 805 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 805 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_806 (hp1 : 806 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 806 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 806 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 806 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨1, 9, 20, 18, by decide, by decide, ⟨33, by decide⟩⟩
private theorem exists_807 (hp1 : 807 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 807 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 807 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 807 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_808 (hp1 : 808 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 808 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 808 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 808 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_809 (hp1 : 809 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 809 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 809 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 809 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_810 (hp1 : 810 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 810 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 810 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 810 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨1, 4, 3, 28, by decide, by decide, ⟨14, by decide⟩⟩
private theorem exists_811 (hp1 : 811 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 811 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 811 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 811 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_812 (hp1 : 812 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 812 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 812 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 812 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_813 (hp1 : 813 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 813 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 813 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 813 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_814 (hp1 : 814 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 814 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 814 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 814 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨1, 4, 26, 11, by decide, by decide, ⟨28, by decide⟩⟩
private theorem exists_815 (hp1 : 815 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 815 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 815 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 815 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_816 (hp1 : 816 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 816 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 816 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 816 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_817 (hp1 : 817 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 817 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 817 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 817 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_818 (hp1 : 818 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 818 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 818 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 818 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inl ⟨11, 24, by decide, by decide⟩) hp2
private theorem exists_819 (hp1 : 819 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 819 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 819 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 819 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_820 (hp1 : 820 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 820 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 820 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 820 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_821 (hp1 : 821 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 821 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 821 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 821 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_822 (hp1 : 822 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 822 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 822 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 822 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inl ⟨13, 22, by decide, by decide⟩) hp2
private theorem exists_823 (hp1 : 823 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 823 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 823 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 823 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_824 (hp1 : 824 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 824 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 824 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 824 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_825 (hp1 : 825 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 825 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 825 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 825 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_826 (hp1 : 826 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 826 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 826 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 826 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨1, 4, 5, 28, by decide, by decide, ⟨18, by decide⟩⟩
private theorem exists_827 (hp1 : 827 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 827 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 827 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 827 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_828 (hp1 : 828 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 828 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 828 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 828 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_829 (hp1 : 829 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 829 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 829 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 829 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_830 (hp1 : 830 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 830 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 830 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 830 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inr ⟨15, 11, by decide, by decide⟩) hp2
private theorem exists_831 (hp1 : 831 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 831 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 831 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 831 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_832 (hp1 : 832 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 832 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 832 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 832 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_833 (hp1 : 833 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 833 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 833 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 833 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_834 (hp1 : 834 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 834 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 834 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 834 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inl ⟨5, 28, by decide, by decide⟩) hp2
private theorem exists_835 (hp1 : 835 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 835 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 835 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 835 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_836 (hp1 : 836 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 836 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 836 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 836 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_837 (hp1 : 837 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 837 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 837 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 837 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_838 (hp1 : 838 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 838 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 838 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 838 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inl ⟨9, 26, by decide, by decide⟩) hp2
private theorem exists_839 (hp1 : 839 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 839 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 839 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 839 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_840 (hp1 : 840 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 840 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 840 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 840 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_841 (hp1 : 841 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 841 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 841 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 841 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_842 (hp1 : 842 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 842 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 842 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 842 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨1, 0, 0, 29, by decide, by decide, ⟨0, by decide⟩⟩
private theorem exists_843 (hp1 : 843 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 843 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 843 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 843 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_844 (hp1 : 844 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 844 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 844 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 844 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_845 (hp1 : 845 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 845 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 845 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 845 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_846 (hp1 : 846 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 846 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 846 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 846 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inr ⟨1, 13, by decide, by decide⟩) hp2
private theorem exists_847 (hp1 : 847 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 847 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 847 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 847 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_848 (hp1 : 848 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 848 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 848 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 848 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_849 (hp1 : 849 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 849 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 849 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 849 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_850 (hp1 : 850 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 850 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 850 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 850 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inl ⟨15, 20, by decide, by decide⟩) hp2
private theorem exists_851 (hp1 : 851 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 851 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 851 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 851 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_852 (hp1 : 852 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 852 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 852 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 852 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_853 (hp1 : 853 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 853 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 853 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 853 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_854 (hp1 : 854 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 854 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 854 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 854 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inr ⟨3, 13, by decide, by decide⟩) hp2
private theorem exists_855 (hp1 : 855 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 855 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 855 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 855 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_856 (hp1 : 856 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 856 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 856 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 856 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_857 (hp1 : 857 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 857 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 857 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 857 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_858 (hp1 : 858 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 858 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 858 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 858 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨1, 4, 0, 29, by decide, by decide, ⟨2, by decide⟩⟩
private theorem exists_859 (hp1 : 859 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 859 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 859 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 859 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_860 (hp1 : 860 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 860 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 860 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 860 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_861 (hp1 : 861 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 861 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 861 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 861 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_862 (hp1 : 862 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 862 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 862 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 862 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨1, 4, 13, 26, by decide, by decide, ⟨28, by decide⟩⟩
private theorem exists_863 (hp1 : 863 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 863 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 863 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 863 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_864 (hp1 : 864 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 864 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 864 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 864 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_865 (hp1 : 865 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 865 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 865 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 865 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_866 (hp1 : 866 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 866 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 866 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 866 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inl ⟨19, 12, by decide, by decide⟩) hp2
private theorem exists_867 (hp1 : 867 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 867 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 867 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 867 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_868 (hp1 : 868 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 868 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 868 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 868 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_869 (hp1 : 869 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 869 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 869 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 869 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_870 (hp1 : 870 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 870 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 870 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 870 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inr ⟨5, 13, by decide, by decide⟩) hp2
private theorem exists_871 (hp1 : 871 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 871 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 871 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 871 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_872 (hp1 : 872 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 872 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 872 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 872 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_873 (hp1 : 873 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 873 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 873 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 873 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_874 (hp1 : 874 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 874 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 874 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 874 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨10, 13, 11, 22, by decide, by decide, ⟨30, by decide⟩⟩
private theorem exists_875 (hp1 : 875 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 875 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 875 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 875 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_876 (hp1 : 876 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 876 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 876 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 876 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_877 (hp1 : 877 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 877 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 877 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 877 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_878 (hp1 : 878 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 878 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 878 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 878 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨3, 4, 23, 18, by decide, by decide, ⟨32, by decide⟩⟩
private theorem exists_879 (hp1 : 879 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 879 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 879 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 879 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_880 (hp1 : 880 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 880 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 880 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 880 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_881 (hp1 : 881 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 881 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 881 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 881 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_882 (hp1 : 882 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 882 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 882 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 882 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inl ⟨7, 28, by decide, by decide⟩) hp2
private theorem exists_883 (hp1 : 883 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 883 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 883 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 883 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_884 (hp1 : 884 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 884 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 884 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 884 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_885 (hp1 : 885 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 885 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 885 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 885 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_886 (hp1 : 886 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 886 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 886 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 886 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inl ⟨21, 2, by decide, by decide⟩) hp2
private theorem exists_887 (hp1 : 887 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 887 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 887 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 887 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_888 (hp1 : 888 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 888 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 888 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 888 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_889 (hp1 : 889 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 889 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 889 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 889 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_890 (hp1 : 890 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 890 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 890 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 890 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact ⟨1, 12, 4, 27, by decide, by decide, ⟨18, by decide⟩⟩
private theorem exists_891 (hp1 : 891 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 891 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 891 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 891 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_892 (hp1 : 892 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 892 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 892 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 892 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_893 (hp1 : 893 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 893 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 893 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 893 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_894 (hp1 : 894 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 894 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 894 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 894 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inr ⟨7, 13, by decide, by decide⟩) hp2
private theorem exists_895 (hp1 : 895 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 895 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 895 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 895 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_896 (hp1 : 896 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 896 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 896 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 896 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_897 (hp1 : 897 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 897 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 897 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 897 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_898 (hp1 : 898 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 898 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 898 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 898 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by exact absurd (Or.inl ⟨21, 4, by decide, by decide⟩) hp2
private theorem exists_899 (hp1 : 899 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 899 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 899 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 899 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_900 (hp1 : 900 % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ 900 = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ 900 = u^2+5*v^2))) : ∃ w x y z : ℕ, 0 < w ∧ 900 = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) :=
  by have _ := hp2; exact absurd hp1 (by decide)
private theorem exists_block_601_620 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 620) (hp1 : n % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ n = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ n = u^2+5*v^2))) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) := by
  interval_cases n
  · exact exists_601 hp1 hp2
  · exact exists_602 hp1 hp2
  · exact exists_603 hp1 hp2
  · exact exists_604 hp1 hp2
  · exact exists_605 hp1 hp2
  · exact exists_606 hp1 hp2
  · exact exists_607 hp1 hp2
  · exact exists_608 hp1 hp2
  · exact exists_609 hp1 hp2
  · exact exists_610 hp1 hp2
  · exact exists_611 hp1 hp2
  · exact exists_612 hp1 hp2
  · exact exists_613 hp1 hp2
  · exact exists_614 hp1 hp2
  · exact exists_615 hp1 hp2
  · exact exists_616 hp1 hp2
  · exact exists_617 hp1 hp2
  · exact exists_618 hp1 hp2
  · exact exists_619 hp1 hp2
  · exact exists_620 hp1 hp2
private theorem exists_block_621_640 (n : ℕ) (hlo : 621 ≤ n) (hhi : n ≤ 640) (hp1 : n % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ n = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ n = u^2+5*v^2))) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) := by
  interval_cases n
  · exact exists_621 hp1 hp2
  · exact exists_622 hp1 hp2
  · exact exists_623 hp1 hp2
  · exact exists_624 hp1 hp2
  · exact exists_625 hp1 hp2
  · exact exists_626 hp1 hp2
  · exact exists_627 hp1 hp2
  · exact exists_628 hp1 hp2
  · exact exists_629 hp1 hp2
  · exact exists_630 hp1 hp2
  · exact exists_631 hp1 hp2
  · exact exists_632 hp1 hp2
  · exact exists_633 hp1 hp2
  · exact exists_634 hp1 hp2
  · exact exists_635 hp1 hp2
  · exact exists_636 hp1 hp2
  · exact exists_637 hp1 hp2
  · exact exists_638 hp1 hp2
  · exact exists_639 hp1 hp2
  · exact exists_640 hp1 hp2
private theorem exists_block_641_660 (n : ℕ) (hlo : 641 ≤ n) (hhi : n ≤ 660) (hp1 : n % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ n = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ n = u^2+5*v^2))) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) := by
  interval_cases n
  · exact exists_641 hp1 hp2
  · exact exists_642 hp1 hp2
  · exact exists_643 hp1 hp2
  · exact exists_644 hp1 hp2
  · exact exists_645 hp1 hp2
  · exact exists_646 hp1 hp2
  · exact exists_647 hp1 hp2
  · exact exists_648 hp1 hp2
  · exact exists_649 hp1 hp2
  · exact exists_650 hp1 hp2
  · exact exists_651 hp1 hp2
  · exact exists_652 hp1 hp2
  · exact exists_653 hp1 hp2
  · exact exists_654 hp1 hp2
  · exact exists_655 hp1 hp2
  · exact exists_656 hp1 hp2
  · exact exists_657 hp1 hp2
  · exact exists_658 hp1 hp2
  · exact exists_659 hp1 hp2
  · exact exists_660 hp1 hp2
private theorem exists_block_661_680 (n : ℕ) (hlo : 661 ≤ n) (hhi : n ≤ 680) (hp1 : n % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ n = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ n = u^2+5*v^2))) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) := by
  interval_cases n
  · exact exists_661 hp1 hp2
  · exact exists_662 hp1 hp2
  · exact exists_663 hp1 hp2
  · exact exists_664 hp1 hp2
  · exact exists_665 hp1 hp2
  · exact exists_666 hp1 hp2
  · exact exists_667 hp1 hp2
  · exact exists_668 hp1 hp2
  · exact exists_669 hp1 hp2
  · exact exists_670 hp1 hp2
  · exact exists_671 hp1 hp2
  · exact exists_672 hp1 hp2
  · exact exists_673 hp1 hp2
  · exact exists_674 hp1 hp2
  · exact exists_675 hp1 hp2
  · exact exists_676 hp1 hp2
  · exact exists_677 hp1 hp2
  · exact exists_678 hp1 hp2
  · exact exists_679 hp1 hp2
  · exact exists_680 hp1 hp2
private theorem exists_block_681_700 (n : ℕ) (hlo : 681 ≤ n) (hhi : n ≤ 700) (hp1 : n % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ n = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ n = u^2+5*v^2))) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) := by
  interval_cases n
  · exact exists_681 hp1 hp2
  · exact exists_682 hp1 hp2
  · exact exists_683 hp1 hp2
  · exact exists_684 hp1 hp2
  · exact exists_685 hp1 hp2
  · exact exists_686 hp1 hp2
  · exact exists_687 hp1 hp2
  · exact exists_688 hp1 hp2
  · exact exists_689 hp1 hp2
  · exact exists_690 hp1 hp2
  · exact exists_691 hp1 hp2
  · exact exists_692 hp1 hp2
  · exact exists_693 hp1 hp2
  · exact exists_694 hp1 hp2
  · exact exists_695 hp1 hp2
  · exact exists_696 hp1 hp2
  · exact exists_697 hp1 hp2
  · exact exists_698 hp1 hp2
  · exact exists_699 hp1 hp2
  · exact exists_700 hp1 hp2
private theorem exists_block_701_720 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 720) (hp1 : n % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ n = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ n = u^2+5*v^2))) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) := by
  interval_cases n
  · exact exists_701 hp1 hp2
  · exact exists_702 hp1 hp2
  · exact exists_703 hp1 hp2
  · exact exists_704 hp1 hp2
  · exact exists_705 hp1 hp2
  · exact exists_706 hp1 hp2
  · exact exists_707 hp1 hp2
  · exact exists_708 hp1 hp2
  · exact exists_709 hp1 hp2
  · exact exists_710 hp1 hp2
  · exact exists_711 hp1 hp2
  · exact exists_712 hp1 hp2
  · exact exists_713 hp1 hp2
  · exact exists_714 hp1 hp2
  · exact exists_715 hp1 hp2
  · exact exists_716 hp1 hp2
  · exact exists_717 hp1 hp2
  · exact exists_718 hp1 hp2
  · exact exists_719 hp1 hp2
  · exact exists_720 hp1 hp2
private theorem exists_block_721_740 (n : ℕ) (hlo : 721 ≤ n) (hhi : n ≤ 740) (hp1 : n % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ n = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ n = u^2+5*v^2))) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) := by
  interval_cases n
  · exact exists_721 hp1 hp2
  · exact exists_722 hp1 hp2
  · exact exists_723 hp1 hp2
  · exact exists_724 hp1 hp2
  · exact exists_725 hp1 hp2
  · exact exists_726 hp1 hp2
  · exact exists_727 hp1 hp2
  · exact exists_728 hp1 hp2
  · exact exists_729 hp1 hp2
  · exact exists_730 hp1 hp2
  · exact exists_731 hp1 hp2
  · exact exists_732 hp1 hp2
  · exact exists_733 hp1 hp2
  · exact exists_734 hp1 hp2
  · exact exists_735 hp1 hp2
  · exact exists_736 hp1 hp2
  · exact exists_737 hp1 hp2
  · exact exists_738 hp1 hp2
  · exact exists_739 hp1 hp2
  · exact exists_740 hp1 hp2
private theorem exists_block_741_760 (n : ℕ) (hlo : 741 ≤ n) (hhi : n ≤ 760) (hp1 : n % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ n = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ n = u^2+5*v^2))) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) := by
  interval_cases n
  · exact exists_741 hp1 hp2
  · exact exists_742 hp1 hp2
  · exact exists_743 hp1 hp2
  · exact exists_744 hp1 hp2
  · exact exists_745 hp1 hp2
  · exact exists_746 hp1 hp2
  · exact exists_747 hp1 hp2
  · exact exists_748 hp1 hp2
  · exact exists_749 hp1 hp2
  · exact exists_750 hp1 hp2
  · exact exists_751 hp1 hp2
  · exact exists_752 hp1 hp2
  · exact exists_753 hp1 hp2
  · exact exists_754 hp1 hp2
  · exact exists_755 hp1 hp2
  · exact exists_756 hp1 hp2
  · exact exists_757 hp1 hp2
  · exact exists_758 hp1 hp2
  · exact exists_759 hp1 hp2
  · exact exists_760 hp1 hp2
private theorem exists_block_761_780 (n : ℕ) (hlo : 761 ≤ n) (hhi : n ≤ 780) (hp1 : n % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ n = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ n = u^2+5*v^2))) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) := by
  interval_cases n
  · exact exists_761 hp1 hp2
  · exact exists_762 hp1 hp2
  · exact exists_763 hp1 hp2
  · exact exists_764 hp1 hp2
  · exact exists_765 hp1 hp2
  · exact exists_766 hp1 hp2
  · exact exists_767 hp1 hp2
  · exact exists_768 hp1 hp2
  · exact exists_769 hp1 hp2
  · exact exists_770 hp1 hp2
  · exact exists_771 hp1 hp2
  · exact exists_772 hp1 hp2
  · exact exists_773 hp1 hp2
  · exact exists_774 hp1 hp2
  · exact exists_775 hp1 hp2
  · exact exists_776 hp1 hp2
  · exact exists_777 hp1 hp2
  · exact exists_778 hp1 hp2
  · exact exists_779 hp1 hp2
  · exact exists_780 hp1 hp2
private theorem exists_block_781_800 (n : ℕ) (hlo : 781 ≤ n) (hhi : n ≤ 800) (hp1 : n % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ n = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ n = u^2+5*v^2))) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) := by
  interval_cases n
  · exact exists_781 hp1 hp2
  · exact exists_782 hp1 hp2
  · exact exists_783 hp1 hp2
  · exact exists_784 hp1 hp2
  · exact exists_785 hp1 hp2
  · exact exists_786 hp1 hp2
  · exact exists_787 hp1 hp2
  · exact exists_788 hp1 hp2
  · exact exists_789 hp1 hp2
  · exact exists_790 hp1 hp2
  · exact exists_791 hp1 hp2
  · exact exists_792 hp1 hp2
  · exact exists_793 hp1 hp2
  · exact exists_794 hp1 hp2
  · exact exists_795 hp1 hp2
  · exact exists_796 hp1 hp2
  · exact exists_797 hp1 hp2
  · exact exists_798 hp1 hp2
  · exact exists_799 hp1 hp2
  · exact exists_800 hp1 hp2
private theorem exists_block_801_820 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 820) (hp1 : n % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ n = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ n = u^2+5*v^2))) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) := by
  interval_cases n
  · exact exists_801 hp1 hp2
  · exact exists_802 hp1 hp2
  · exact exists_803 hp1 hp2
  · exact exists_804 hp1 hp2
  · exact exists_805 hp1 hp2
  · exact exists_806 hp1 hp2
  · exact exists_807 hp1 hp2
  · exact exists_808 hp1 hp2
  · exact exists_809 hp1 hp2
  · exact exists_810 hp1 hp2
  · exact exists_811 hp1 hp2
  · exact exists_812 hp1 hp2
  · exact exists_813 hp1 hp2
  · exact exists_814 hp1 hp2
  · exact exists_815 hp1 hp2
  · exact exists_816 hp1 hp2
  · exact exists_817 hp1 hp2
  · exact exists_818 hp1 hp2
  · exact exists_819 hp1 hp2
  · exact exists_820 hp1 hp2
private theorem exists_block_821_840 (n : ℕ) (hlo : 821 ≤ n) (hhi : n ≤ 840) (hp1 : n % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ n = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ n = u^2+5*v^2))) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) := by
  interval_cases n
  · exact exists_821 hp1 hp2
  · exact exists_822 hp1 hp2
  · exact exists_823 hp1 hp2
  · exact exists_824 hp1 hp2
  · exact exists_825 hp1 hp2
  · exact exists_826 hp1 hp2
  · exact exists_827 hp1 hp2
  · exact exists_828 hp1 hp2
  · exact exists_829 hp1 hp2
  · exact exists_830 hp1 hp2
  · exact exists_831 hp1 hp2
  · exact exists_832 hp1 hp2
  · exact exists_833 hp1 hp2
  · exact exists_834 hp1 hp2
  · exact exists_835 hp1 hp2
  · exact exists_836 hp1 hp2
  · exact exists_837 hp1 hp2
  · exact exists_838 hp1 hp2
  · exact exists_839 hp1 hp2
  · exact exists_840 hp1 hp2
private theorem exists_block_841_860 (n : ℕ) (hlo : 841 ≤ n) (hhi : n ≤ 860) (hp1 : n % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ n = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ n = u^2+5*v^2))) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) := by
  interval_cases n
  · exact exists_841 hp1 hp2
  · exact exists_842 hp1 hp2
  · exact exists_843 hp1 hp2
  · exact exists_844 hp1 hp2
  · exact exists_845 hp1 hp2
  · exact exists_846 hp1 hp2
  · exact exists_847 hp1 hp2
  · exact exists_848 hp1 hp2
  · exact exists_849 hp1 hp2
  · exact exists_850 hp1 hp2
  · exact exists_851 hp1 hp2
  · exact exists_852 hp1 hp2
  · exact exists_853 hp1 hp2
  · exact exists_854 hp1 hp2
  · exact exists_855 hp1 hp2
  · exact exists_856 hp1 hp2
  · exact exists_857 hp1 hp2
  · exact exists_858 hp1 hp2
  · exact exists_859 hp1 hp2
  · exact exists_860 hp1 hp2
private theorem exists_block_861_880 (n : ℕ) (hlo : 861 ≤ n) (hhi : n ≤ 880) (hp1 : n % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ n = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ n = u^2+5*v^2))) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) := by
  interval_cases n
  · exact exists_861 hp1 hp2
  · exact exists_862 hp1 hp2
  · exact exists_863 hp1 hp2
  · exact exists_864 hp1 hp2
  · exact exists_865 hp1 hp2
  · exact exists_866 hp1 hp2
  · exact exists_867 hp1 hp2
  · exact exists_868 hp1 hp2
  · exact exists_869 hp1 hp2
  · exact exists_870 hp1 hp2
  · exact exists_871 hp1 hp2
  · exact exists_872 hp1 hp2
  · exact exists_873 hp1 hp2
  · exact exists_874 hp1 hp2
  · exact exists_875 hp1 hp2
  · exact exists_876 hp1 hp2
  · exact exists_877 hp1 hp2
  · exact exists_878 hp1 hp2
  · exact exists_879 hp1 hp2
  · exact exists_880 hp1 hp2
private theorem exists_block_881_900 (n : ℕ) (hlo : 881 ≤ n) (hhi : n ≤ 900) (hp1 : n % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ n = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ n = u^2+5*v^2))) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) := by
  interval_cases n
  · exact exists_881 hp1 hp2
  · exact exists_882 hp1 hp2
  · exact exists_883 hp1 hp2
  · exact exists_884 hp1 hp2
  · exact exists_885 hp1 hp2
  · exact exists_886 hp1 hp2
  · exact exists_887 hp1 hp2
  · exact exists_888 hp1 hp2
  · exact exists_889 hp1 hp2
  · exact exists_890 hp1 hp2
  · exact exists_891 hp1 hp2
  · exact exists_892 hp1 hp2
  · exact exists_893 hp1 hp2
  · exact exists_894 hp1 hp2
  · exact exists_895 hp1 hp2
  · exact exists_896 hp1 hp2
  · exact exists_897 hp1 hp2
  · exact exists_898 hp1 hp2
  · exact exists_899 hp1 hp2
  · exact exists_900 hp1 hp2

private theorem exists_of_range (n : ℕ) (hn : 600 < n) (hN : n ≤ 900) (hp1 : n % 4 = 2) (hp2 : ¬ ((∃ u v : ℕ, 0 < u ∧ n = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ n = u^2+5*v^2))) :
    ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z) := by
  rcases Nat.lt_or_ge n 621 with h621 | h621
  · exact exists_block_601_620 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h621) hp1 hp2
  rcases Nat.lt_or_ge n 641 with h641 | h641
  · exact exists_block_621_640 n h621 (Nat.lt_succ_iff.mp h641) hp1 hp2
  rcases Nat.lt_or_ge n 661 with h661 | h661
  · exact exists_block_641_660 n h641 (Nat.lt_succ_iff.mp h661) hp1 hp2
  rcases Nat.lt_or_ge n 681 with h681 | h681
  · exact exists_block_661_680 n h661 (Nat.lt_succ_iff.mp h681) hp1 hp2
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact exists_block_681_700 n h681 (Nat.lt_succ_iff.mp h701) hp1 hp2
  rcases Nat.lt_or_ge n 721 with h721 | h721
  · exact exists_block_701_720 n h701 (Nat.lt_succ_iff.mp h721) hp1 hp2
  rcases Nat.lt_or_ge n 741 with h741 | h741
  · exact exists_block_721_740 n h721 (Nat.lt_succ_iff.mp h741) hp1 hp2
  rcases Nat.lt_or_ge n 761 with h761 | h761
  · exact exists_block_741_760 n h741 (Nat.lt_succ_iff.mp h761) hp1 hp2
  rcases Nat.lt_or_ge n 781 with h781 | h781
  · exact exists_block_761_780 n h761 (Nat.lt_succ_iff.mp h781) hp1 hp2
  rcases Nat.lt_or_ge n 801 with h801 | h801
  · exact exists_block_781_800 n h781 (Nat.lt_succ_iff.mp h801) hp1 hp2
  rcases Nat.lt_or_ge n 821 with h821 | h821
  · exact exists_block_801_820 n h801 (Nat.lt_succ_iff.mp h821) hp1 hp2
  rcases Nat.lt_or_ge n 841 with h841 | h841
  · exact exists_block_821_840 n h821 (Nat.lt_succ_iff.mp h841) hp1 hp2
  rcases Nat.lt_or_ge n 861 with h861 | h861
  · exact exists_block_841_860 n h841 (Nat.lt_succ_iff.mp h861) hp1 hp2
  rcases Nat.lt_or_ge n 881 with h881 | h881
  · exact exists_block_861_880 n h861 (Nat.lt_succ_iff.mp h881) hp1 hp2
  exact exists_block_881_900 n h881 hN hp1 hp2

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 900 → n % 4 = 2 → ¬ ((∃ u v : ℕ, 0 < u ∧ n = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ n = u^2+5*v^2)) → ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z)

def H2 : Prop :=
  ∀ n : ℕ, 900 < n → n % 4 = 2 → ¬ ((∃ u v : ℕ, 0 < u ∧ n = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ n = u^2+5*v^2)) → ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z)

theorem H1_holds : H1 := by
  intro n hn hN hp1 hp2
  exact exists_of_range n hn hN hp1 hp2

theorem main : H1 → H2 → OMA.R_oeis_a271644_R1_H2_R1.H2 := by
  intro h1 h2 n hn hp1 hp2
  rcases Nat.lt_or_ge 900 n with h | h
  · exact h2 n h hp1 hp2
  · exact h1 n hn h hp1 hp2

end OMA.R_oeis_a271644_R1_H2_R1_H2_R1
