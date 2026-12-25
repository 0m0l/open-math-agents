import OMAReductions.R_OeisA262880_conjecture_1_R1_H2_R1_H4_R1
import Mathlib

/-! Threshold split for H2 of OeisA262880.conjecture_1.R1.H2.R1.H4.R1 at n = 750 (cases in [601, 750]). -/

namespace OMA.R_OeisA262880_conjecture_1_R1_H2_R1_H4_R1_H2_R1

private theorem exists_601 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 601 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 601 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 601 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 0, 5, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_602 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 602 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 602 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 602 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 7, 4, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_603 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 603 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 603 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 603 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 13 8 (by decide))
private theorem exists_604 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 604 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 604 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 604 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 6, 3, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_605 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 605 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 605 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 605 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 7, 4, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_606 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 606 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 606 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 606 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 8, 1, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_607 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 607 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 607 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 607 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 8, 0, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_608 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 608 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 608 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 608 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 3, 5, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_609 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 609 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 609 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 609 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 7, 4, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_610 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 610 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 610 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 610 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 7, 4, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_611 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 611 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 611 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 611 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 8, 1, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_612 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 612 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 612 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 612 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 7, 4, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_613 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 613 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 613 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 613 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 3, 5, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_614 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 614 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 614 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 614 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 7, 0, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_615 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 615 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 615 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 615 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 7, 4, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_616 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 616 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 616 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 616 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 7, 0, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_617 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 617 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 617 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 617 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 14 8 (by decide))
private theorem exists_618 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 618 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 618 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 618 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 7, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_619 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 619 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 619 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 619 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 23 7 (by decide))
private theorem exists_620 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 620 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 620 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 620 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 7, 1, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_621 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 621 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 621 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 621 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 31 5 (by decide))
private theorem exists_622 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 622 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 622 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 622 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 28 6 (by decide))
private theorem exists_623 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 623 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 623 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 623 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 8, 3, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_624 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 624 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 624 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 624 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 7, 4, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_625 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 625 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 625 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 625 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 33 4 (by decide))
private theorem exists_626 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 626 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 626 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 626 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 5, 5, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_627 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 627 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 627 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 627 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 8, 2, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_628 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 628 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 628 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 628 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 5, 5, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_629 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 629 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 629 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 629 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨10, 4, 5, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_630 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 630 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 630 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 630 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 35 0 (by decide))
private theorem exists_631 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 631 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 631 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 631 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 35 1 (by decide))
private theorem exists_632 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 632 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 632 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 632 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 15 8 (by decide))
private theorem exists_633 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 633 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 633 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 633 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 8, 3, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_634 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 634 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 634 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 634 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 8, 2, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_635 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 635 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 635 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 635 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 5, 5, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_636 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 636 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 636 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 636 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 5, 5, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_637 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 637 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 637 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 637 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨7, 7, 4, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_638 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 638 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 638 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 638 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 35 2 (by decide))
private theorem exists_639 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 639 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 639 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 639 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 8, 2, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_640 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 640 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 640 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 640 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 8, 3, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_641 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 641 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 641 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 641 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 0, 0, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_642 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 642 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 642 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 642 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 1, 0, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_643 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 643 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 643 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 643 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 24 7 (by decide))
private theorem exists_644 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 644 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 644 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 644 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 1, 0, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_645 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 645 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 645 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 645 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 0, 1, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_646 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 646 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 646 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 646 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 1, 1, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_647 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 647 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 647 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 647 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 0, 1, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_648 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 648 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 648 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 648 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 16 8 (by decide))
private theorem exists_649 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 649 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 649 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 649 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 2, 0, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_650 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 650 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 650 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 650 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 0, 1, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_651 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 651 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 651 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 651 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 29 6 (by decide))
private theorem exists_652 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 652 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 652 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 652 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 5, 4, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_653 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 653 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 653 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 653 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 32 5 (by decide))
private theorem exists_654 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 654 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 654 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 654 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 5, 4, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_655 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 655 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 655 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 655 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 2, 1, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_656 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 656 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 656 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 656 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 1, 0, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_657 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 657 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 657 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 657 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 35 3 (by decide))
private theorem exists_658 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 658 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 658 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 658 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 2, 1, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_659 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 659 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 659 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 659 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 34 4 (by decide))
private theorem exists_660 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 660 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 660 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 660 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 1, 1, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_661 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 661 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 661 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 661 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 5, 4, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_662 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 662 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 662 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 662 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 2, 1, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_663 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 663 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 663 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 663 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 2, 0, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_664 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 664 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 664 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 664 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨10, 7, 4, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_665 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 665 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 665 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 665 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 17 8 (by decide))
private theorem exists_666 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 666 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 666 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 666 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 36 0 (by decide))
private theorem exists_667 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 667 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 667 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 667 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 36 1 (by decide))
private theorem exists_668 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 668 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 668 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 668 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 25 7 (by decide))
private theorem exists_669 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 669 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 669 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 669 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 2, 0, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_670 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 670 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 670 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 670 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 3, 0, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_671 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 671 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 671 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 671 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨8, 5, 5, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_672 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 672 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 672 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 672 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 3, 1, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_673 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 673 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 673 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 673 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 0, 2, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_674 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 674 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 674 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 674 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 36 2 (by decide))
private theorem exists_675 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 675 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 675 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 675 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 0, 2, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_676 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 676 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 676 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 676 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 1, 2, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_677 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 677 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 677 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 677 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 3, 1, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_678 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 678 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 678 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 678 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 0, 2, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_679 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 679 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 679 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 679 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 1, 2, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_680 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 680 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 680 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 680 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 7, 4, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_681 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 681 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 681 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 681 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 30 6 (by decide))
private theorem exists_682 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 682 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 682 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 682 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 7, 4, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_683 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 683 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 683 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 683 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 18 8 (by decide))
private theorem exists_684 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 684 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 684 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 684 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨8, 2, 0, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_685 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 685 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 685 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 685 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 7, 4, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_686 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 686 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 686 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 686 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 33 5 (by decide))
private theorem exists_687 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 687 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 687 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 687 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 0, 2, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_688 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 688 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 688 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 688 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 1, 2, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_689 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 689 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 689 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 689 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 7, 4, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_690 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 690 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 690 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 690 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 2, 2, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_691 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 691 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 691 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 691 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨11, 5, 5, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_692 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 692 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 692 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 692 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 3, 1, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_693 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 693 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 693 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 693 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 36 3 (by decide))
private theorem exists_694 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 694 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 694 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 694 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 26 7 (by decide))
private theorem exists_695 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 695 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 695 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 695 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 2, 2, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_696 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 696 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 696 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 696 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨9, 5, 4, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_697 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 697 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 697 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 697 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨9, 2, 1, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_698 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 698 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 698 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 698 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨12, 8, 3, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_699 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 699 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 699 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 699 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨7, 3, 1, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_700 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 700 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 700 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 700 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 3, 2, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_701 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 701 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 701 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 701 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 8, 3, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_702 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 702 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 702 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 702 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 19 8 (by decide))
private theorem exists_703 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 703 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 703 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 703 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 37 0 (by decide))
private theorem exists_704 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 704 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 704 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 704 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 37 1 (by decide))
private theorem exists_705 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 705 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 705 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 705 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 4, 0, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_706 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 706 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 706 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 706 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 5, 5, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_707 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 707 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 707 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 707 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 4, 0, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_708 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 708 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 708 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 708 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 5, 5, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_709 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 709 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 709 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 709 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 4, 1, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_710 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 710 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 710 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 710 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 4, 0, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_711 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 711 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 711 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 711 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 37 2 (by decide))
private theorem exists_712 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 712 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 712 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 712 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 31 6 (by decide))
private theorem exists_713 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 713 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 713 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 713 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨12, 5, 5, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_714 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 714 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 714 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 714 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 4, 1, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_715 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 715 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 715 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 715 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 5, 5, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_716 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 716 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 716 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 716 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨8, 2, 2, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_717 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 717 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 717 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 717 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 6, 5, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_718 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 718 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 718 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 718 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 4, 1, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_719 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 719 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 719 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 719 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 6, 5, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_720 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 720 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 720 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 720 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 34 5 (by decide))
private theorem exists_721 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 721 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 721 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 721 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 27 7 (by decide))
private theorem exists_722 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 722 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 722 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 722 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 20 8 (by decide))
private theorem exists_723 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 723 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 723 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 723 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨5, 4, 1, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_724 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 724 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 724 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 724 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 7, 3, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_725 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 725 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 725 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 725 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 4, 0, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_726 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 726 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 726 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 726 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 6, 5, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_727 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 727 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 727 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 727 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 6, 5, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_728 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 728 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 728 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 728 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨7, 8, 3, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_729 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 729 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 729 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 729 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 6, 5, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_730 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 730 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 730 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 730 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 1 9 (by decide))
private theorem exists_731 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 731 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 731 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 731 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨4, 7, 3, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_732 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 732 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 732 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 732 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 2 9 (by decide))
private theorem exists_733 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 733 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 733 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 733 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨7, 5, 5, 2, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_734 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 734 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 734 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 734 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 9, 1, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_735 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 735 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 735 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 735 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 3 9 (by decide))
private theorem exists_736 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 736 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 736 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 736 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 9, 1, 0, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_737 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 737 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 737 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 737 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 4, 2, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_738 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 738 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 738 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 738 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨11, 0, 2, 4, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_739 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 739 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 739 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 739 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 4 9 (by decide))
private theorem exists_740 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 740 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 740 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 740 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨1, 9, 0, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_741 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 741 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 741 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 741 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 38 0 (by decide))
private theorem exists_742 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 742 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 742 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 742 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 38 1 (by decide))
private theorem exists_743 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 743 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 743 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 743 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 21 8 (by decide))
private theorem exists_744 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 744 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 744 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 744 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 5 9 (by decide))
private theorem exists_745 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 745 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 745 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 745 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 6, 4, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_746 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 746 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 746 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 746 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨2, 9, 1, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_747 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 747 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 747 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 747 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨6, 6, 5, 1, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_748 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 748 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 748 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 748 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by refine ⟨3, 6, 4, 3, by decide, ?_⟩; simp only [Nat.triangular]; norm_num
private theorem exists_749 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 749 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 749 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 749 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 28 7 (by decide))
private theorem exists_750 (hp1 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * 750 + 1)) (hp2 : (∀ w x : ℕ, 0 < w → 750 ≠ Nat.triangular w + x ^ 3)) : ∃ w x y z : ℕ, 0 < w ∧ 750 = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 :=
  by have _ := hp1; exact absurd (by simp only [Nat.triangular]; norm_num) (hp2 6 9 (by decide))

private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (h1 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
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
  · exact exists_621 h0 h1
  · exact exists_622 h0 h1
  · exact exists_623 h0 h1
  · exact exists_624 h0 h1
  · exact exists_625 h0 h1
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (h1 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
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
  · exact exists_646 h0 h1
  · exact exists_647 h0 h1
  · exact exists_648 h0 h1
  · exact exists_649 h0 h1
  · exact exists_650 h0 h1
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (h1 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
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
  · exact exists_671 h0 h1
  · exact exists_672 h0 h1
  · exact exists_673 h0 h1
  · exact exists_674 h0 h1
  · exact exists_675 h0 h1
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (h1 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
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
  · exact exists_696 h0 h1
  · exact exists_697 h0 h1
  · exact exists_698 h0 h1
  · exact exists_699 h0 h1
  · exact exists_700 h0 h1
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (h1 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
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
  · exact exists_721 h0 h1
  · exact exists_722 h0 h1
  · exact exists_723 h0 h1
  · exact exists_724 h0 h1
  · exact exists_725 h0 h1
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (h1 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  interval_cases n
  · exact exists_726 h0 h1
  · exact exists_727 h0 h1
  · exact exists_728 h0 h1
  · exact exists_729 h0 h1
  · exact exists_730 h0 h1
  · exact exists_731 h0 h1
  · exact exists_732 h0 h1
  · exact exists_733 h0 h1
  · exact exists_734 h0 h1
  · exact exists_735 h0 h1
  · exact exists_736 h0 h1
  · exact exists_737 h0 h1
  · exact exists_738 h0 h1
  · exact exists_739 h0 h1
  · exact exists_740 h0 h1
  · exact exists_741 h0 h1
  · exact exists_742 h0 h1
  · exact exists_743 h0 h1
  · exact exists_744 h0 h1
  · exact exists_745 h0 h1
  · exact exists_746 h0 h1
  · exact exists_747 h0 h1
  · exact exists_748 h0 h1
  · exact exists_749 h0 h1
  · exact exists_750 h0 h1

private theorem of_range (n : ℕ) (hlo : 601 ≤ n) (hN : n ≤ 750) (h0 : (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1)) (h1 : (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3)) :
    ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3 := by
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n hlo (Nat.lt_succ_iff.mp h626) h0 h1
  rcases Nat.lt_or_ge n 651 with h651 | h651
  · exact block_626_650 n h626 (Nat.lt_succ_iff.mp h651) h0 h1
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n h651 (Nat.lt_succ_iff.mp h676) h0 h1
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701) h0 h1
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726) h0 h1
  exact block_726_750 n h726 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 750 → (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1) → (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3) → ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3

def H2 : Prop := ∀ n : ℕ, 750 < n → (∀ d : ℕ, 2 ≤ d → ¬ d ^ 6 ∣ 8 * n + 1) → (∀ w x : ℕ, 0 < w → n ≠ Nat.triangular w + x ^ 3) → ∃ w x y z : ℕ, 0 < w ∧ n = Nat.triangular w + x ^ 3 + 4 * y ^ 3 + 10 * z ^ 3

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 601 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_OeisA262880_conjecture_1_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 750
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_OeisA262880_conjecture_1_R1_H2_R1_H4_R1_H2_R1
