import OMAReductions.R_oeis_a275001_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a275001.R1.H2.R1.H2.R1 at n = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1

private theorem exists_601 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 601 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_602 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 602 :=
  ⟨7, by norm_num, ![2, 3, 3, 5, 5, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_603 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 603 :=
  ⟨3, by norm_num, ![5, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_604 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 604 :=
  ⟨4, by norm_num, ![5, 5, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_605 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 605 :=
  ⟨5, by norm_num, ![3, 3, 3, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_606 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 606 :=
  ⟨6, by norm_num, ![3, 3, 3, 5, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_607 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 607 :=
  ⟨4, by norm_num, ![2, 5, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_608 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 608 :=
  ⟨5, by norm_num, ![2, 5, 5, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_609 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 609 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_610 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 610 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 5, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_611 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 611 :=
  ⟨5, by norm_num, ![2, 2, 5, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_612 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 612 :=
  ⟨4, by norm_num, ![3, 5, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_613 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 613 :=
  ⟨5, by norm_num, ![3, 5, 5, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_614 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 614 :=
  ⟨6, by norm_num, ![3, 3, 3, 3, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_615 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 615 :=
  ⟨6, by norm_num, ![2, 2, 2, 5, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_616 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 616 :=
  ⟨5, by norm_num, ![2, 3, 5, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_617 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 617 :=
  ⟨6, by norm_num, ![2, 3, 5, 5, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_618 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 618 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 3, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_619 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 619 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 5, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_620 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 620 :=
  ⟨6, by norm_num, ![2, 2, 3, 5, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_621 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 621 :=
  ⟨5, by norm_num, ![3, 3, 5, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_622 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 622 :=
  ⟨6, by norm_num, ![3, 3, 5, 5, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_623 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 623 :=
  ⟨7, by norm_num, ![3, 3, 3, 3, 3, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_624 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 624 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 5, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_625 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 625 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_626 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 626 :=
  ⟨7, by norm_num, ![2, 3, 3, 5, 5, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_627 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 627 :=
  ⟨3, by norm_num, ![7, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_628 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 628 :=
  ⟨4, by norm_num, ![5, 5, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_629 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 629 :=
  ⟨5, by norm_num, ![5, 5, 5, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_630 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 630 :=
  ⟨6, by norm_num, ![3, 3, 3, 5, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_631 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 631 :=
  ⟨4, by norm_num, ![2, 7, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_632 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 632 :=
  ⟨5, by norm_num, ![2, 5, 5, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_633 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 633 :=
  ⟨6, by norm_num, ![2, 5, 5, 5, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_634 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 634 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 5, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_635 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 635 :=
  ⟨5, by norm_num, ![2, 2, 7, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_636 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 636 :=
  ⟨4, by norm_num, ![3, 7, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_637 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 637 :=
  ⟨5, by norm_num, ![3, 5, 5, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_638 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 638 :=
  ⟨6, by norm_num, ![3, 5, 5, 5, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_639 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 639 :=
  ⟨6, by norm_num, ![2, 2, 2, 7, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_640 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 640 :=
  ⟨5, by norm_num, ![2, 3, 7, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_641 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 641 :=
  ⟨6, by norm_num, ![2, 3, 5, 5, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_642 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 642 :=
  ⟨7, by norm_num, ![2, 3, 5, 5, 5, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_643 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 643 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 7, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_644 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 644 :=
  ⟨6, by norm_num, ![2, 2, 3, 7, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_645 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 645 :=
  ⟨5, by norm_num, ![3, 3, 7, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_646 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 646 :=
  ⟨6, by norm_num, ![3, 3, 5, 5, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_647 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 647 :=
  ⟨7, by norm_num, ![3, 3, 5, 5, 5, 5, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_648 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 648 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 7, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_649 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 649 :=
  ⟨6, by norm_num, ![2, 3, 3, 7, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_650 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 650 :=
  ⟨2, by norm_num, ![11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_651 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 651 :=
  ⟨3, by norm_num, ![11, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_652 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 652 :=
  ⟨4, by norm_num, ![5, 7, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_653 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 653 :=
  ⟨5, by norm_num, ![5, 5, 5, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_654 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 654 :=
  ⟨3, by norm_num, ![2, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_655 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 655 :=
  ⟨4, by norm_num, ![2, 11, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_656 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 656 :=
  ⟨5, by norm_num, ![2, 5, 7, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_657 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 657 :=
  ⟨6, by norm_num, ![2, 5, 5, 5, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_658 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 658 :=
  ⟨4, by norm_num, ![2, 2, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_659 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 659 :=
  ⟨3, by norm_num, ![3, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_660 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 660 :=
  ⟨4, by norm_num, ![3, 11, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_661 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 661 :=
  ⟨5, by norm_num, ![3, 5, 7, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_662 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 662 :=
  ⟨5, by norm_num, ![2, 2, 2, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_663 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 663 :=
  ⟨4, by norm_num, ![2, 3, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_664 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 664 :=
  ⟨5, by norm_num, ![2, 3, 11, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_665 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 665 :=
  ⟨6, by norm_num, ![2, 3, 5, 7, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_666 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 666 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_667 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 667 :=
  ⟨5, by norm_num, ![2, 2, 3, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_668 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 668 :=
  ⟨4, by norm_num, ![3, 3, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_669 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 669 :=
  ⟨5, by norm_num, ![3, 3, 11, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_670 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 670 :=
  ⟨6, by norm_num, ![3, 3, 5, 7, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_671 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 671 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_672 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 672 :=
  ⟨5, by norm_num, ![2, 3, 3, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_673 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 673 :=
  ⟨6, by norm_num, ![2, 3, 3, 11, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_674 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 674 :=
  ⟨7, by norm_num, ![2, 3, 3, 5, 7, 7, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_675 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 675 :=
  ⟨3, by norm_num, ![5, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_676 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 676 :=
  ⟨4, by norm_num, ![5, 11, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_677 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 677 :=
  ⟨5, by norm_num, ![3, 3, 3, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_678 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 678 :=
  ⟨6, by norm_num, ![3, 3, 3, 11, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_679 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 679 :=
  ⟨4, by norm_num, ![2, 5, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_680 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 680 :=
  ⟨5, by norm_num, ![2, 5, 11, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_681 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 681 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_682 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 682 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 11, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_683 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 683 :=
  ⟨5, by norm_num, ![2, 2, 5, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_684 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 684 :=
  ⟨4, by norm_num, ![3, 5, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_685 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 685 :=
  ⟨5, by norm_num, ![3, 5, 11, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_686 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 686 :=
  ⟨6, by norm_num, ![3, 3, 3, 3, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_687 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 687 :=
  ⟨6, by norm_num, ![2, 2, 2, 5, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_688 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 688 :=
  ⟨5, by norm_num, ![2, 3, 5, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_689 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 689 :=
  ⟨6, by norm_num, ![2, 3, 5, 11, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_690 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 690 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 3, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_691 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 691 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 5, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_692 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 692 :=
  ⟨6, by norm_num, ![2, 2, 3, 5, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_693 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 693 :=
  ⟨5, by norm_num, ![3, 3, 5, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_694 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 694 :=
  ⟨6, by norm_num, ![3, 3, 5, 11, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_695 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 695 :=
  ⟨7, by norm_num, ![3, 3, 3, 3, 3, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_696 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 696 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 5, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_697 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 697 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_698 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 698 :=
  ⟨2, by norm_num, ![13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_699 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 699 :=
  ⟨3, by norm_num, ![7, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_700 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 700 :=
  ⟨4, by norm_num, ![5, 5, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_701 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 701 :=
  ⟨5, by norm_num, ![5, 5, 11, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_702 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 702 :=
  ⟨3, by norm_num, ![2, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_703 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 703 :=
  ⟨4, by norm_num, ![2, 7, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_704 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 704 :=
  ⟨5, by norm_num, ![2, 5, 5, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_705 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 705 :=
  ⟨6, by norm_num, ![2, 5, 5, 11, 13, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_706 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 706 :=
  ⟨4, by norm_num, ![2, 2, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_707 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 707 :=
  ⟨3, by norm_num, ![3, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_708 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 708 :=
  ⟨4, by norm_num, ![3, 7, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_709 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 709 :=
  ⟨5, by norm_num, ![3, 5, 5, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_710 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 710 :=
  ⟨5, by norm_num, ![2, 2, 2, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_711 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 711 :=
  ⟨4, by norm_num, ![2, 3, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_712 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 712 :=
  ⟨5, by norm_num, ![2, 3, 7, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_713 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 713 :=
  ⟨6, by norm_num, ![2, 3, 5, 5, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_714 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 714 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_715 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 715 :=
  ⟨5, by norm_num, ![2, 2, 3, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_716 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 716 :=
  ⟨4, by norm_num, ![3, 3, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_717 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 717 :=
  ⟨5, by norm_num, ![3, 3, 7, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_718 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 718 :=
  ⟨6, by norm_num, ![3, 3, 5, 5, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_719 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 719 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_720 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 720 :=
  ⟨5, by norm_num, ![2, 3, 3, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_721 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 721 :=
  ⟨6, by norm_num, ![2, 3, 3, 7, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_722 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 722 :=
  ⟨2, by norm_num, ![19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_723 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 723 :=
  ⟨3, by norm_num, ![5, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_724 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 724 :=
  ⟨4, by norm_num, ![5, 7, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_725 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 725 :=
  ⟨5, by norm_num, ![3, 3, 3, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_726 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 726 :=
  ⟨3, by norm_num, ![2, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_727 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 727 :=
  ⟨4, by norm_num, ![2, 5, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_728 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 728 :=
  ⟨5, by norm_num, ![2, 5, 7, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_729 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 729 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_730 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 730 :=
  ⟨4, by norm_num, ![2, 2, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_731 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 731 :=
  ⟨3, by norm_num, ![3, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_732 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 732 :=
  ⟨4, by norm_num, ![3, 5, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_733 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 733 :=
  ⟨5, by norm_num, ![3, 5, 7, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_734 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 734 :=
  ⟨5, by norm_num, ![2, 2, 2, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_735 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 735 :=
  ⟨4, by norm_num, ![2, 3, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_736 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 736 :=
  ⟨5, by norm_num, ![2, 3, 5, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_737 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 737 :=
  ⟨6, by norm_num, ![2, 3, 5, 7, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_738 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 738 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_739 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 739 :=
  ⟨5, by norm_num, ![2, 2, 3, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_740 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 740 :=
  ⟨4, by norm_num, ![3, 3, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_741 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 741 :=
  ⟨5, by norm_num, ![3, 3, 5, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_742 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 742 :=
  ⟨6, by norm_num, ![3, 3, 5, 7, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_743 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 743 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_744 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 744 :=
  ⟨5, by norm_num, ![2, 3, 3, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_745 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 745 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_746 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 746 :=
  ⟨7, by norm_num, ![2, 3, 3, 5, 7, 11, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_747 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 747 :=
  ⟨3, by norm_num, ![5, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_748 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 748 :=
  ⟨4, by norm_num, ![5, 5, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_749 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 749 :=
  ⟨5, by norm_num, ![3, 3, 3, 19, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_750 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 750 :=
  ⟨6, by norm_num, ![3, 3, 3, 5, 13, 23], by decide, by simp [Fin.sum_univ_succ]⟩

private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  interval_cases n
  · exact exists_601
  · exact exists_602
  · exact exists_603
  · exact exists_604
  · exact exists_605
  · exact exists_606
  · exact exists_607
  · exact exists_608
  · exact exists_609
  · exact exists_610
  · exact exists_611
  · exact exists_612
  · exact exists_613
  · exact exists_614
  · exact exists_615
  · exact exists_616
  · exact exists_617
  · exact exists_618
  · exact exists_619
  · exact exists_620
  · exact exists_621
  · exact exists_622
  · exact exists_623
  · exact exists_624
  · exact exists_625
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  interval_cases n
  · exact exists_626
  · exact exists_627
  · exact exists_628
  · exact exists_629
  · exact exists_630
  · exact exists_631
  · exact exists_632
  · exact exists_633
  · exact exists_634
  · exact exists_635
  · exact exists_636
  · exact exists_637
  · exact exists_638
  · exact exists_639
  · exact exists_640
  · exact exists_641
  · exact exists_642
  · exact exists_643
  · exact exists_644
  · exact exists_645
  · exact exists_646
  · exact exists_647
  · exact exists_648
  · exact exists_649
  · exact exists_650
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  interval_cases n
  · exact exists_651
  · exact exists_652
  · exact exists_653
  · exact exists_654
  · exact exists_655
  · exact exists_656
  · exact exists_657
  · exact exists_658
  · exact exists_659
  · exact exists_660
  · exact exists_661
  · exact exists_662
  · exact exists_663
  · exact exists_664
  · exact exists_665
  · exact exists_666
  · exact exists_667
  · exact exists_668
  · exact exists_669
  · exact exists_670
  · exact exists_671
  · exact exists_672
  · exact exists_673
  · exact exists_674
  · exact exists_675
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  interval_cases n
  · exact exists_676
  · exact exists_677
  · exact exists_678
  · exact exists_679
  · exact exists_680
  · exact exists_681
  · exact exists_682
  · exact exists_683
  · exact exists_684
  · exact exists_685
  · exact exists_686
  · exact exists_687
  · exact exists_688
  · exact exists_689
  · exact exists_690
  · exact exists_691
  · exact exists_692
  · exact exists_693
  · exact exists_694
  · exact exists_695
  · exact exists_696
  · exact exists_697
  · exact exists_698
  · exact exists_699
  · exact exists_700
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  interval_cases n
  · exact exists_701
  · exact exists_702
  · exact exists_703
  · exact exists_704
  · exact exists_705
  · exact exists_706
  · exact exists_707
  · exact exists_708
  · exact exists_709
  · exact exists_710
  · exact exists_711
  · exact exists_712
  · exact exists_713
  · exact exists_714
  · exact exists_715
  · exact exists_716
  · exact exists_717
  · exact exists_718
  · exact exists_719
  · exact exists_720
  · exact exists_721
  · exact exists_722
  · exact exists_723
  · exact exists_724
  · exact exists_725
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  interval_cases n
  · exact exists_726
  · exact exists_727
  · exact exists_728
  · exact exists_729
  · exact exists_730
  · exact exists_731
  · exact exists_732
  · exact exists_733
  · exact exists_734
  · exact exists_735
  · exact exists_736
  · exact exists_737
  · exact exists_738
  · exact exists_739
  · exact exists_740
  · exact exists_741
  · exact exists_742
  · exact exists_743
  · exact exists_744
  · exact exists_745
  · exact exists_746
  · exact exists_747
  · exact exists_748
  · exact exists_749
  · exact exists_750

private theorem of_range (n : ℕ) (hlo : 601 ≤ n) (hN : n ≤ 750) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n hlo (Nat.lt_succ_iff.mp h626)
  rcases Nat.lt_or_ge n 651 with h651 | h651
  · exact block_626_650 n h626 (Nat.lt_succ_iff.mp h651)
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n h651 (Nat.lt_succ_iff.mp h676)
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701)
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726)
  exact block_726_750 n h726 hN

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 750 → ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n

def H2 : Prop := ∀ n : ℕ, 750 < n → ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 601 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a275001_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 750
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1
