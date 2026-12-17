import OMAReductions.R_oeis_a389790_R1
import Mathlib

/-
  Every n with 700 < n ≤ 850 is half the sum of two pairs of consecutive primes.
  The leftover is the same claim for every n > 850.
-/

namespace OMA.R_oeis_a389790_R1_H2_R1

open OMA.S_oeis_a389790

private theorem exists_701 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 701 = p + p' + q + q' := by
  refine ⟨19, 677, 23, 683, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 20 ∨ s = 21 ∨ s = 22 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 678 ∨ s = 679 ∨ s = 680 ∨ s = 681 ∨ s = 682 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_702 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 702 = p + p' + q + q' := by
  refine ⟨5, 691, 7, 701, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 692 ∨ s = 693 ∨ s = 694 ∨ s = 695 ∨ s = 696 ∨ s = 697 ∨ s = 698 ∨ s = 699 ∨ s = 700 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_703 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 703 = p + p' + q + q' := by
  refine ⟨89, 607, 97, 613, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 90 ∨ s = 91 ∨ s = 92 ∨ s = 93 ∨ s = 94 ∨ s = 95 ∨ s = 96 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 608 ∨ s = 609 ∨ s = 610 ∨ s = 611 ∨ s = 612 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_704 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 704 = p + p' + q + q' := by
  refine ⟨83, 617, 89, 619, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 84 ∨ s = 85 ∨ s = 86 ∨ s = 87 ∨ s = 88 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 618 := by omega
    subst hs
    norm_num
private theorem exists_705 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 705 = p + p' + q + q' := by
  refine ⟨7, 691, 11, 701, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 692 ∨ s = 693 ∨ s = 694 ∨ s = 695 ∨ s = 696 ∨ s = 697 ∨ s = 698 ∨ s = 699 ∨ s = 700 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_706 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 706 = p + p' + q + q' := by
  refine ⟨23, 677, 29, 683, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 678 ∨ s = 679 ∨ s = 680 ∨ s = 681 ∨ s = 682 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_707 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 707 = p + p' + q + q' := by
  refine ⟨109, 593, 113, 599, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 110 ∨ s = 111 ∨ s = 112 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 594 ∨ s = 595 ∨ s = 596 ∨ s = 597 ∨ s = 598 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_708 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 708 = p + p' + q + q' := by
  refine ⟨11, 691, 13, 701, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 692 ∨ s = 693 ∨ s = 694 ∨ s = 695 ∨ s = 696 ∨ s = 697 ∨ s = 698 ∨ s = 699 ∨ s = 700 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_709 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 709 = p + p' + q + q' := by
  refine ⟨3, 701, 5, 709, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 702 ∨ s = 703 ∨ s = 704 ∨ s = 705 ∨ s = 706 ∨ s = 707 ∨ s = 708 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_710 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 710 = p + p' + q + q' := by
  refine ⟨29, 677, 31, 683, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 678 ∨ s = 679 ∨ s = 680 ∨ s = 681 ∨ s = 682 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_711 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 711 = p + p' + q + q' := by
  refine ⟨5, 701, 7, 709, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 702 ∨ s = 703 ∨ s = 704 ∨ s = 705 ∨ s = 706 ∨ s = 707 ∨ s = 708 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_712 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 712 = p + p' + q + q' := by
  refine ⟨43, 661, 47, 673, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 44 ∨ s = 45 ∨ s = 46 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 662 ∨ s = 663 ∨ s = 664 ∨ s = 665 ∨ s = 666 ∨ s = 667 ∨ s = 668 ∨ s = 669 ∨ s = 670 ∨ s = 671 ∨ s = 672 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_713 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 713 = p + p' + q + q' := by
  refine ⟨23, 683, 29, 691, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 684 ∨ s = 685 ∨ s = 686 ∨ s = 687 ∨ s = 688 ∨ s = 689 ∨ s = 690 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_714 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 714 = p + p' + q + q' := by
  refine ⟨7, 701, 11, 709, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 702 ∨ s = 703 ∨ s = 704 ∨ s = 705 ∨ s = 706 ∨ s = 707 ∨ s = 708 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_715 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 715 = p + p' + q + q' := by
  refine ⟨103, 607, 107, 613, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 104 ∨ s = 105 ∨ s = 106 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 608 ∨ s = 609 ∨ s = 610 ∨ s = 611 ∨ s = 612 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_716 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 716 = p + p' + q + q' := by
  refine ⟨53, 659, 59, 661, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 54 ∨ s = 55 ∨ s = 56 ∨ s = 57 ∨ s = 58 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 660 := by omega
    subst hs
    norm_num
private theorem exists_717 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 717 = p + p' + q + q' := by
  refine ⟨11, 701, 13, 709, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 702 ∨ s = 703 ∨ s = 704 ∨ s = 705 ∨ s = 706 ∨ s = 707 ∨ s = 708 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_718 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 718 = p + p' + q + q' := by
  refine ⟨3, 709, 5, 719, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 710 ∨ s = 711 ∨ s = 712 ∨ s = 713 ∨ s = 714 ∨ s = 715 ∨ s = 716 ∨ s = 717 ∨ s = 718 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_719 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 719 = p + p' + q + q' := by
  refine ⟨37, 677, 41, 683, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 38 ∨ s = 39 ∨ s = 40 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 678 ∨ s = 679 ∨ s = 680 ∨ s = 681 ∨ s = 682 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_720 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 720 = p + p' + q + q' := by
  refine ⟨5, 709, 7, 719, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 710 ∨ s = 711 ∨ s = 712 ∨ s = 713 ∨ s = 714 ∨ s = 715 ∨ s = 716 ∨ s = 717 ∨ s = 718 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_721 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 721 = p + p' + q + q' := by
  refine ⟨31, 683, 37, 691, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 684 ∨ s = 685 ∨ s = 686 ∨ s = 687 ∨ s = 688 ∨ s = 689 ∨ s = 690 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_722 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 722 = p + p' + q + q' := by
  refine ⟨23, 691, 29, 701, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 692 ∨ s = 693 ∨ s = 694 ∨ s = 695 ∨ s = 696 ∨ s = 697 ∨ s = 698 ∨ s = 699 ∨ s = 700 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_723 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 723 = p + p' + q + q' := by
  refine ⟨7, 709, 11, 719, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 710 ∨ s = 711 ∨ s = 712 ∨ s = 713 ∨ s = 714 ∨ s = 715 ∨ s = 716 ∨ s = 717 ∨ s = 718 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_724 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 724 = p + p' + q + q' := by
  refine ⟨61, 659, 67, 661, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 62 ∨ s = 63 ∨ s = 64 ∨ s = 65 ∨ s = 66 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 660 := by omega
    subst hs
    norm_num
private theorem exists_725 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 725 = p + p' + q + q' := by
  refine ⟨43, 677, 47, 683, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 44 ∨ s = 45 ∨ s = 46 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 678 ∨ s = 679 ∨ s = 680 ∨ s = 681 ∨ s = 682 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_726 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 726 = p + p' + q + q' := by
  refine ⟨11, 709, 13, 719, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 710 ∨ s = 711 ∨ s = 712 ∨ s = 713 ∨ s = 714 ∨ s = 715 ∨ s = 716 ∨ s = 717 ∨ s = 718 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_727 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 727 = p + p' + q + q' := by
  refine ⟨3, 719, 5, 727, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 720 ∨ s = 721 ∨ s = 722 ∨ s = 723 ∨ s = 724 ∨ s = 725 ∨ s = 726 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_728 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 728 = p + p' + q + q' := by
  refine ⟨71, 653, 73, 659, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 72 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 654 ∨ s = 655 ∨ s = 656 ∨ s = 657 ∨ s = 658 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_729 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 729 = p + p' + q + q' := by
  refine ⟨5, 719, 7, 727, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 720 ∨ s = 721 ∨ s = 722 ∨ s = 723 ∨ s = 724 ∨ s = 725 ∨ s = 726 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_730 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 730 = p + p' + q + q' := by
  refine ⟨31, 691, 37, 701, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 692 ∨ s = 693 ∨ s = 694 ∨ s = 695 ∨ s = 696 ∨ s = 697 ∨ s = 698 ∨ s = 699 ∨ s = 700 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_731 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 731 = p + p' + q + q' := by
  refine ⟨23, 701, 29, 709, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 702 ∨ s = 703 ∨ s = 704 ∨ s = 705 ∨ s = 706 ∨ s = 707 ∨ s = 708 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_732 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 732 = p + p' + q + q' := by
  refine ⟨7, 719, 11, 727, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 720 ∨ s = 721 ∨ s = 722 ∨ s = 723 ∨ s = 724 ∨ s = 725 ∨ s = 726 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_733 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 733 = p + p' + q + q' := by
  refine ⟨107, 619, 109, 631, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 108 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 620 ∨ s = 621 ∨ s = 622 ∨ s = 623 ∨ s = 624 ∨ s = 625 ∨ s = 626 ∨ s = 627 ∨ s = 628 ∨ s = 629 ∨ s = 630 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_734 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 734 = p + p' + q + q' := by
  refine ⟨3, 727, 5, 733, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 728 ∨ s = 729 ∨ s = 730 ∨ s = 731 ∨ s = 732 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_735 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 735 = p + p' + q + q' := by
  refine ⟨11, 719, 13, 727, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 720 ∨ s = 721 ∨ s = 722 ∨ s = 723 ∨ s = 724 ∨ s = 725 ∨ s = 726 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_736 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 736 = p + p' + q + q' := by
  refine ⟨5, 727, 7, 733, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 728 ∨ s = 729 ∨ s = 730 ∨ s = 731 ∨ s = 732 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_737 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 737 = p + p' + q + q' := by
  refine ⟨47, 683, 53, 691, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 48 ∨ s = 49 ∨ s = 50 ∨ s = 51 ∨ s = 52 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 684 ∨ s = 685 ∨ s = 686 ∨ s = 687 ∨ s = 688 ∨ s = 689 ∨ s = 690 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_738 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 738 = p + p' + q + q' := by
  refine ⟨13, 719, 17, 727, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 14 ∨ s = 15 ∨ s = 16 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 720 ∨ s = 721 ∨ s = 722 ∨ s = 723 ∨ s = 724 ∨ s = 725 ∨ s = 726 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_739 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 739 = p + p' + q + q' := by
  refine ⟨7, 727, 11, 733, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 728 ∨ s = 729 ∨ s = 730 ∨ s = 731 ∨ s = 732 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_740 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 740 = p + p' + q + q' := by
  refine ⟨3, 733, 5, 739, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 734 ∨ s = 735 ∨ s = 736 ∨ s = 737 ∨ s = 738 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_741 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 741 = p + p' + q + q' := by
  refine ⟨17, 719, 19, 727, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 720 ∨ s = 721 ∨ s = 722 ∨ s = 723 ∨ s = 724 ∨ s = 725 ∨ s = 726 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_742 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 742 = p + p' + q + q' := by
  refine ⟨5, 733, 7, 739, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 734 ∨ s = 735 ∨ s = 736 ∨ s = 737 ∨ s = 738 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_743 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 743 = p + p' + q + q' := by
  refine ⟨53, 683, 59, 691, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 54 ∨ s = 55 ∨ s = 56 ∨ s = 57 ∨ s = 58 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 684 ∨ s = 685 ∨ s = 686 ∨ s = 687 ∨ s = 688 ∨ s = 689 ∨ s = 690 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_744 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 744 = p + p' + q + q' := by
  refine ⟨19, 719, 23, 727, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 20 ∨ s = 21 ∨ s = 22 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 720 ∨ s = 721 ∨ s = 722 ∨ s = 723 ∨ s = 724 ∨ s = 725 ∨ s = 726 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_745 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 745 = p + p' + q + q' := by
  refine ⟨3, 739, 5, 743, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 740 ∨ s = 741 ∨ s = 742 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_746 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 746 = p + p' + q + q' := by
  refine ⟨47, 691, 53, 701, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 48 ∨ s = 49 ∨ s = 50 ∨ s = 51 ∨ s = 52 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 692 ∨ s = 693 ∨ s = 694 ∨ s = 695 ∨ s = 696 ∨ s = 697 ∨ s = 698 ∨ s = 699 ∨ s = 700 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_747 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 747 = p + p' + q + q' := by
  refine ⟨5, 739, 7, 743, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 740 ∨ s = 741 ∨ s = 742 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_748 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 748 = p + p' + q + q' := by
  refine ⟨11, 733, 13, 739, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 734 ∨ s = 735 ∨ s = 736 ∨ s = 737 ∨ s = 738 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_749 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 749 = p + p' + q + q' := by
  refine ⟨23, 719, 29, 727, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 720 ∨ s = 721 ∨ s = 722 ∨ s = 723 ∨ s = 724 ∨ s = 725 ∨ s = 726 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_750 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 750 = p + p' + q + q' := by
  refine ⟨7, 739, 11, 743, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 740 ∨ s = 741 ∨ s = 742 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_751 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 751 = p + p' + q + q' := by
  refine ⟨3, 743, 5, 751, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 744 ∨ s = 745 ∨ s = 746 ∨ s = 747 ∨ s = 748 ∨ s = 749 ∨ s = 750 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_752 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 752 = p + p' + q + q' := by
  refine ⟨53, 691, 59, 701, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 54 ∨ s = 55 ∨ s = 56 ∨ s = 57 ∨ s = 58 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 692 ∨ s = 693 ∨ s = 694 ∨ s = 695 ∨ s = 696 ∨ s = 697 ∨ s = 698 ∨ s = 699 ∨ s = 700 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_753 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 753 = p + p' + q + q' := by
  refine ⟨5, 743, 7, 751, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 744 ∨ s = 745 ∨ s = 746 ∨ s = 747 ∨ s = 748 ∨ s = 749 ∨ s = 750 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_754 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 754 = p + p' + q + q' := by
  refine ⟨17, 733, 19, 739, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 734 ∨ s = 735 ∨ s = 736 ∨ s = 737 ∨ s = 738 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_755 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 755 = p + p' + q + q' := by
  refine ⟨47, 701, 53, 709, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 48 ∨ s = 49 ∨ s = 50 ∨ s = 51 ∨ s = 52 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 702 ∨ s = 703 ∨ s = 704 ∨ s = 705 ∨ s = 706 ∨ s = 707 ∨ s = 708 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_756 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 756 = p + p' + q + q' := by
  refine ⟨7, 743, 11, 751, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 744 ∨ s = 745 ∨ s = 746 ∨ s = 747 ∨ s = 748 ∨ s = 749 ∨ s = 750 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_757 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 757 = p + p' + q + q' := by
  refine ⟨19, 733, 23, 739, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 20 ∨ s = 21 ∨ s = 22 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 734 ∨ s = 735 ∨ s = 736 ∨ s = 737 ∨ s = 738 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_758 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 758 = p + p' + q + q' := by
  refine ⟨3, 751, 5, 757, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 752 ∨ s = 753 ∨ s = 754 ∨ s = 755 ∨ s = 756 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_759 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 759 = p + p' + q + q' := by
  refine ⟨11, 743, 13, 751, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 744 ∨ s = 745 ∨ s = 746 ∨ s = 747 ∨ s = 748 ∨ s = 749 ∨ s = 750 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_760 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 760 = p + p' + q + q' := by
  refine ⟨5, 751, 7, 757, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 752 ∨ s = 753 ∨ s = 754 ∨ s = 755 ∨ s = 756 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_761 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 761 = p + p' + q + q' := by
  refine ⟨53, 701, 59, 709, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 54 ∨ s = 55 ∨ s = 56 ∨ s = 57 ∨ s = 58 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 702 ∨ s = 703 ∨ s = 704 ∨ s = 705 ∨ s = 706 ∨ s = 707 ∨ s = 708 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_762 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 762 = p + p' + q + q' := by
  refine ⟨13, 743, 17, 751, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 14 ∨ s = 15 ∨ s = 16 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 744 ∨ s = 745 ∨ s = 746 ∨ s = 747 ∨ s = 748 ∨ s = 749 ∨ s = 750 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_763 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 763 = p + p' + q + q' := by
  refine ⟨3, 757, 5, 761, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 758 ∨ s = 759 ∨ s = 760 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_764 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 764 = p + p' + q + q' := by
  refine ⟨31, 727, 37, 733, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 728 ∨ s = 729 ∨ s = 730 ∨ s = 731 ∨ s = 732 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_765 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 765 = p + p' + q + q' := by
  refine ⟨5, 757, 7, 761, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 758 ∨ s = 759 ∨ s = 760 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_766 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 766 = p + p' + q + q' := by
  refine ⟨11, 751, 13, 757, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 752 ∨ s = 753 ∨ s = 754 ∨ s = 755 ∨ s = 756 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_767 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 767 = p + p' + q + q' := by
  refine ⟨23, 739, 29, 743, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 740 ∨ s = 741 ∨ s = 742 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_768 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 768 = p + p' + q + q' := by
  refine ⟨7, 757, 11, 761, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 758 ∨ s = 759 ∨ s = 760 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_769 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 769 = p + p' + q + q' := by
  refine ⟨3, 761, 5, 769, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 762 ∨ s = 763 ∨ s = 764 ∨ s = 765 ∨ s = 766 ∨ s = 767 ∨ s = 768 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_770 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 770 = p + p' + q + q' := by
  refine ⟨31, 733, 37, 739, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 734 ∨ s = 735 ∨ s = 736 ∨ s = 737 ∨ s = 738 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_771 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 771 = p + p' + q + q' := by
  refine ⟨5, 761, 7, 769, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 762 ∨ s = 763 ∨ s = 764 ∨ s = 765 ∨ s = 766 ∨ s = 767 ∨ s = 768 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_772 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 772 = p + p' + q + q' := by
  refine ⟨17, 751, 19, 757, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 752 ∨ s = 753 ∨ s = 754 ∨ s = 755 ∨ s = 756 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_773 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 773 = p + p' + q + q' := by
  refine ⟨23, 743, 29, 751, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 744 ∨ s = 745 ∨ s = 746 ∨ s = 747 ∨ s = 748 ∨ s = 749 ∨ s = 750 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_774 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 774 = p + p' + q + q' := by
  refine ⟨7, 761, 11, 769, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 762 ∨ s = 763 ∨ s = 764 ∨ s = 765 ∨ s = 766 ∨ s = 767 ∨ s = 768 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_775 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 775 = p + p' + q + q' := by
  refine ⟨3, 769, 5, 773, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 770 ∨ s = 771 ∨ s = 772 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_776 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 776 = p + p' + q + q' := by
  refine ⟨113, 653, 127, 659, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 114 ∨ s = 115 ∨ s = 116 ∨ s = 117 ∨ s = 118 ∨ s = 119 ∨ s = 120 ∨ s = 121 ∨ s = 122 ∨ s = 123 ∨ s = 124 ∨ s = 125 ∨ s = 126 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 654 ∨ s = 655 ∨ s = 656 ∨ s = 657 ∨ s = 658 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_777 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 777 = p + p' + q + q' := by
  refine ⟨5, 769, 7, 773, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 770 ∨ s = 771 ∨ s = 772 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_778 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 778 = p + p' + q + q' := by
  refine ⟨41, 733, 43, 739, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 42 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 734 ∨ s = 735 ∨ s = 736 ∨ s = 737 ∨ s = 738 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_779 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 779 = p + p' + q + q' := by
  refine ⟨53, 719, 59, 727, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 54 ∨ s = 55 ∨ s = 56 ∨ s = 57 ∨ s = 58 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 720 ∨ s = 721 ∨ s = 722 ∨ s = 723 ∨ s = 724 ∨ s = 725 ∨ s = 726 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_780 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 780 = p + p' + q + q' := by
  refine ⟨7, 769, 11, 773, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 770 ∨ s = 771 ∨ s = 772 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_781 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 781 = p + p' + q + q' := by
  refine ⟨31, 743, 37, 751, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 744 ∨ s = 745 ∨ s = 746 ∨ s = 747 ∨ s = 748 ∨ s = 749 ∨ s = 750 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_782 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 782 = p + p' + q + q' := by
  refine ⟨83, 691, 89, 701, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 84 ∨ s = 85 ∨ s = 86 ∨ s = 87 ∨ s = 88 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 692 ∨ s = 693 ∨ s = 694 ∨ s = 695 ∨ s = 696 ∨ s = 697 ∨ s = 698 ∨ s = 699 ∨ s = 700 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_783 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 783 = p + p' + q + q' := by
  refine ⟨11, 769, 13, 773, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 770 ∨ s = 771 ∨ s = 772 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_784 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 784 = p + p' + q + q' := by
  refine ⟨3, 773, 5, 787, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 774 ∨ s = 775 ∨ s = 776 ∨ s = 777 ∨ s = 778 ∨ s = 779 ∨ s = 780 ∨ s = 781 ∨ s = 782 ∨ s = 783 ∨ s = 784 ∨ s = 785 ∨ s = 786 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_785 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 785 = p + p' + q + q' := by
  refine ⟨23, 757, 29, 761, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 758 ∨ s = 759 ∨ s = 760 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_786 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 786 = p + p' + q + q' := by
  refine ⟨5, 773, 7, 787, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 774 ∨ s = 775 ∨ s = 776 ∨ s = 777 ∨ s = 778 ∨ s = 779 ∨ s = 780 ∨ s = 781 ∨ s = 782 ∨ s = 783 ∨ s = 784 ∨ s = 785 ∨ s = 786 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_787 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 787 = p + p' + q + q' := by
  refine ⟨61, 719, 67, 727, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 62 ∨ s = 63 ∨ s = 64 ∨ s = 65 ∨ s = 66 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 720 ∨ s = 721 ∨ s = 722 ∨ s = 723 ∨ s = 724 ∨ s = 725 ∨ s = 726 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_788 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 788 = p + p' + q + q' := by
  refine ⟨31, 751, 37, 757, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 752 ∨ s = 753 ∨ s = 754 ∨ s = 755 ∨ s = 756 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_789 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 789 = p + p' + q + q' := by
  refine ⟨7, 773, 11, 787, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 774 ∨ s = 775 ∨ s = 776 ∨ s = 777 ∨ s = 778 ∨ s = 779 ∨ s = 780 ∨ s = 781 ∨ s = 782 ∨ s = 783 ∨ s = 784 ∨ s = 785 ∨ s = 786 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_790 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 790 = p + p' + q + q' := by
  refine ⟨59, 727, 61, 733, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 60 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 728 ∨ s = 729 ∨ s = 730 ∨ s = 731 ∨ s = 732 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_791 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 791 = p + p' + q + q' := by
  refine ⟨23, 761, 29, 769, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 762 ∨ s = 763 ∨ s = 764 ∨ s = 765 ∨ s = 766 ∨ s = 767 ∨ s = 768 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_792 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 792 = p + p' + q + q' := by
  refine ⟨11, 773, 13, 787, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 774 ∨ s = 775 ∨ s = 776 ∨ s = 777 ∨ s = 778 ∨ s = 779 ∨ s = 780 ∨ s = 781 ∨ s = 782 ∨ s = 783 ∨ s = 784 ∨ s = 785 ∨ s = 786 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_793 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 793 = p + p' + q + q' := by
  refine ⟨31, 757, 37, 761, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 758 ∨ s = 759 ∨ s = 760 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_794 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 794 = p + p' + q + q' := by
  refine ⟨61, 727, 67, 733, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 62 ∨ s = 63 ∨ s = 64 ∨ s = 65 ∨ s = 66 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 728 ∨ s = 729 ∨ s = 730 ∨ s = 731 ∨ s = 732 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_795 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 795 = p + p' + q + q' := by
  refine ⟨13, 773, 17, 787, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 14 ∨ s = 15 ∨ s = 16 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 774 ∨ s = 775 ∨ s = 776 ∨ s = 777 ∨ s = 778 ∨ s = 779 ∨ s = 780 ∨ s = 781 ∨ s = 782 ∨ s = 783 ∨ s = 784 ∨ s = 785 ∨ s = 786 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_796 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 796 = p + p' + q + q' := by
  refine ⟨3, 787, 5, 797, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 788 ∨ s = 789 ∨ s = 790 ∨ s = 791 ∨ s = 792 ∨ s = 793 ∨ s = 794 ∨ s = 795 ∨ s = 796 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_797 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 797 = p + p' + q + q' := by
  refine ⟨23, 769, 29, 773, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 770 ∨ s = 771 ∨ s = 772 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_798 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 798 = p + p' + q + q' := by
  refine ⟨5, 787, 7, 797, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 788 ∨ s = 789 ∨ s = 790 ∨ s = 791 ∨ s = 792 ∨ s = 793 ∨ s = 794 ∨ s = 795 ∨ s = 796 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_799 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 799 = p + p' + q + q' := by
  refine ⟨31, 761, 37, 769, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 762 ∨ s = 763 ∨ s = 764 ∨ s = 765 ∨ s = 766 ∨ s = 767 ∨ s = 768 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_800 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 800 = p + p' + q + q' := by
  refine ⟨61, 733, 67, 739, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 62 ∨ s = 63 ∨ s = 64 ∨ s = 65 ∨ s = 66 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 734 ∨ s = 735 ∨ s = 736 ∨ s = 737 ∨ s = 738 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_801 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 801 = p + p' + q + q' := by
  refine ⟨7, 787, 11, 797, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 788 ∨ s = 789 ∨ s = 790 ∨ s = 791 ∨ s = 792 ∨ s = 793 ∨ s = 794 ∨ s = 795 ∨ s = 796 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_802 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 802 = p + p' + q + q' := by
  refine ⟨71, 727, 73, 733, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 72 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 728 ∨ s = 729 ∨ s = 730 ∨ s = 731 ∨ s = 732 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_803 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 803 = p + p' + q + q' := by
  refine ⟨53, 743, 59, 751, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 54 ∨ s = 55 ∨ s = 56 ∨ s = 57 ∨ s = 58 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 744 ∨ s = 745 ∨ s = 746 ∨ s = 747 ∨ s = 748 ∨ s = 749 ∨ s = 750 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_804 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 804 = p + p' + q + q' := by
  refine ⟨11, 787, 13, 797, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 788 ∨ s = 789 ∨ s = 790 ∨ s = 791 ∨ s = 792 ∨ s = 793 ∨ s = 794 ∨ s = 795 ∨ s = 796 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_805 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 805 = p + p' + q + q' := by
  refine ⟨31, 769, 37, 773, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 770 ∨ s = 771 ∨ s = 772 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_806 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 806 = p + p' + q + q' := by
  refine ⟨23, 773, 29, 787, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 774 ∨ s = 775 ∨ s = 776 ∨ s = 777 ∨ s = 778 ∨ s = 779 ∨ s = 780 ∨ s = 781 ∨ s = 782 ∨ s = 783 ∨ s = 784 ∨ s = 785 ∨ s = 786 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_807 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 807 = p + p' + q + q' := by
  refine ⟨3, 797, 5, 809, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 798 ∨ s = 799 ∨ s = 800 ∨ s = 801 ∨ s = 802 ∨ s = 803 ∨ s = 804 ∨ s = 805 ∨ s = 806 ∨ s = 807 ∨ s = 808 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_808 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 808 = p + p' + q + q' := by
  refine ⟨71, 733, 73, 739, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 72 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 734 ∨ s = 735 ∨ s = 736 ∨ s = 737 ∨ s = 738 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_809 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 809 = p + p' + q + q' := by
  refine ⟨5, 797, 7, 809, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 798 ∨ s = 799 ∨ s = 800 ∨ s = 801 ∨ s = 802 ∨ s = 803 ∨ s = 804 ∨ s = 805 ∨ s = 806 ∨ s = 807 ∨ s = 808 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_810 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 810 = p + p' + q + q' := by
  refine ⟨17, 787, 19, 797, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 788 ∨ s = 789 ∨ s = 790 ∨ s = 791 ∨ s = 792 ∨ s = 793 ∨ s = 794 ∨ s = 795 ∨ s = 796 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_811 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 811 = p + p' + q + q' := by
  refine ⟨61, 743, 67, 751, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 62 ∨ s = 63 ∨ s = 64 ∨ s = 65 ∨ s = 66 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 744 ∨ s = 745 ∨ s = 746 ∨ s = 747 ∨ s = 748 ∨ s = 749 ∨ s = 750 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_812 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 812 = p + p' + q + q' := by
  refine ⟨7, 797, 11, 809, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 798 ∨ s = 799 ∨ s = 800 ∨ s = 801 ∨ s = 802 ∨ s = 803 ∨ s = 804 ∨ s = 805 ∨ s = 806 ∨ s = 807 ∨ s = 808 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_813 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 813 = p + p' + q + q' := by
  refine ⟨19, 787, 23, 797, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 20 ∨ s = 21 ∨ s = 22 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 788 ∨ s = 789 ∨ s = 790 ∨ s = 791 ∨ s = 792 ∨ s = 793 ∨ s = 794 ∨ s = 795 ∨ s = 796 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_814 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 814 = p + p' + q + q' := by
  refine ⟨3, 809, 5, 811, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 810 := by omega
    subst hs
    norm_num
private theorem exists_815 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 815 = p + p' + q + q' := by
  refine ⟨11, 797, 13, 809, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 798 ∨ s = 799 ∨ s = 800 ∨ s = 801 ∨ s = 802 ∨ s = 803 ∨ s = 804 ∨ s = 805 ∨ s = 806 ∨ s = 807 ∨ s = 808 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_816 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 816 = p + p' + q + q' := by
  refine ⟨5, 809, 7, 811, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 810 := by omega
    subst hs
    norm_num
private theorem exists_817 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 817 = p + p' + q + q' := by
  refine ⟨73, 739, 79, 743, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 74 ∨ s = 75 ∨ s = 76 ∨ s = 77 ∨ s = 78 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 740 ∨ s = 741 ∨ s = 742 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_818 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 818 = p + p' + q + q' := by
  refine ⟨13, 797, 17, 809, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 14 ∨ s = 15 ∨ s = 16 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 798 ∨ s = 799 ∨ s = 800 ∨ s = 801 ∨ s = 802 ∨ s = 803 ∨ s = 804 ∨ s = 805 ∨ s = 806 ∨ s = 807 ∨ s = 808 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_819 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 819 = p + p' + q + q' := by
  refine ⟨7, 809, 11, 811, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 810 := by omega
    subst hs
    norm_num
private theorem exists_820 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 820 = p + p' + q + q' := by
  refine ⟨3, 811, 5, 821, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 812 ∨ s = 813 ∨ s = 814 ∨ s = 815 ∨ s = 816 ∨ s = 817 ∨ s = 818 ∨ s = 819 ∨ s = 820 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_821 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 821 = p + p' + q + q' := by
  refine ⟨17, 797, 19, 809, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 798 ∨ s = 799 ∨ s = 800 ∨ s = 801 ∨ s = 802 ∨ s = 803 ∨ s = 804 ∨ s = 805 ∨ s = 806 ∨ s = 807 ∨ s = 808 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_822 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 822 = p + p' + q + q' := by
  refine ⟨5, 811, 7, 821, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 812 ∨ s = 813 ∨ s = 814 ∨ s = 815 ∨ s = 816 ∨ s = 817 ∨ s = 818 ∨ s = 819 ∨ s = 820 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_823 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 823 = p + p' + q + q' := by
  refine ⟨61, 757, 67, 761, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 62 ∨ s = 63 ∨ s = 64 ∨ s = 65 ∨ s = 66 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 758 ∨ s = 759 ∨ s = 760 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_824 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 824 = p + p' + q + q' := by
  refine ⟨19, 797, 23, 809, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 20 ∨ s = 21 ∨ s = 22 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 798 ∨ s = 799 ∨ s = 800 ∨ s = 801 ∨ s = 802 ∨ s = 803 ∨ s = 804 ∨ s = 805 ∨ s = 806 ∨ s = 807 ∨ s = 808 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_825 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 825 = p + p' + q + q' := by
  refine ⟨7, 811, 11, 821, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 812 ∨ s = 813 ∨ s = 814 ∨ s = 815 ∨ s = 816 ∨ s = 817 ∨ s = 818 ∨ s = 819 ∨ s = 820 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_826 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 826 = p + p' + q + q' := by
  refine ⟨3, 821, 5, 823, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 822 := by omega
    subst hs
    norm_num
private theorem exists_827 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 827 = p + p' + q + q' := by
  refine ⟨53, 769, 59, 773, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 54 ∨ s = 55 ∨ s = 56 ∨ s = 57 ∨ s = 58 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 770 ∨ s = 771 ∨ s = 772 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_828 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 828 = p + p' + q + q' := by
  refine ⟨5, 821, 7, 823, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 822 := by omega
    subst hs
    norm_num
private theorem exists_829 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 829 = p + p' + q + q' := by
  refine ⟨3, 823, 5, 827, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 824 ∨ s = 825 ∨ s = 826 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_830 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 830 = p + p' + q + q' := by
  refine ⟨47, 773, 53, 787, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 48 ∨ s = 49 ∨ s = 50 ∨ s = 51 ∨ s = 52 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 774 ∨ s = 775 ∨ s = 776 ∨ s = 777 ∨ s = 778 ∨ s = 779 ∨ s = 780 ∨ s = 781 ∨ s = 782 ∨ s = 783 ∨ s = 784 ∨ s = 785 ∨ s = 786 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_831 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 831 = p + p' + q + q' := by
  refine ⟨5, 823, 7, 827, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 824 ∨ s = 825 ∨ s = 826 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_832 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 832 = p + p' + q + q' := by
  refine ⟨3, 827, 5, 829, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 828 := by omega
    subst hs
    norm_num
private theorem exists_833 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 833 = p + p' + q + q' := by
  refine ⟨29, 797, 31, 809, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 798 ∨ s = 799 ∨ s = 800 ∨ s = 801 ∨ s = 802 ∨ s = 803 ∨ s = 804 ∨ s = 805 ∨ s = 806 ∨ s = 807 ∨ s = 808 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_834 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 834 = p + p' + q + q' := by
  refine ⟨5, 827, 7, 829, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 828 := by omega
    subst hs
    norm_num
private theorem exists_835 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 835 = p + p' + q + q' := by
  refine ⟨61, 769, 67, 773, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 62 ∨ s = 63 ∨ s = 64 ∨ s = 65 ∨ s = 66 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 770 ∨ s = 771 ∨ s = 772 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_836 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 836 = p + p' + q + q' := by
  refine ⟨23, 809, 29, 811, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 810 := by omega
    subst hs
    norm_num
private theorem exists_837 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 837 = p + p' + q + q' := by
  refine ⟨7, 827, 11, 829, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 828 := by omega
    subst hs
    norm_num
private theorem exists_838 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 838 = p + p' + q + q' := by
  refine ⟨3, 829, 5, 839, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 830 ∨ s = 831 ∨ s = 832 ∨ s = 833 ∨ s = 834 ∨ s = 835 ∨ s = 836 ∨ s = 837 ∨ s = 838 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_839 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 839 = p + p' + q + q' := by
  refine ⟨131, 701, 137, 709, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 132 ∨ s = 133 ∨ s = 134 ∨ s = 135 ∨ s = 136 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 702 ∨ s = 703 ∨ s = 704 ∨ s = 705 ∨ s = 706 ∨ s = 707 ∨ s = 708 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_840 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 840 = p + p' + q + q' := by
  refine ⟨5, 829, 7, 839, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 830 ∨ s = 831 ∨ s = 832 ∨ s = 833 ∨ s = 834 ∨ s = 835 ∨ s = 836 ∨ s = 837 ∨ s = 838 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_841 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 841 = p + p' + q + q' := by
  refine ⟨73, 761, 79, 769, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 74 ∨ s = 75 ∨ s = 76 ∨ s = 77 ∨ s = 78 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 762 ∨ s = 763 ∨ s = 764 ∨ s = 765 ∨ s = 766 ∨ s = 767 ∨ s = 768 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_842 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 842 = p + p' + q + q' := by
  refine ⟨23, 811, 29, 821, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 812 ∨ s = 813 ∨ s = 814 ∨ s = 815 ∨ s = 816 ∨ s = 817 ∨ s = 818 ∨ s = 819 ∨ s = 820 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_843 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 843 = p + p' + q + q' := by
  refine ⟨7, 829, 11, 839, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 830 ∨ s = 831 ∨ s = 832 ∨ s = 833 ∨ s = 834 ∨ s = 835 ∨ s = 836 ∨ s = 837 ∨ s = 838 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_844 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 844 = p + p' + q + q' := by
  refine ⟨31, 809, 37, 811, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 810 := by omega
    subst hs
    norm_num
private theorem exists_845 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 845 = p + p' + q + q' := by
  refine ⟨41, 797, 43, 809, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 42 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 798 ∨ s = 799 ∨ s = 800 ∨ s = 801 ∨ s = 802 ∨ s = 803 ∨ s = 804 ∨ s = 805 ∨ s = 806 ∨ s = 807 ∨ s = 808 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_846 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 846 = p + p' + q + q' := by
  refine ⟨11, 829, 13, 839, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 830 ∨ s = 831 ∨ s = 832 ∨ s = 833 ∨ s = 834 ∨ s = 835 ∨ s = 836 ∨ s = 837 ∨ s = 838 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_847 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 847 = p + p' + q + q' := by
  refine ⟨73, 769, 79, 773, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 74 ∨ s = 75 ∨ s = 76 ∨ s = 77 ∨ s = 78 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 770 ∨ s = 771 ∨ s = 772 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_848 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 848 = p + p' + q + q' := by
  refine ⟨23, 821, 29, 823, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 822 := by omega
    subst hs
    norm_num
private theorem exists_849 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 849 = p + p' + q + q' := by
  refine ⟨13, 829, 17, 839, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 14 ∨ s = 15 ∨ s = 16 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 830 ∨ s = 831 ∨ s = 832 ∨ s = 833 ∨ s = 834 ∨ s = 835 ∨ s = 836 ∨ s = 837 ∨ s = 838 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_850 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 850 = p + p' + q + q' := by
  refine ⟨3, 839, 5, 853, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 840 ∨ s = 841 ∨ s = 842 ∨ s = 843 ∨ s = 844 ∨ s = 845 ∨ s = 846 ∨ s = 847 ∨ s = 848 ∨ s = 849 ∨ s = 850 ∨ s = 851 ∨ s = 852 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num

private theorem exists_block_701_720 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 720) (h474 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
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
private theorem exists_block_721_740 (n : ℕ) (hlo : 721 ≤ n) (hhi : n ≤ 740) (h474 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
  · exact exists_721
  · exact exists_722
  · exact exists_723
  · exact exists_724
  · exact exists_725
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
private theorem exists_block_741_760 (n : ℕ) (hlo : 741 ≤ n) (hhi : n ≤ 760) (h474 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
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
  · exact exists_751
  · exact exists_752
  · exact exists_753
  · exact exists_754
  · exact exists_755
  · exact exists_756
  · exact exists_757
  · exact exists_758
  · exact exists_759
  · exact exists_760
private theorem exists_block_761_780 (n : ℕ) (hlo : 761 ≤ n) (hhi : n ≤ 780) (h474 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
  · exact exists_761
  · exact exists_762
  · exact exists_763
  · exact exists_764
  · exact exists_765
  · exact exists_766
  · exact exists_767
  · exact exists_768
  · exact exists_769
  · exact exists_770
  · exact exists_771
  · exact exists_772
  · exact exists_773
  · exact exists_774
  · exact exists_775
  · exact exists_776
  · exact exists_777
  · exact exists_778
  · exact exists_779
  · exact exists_780
private theorem exists_block_781_800 (n : ℕ) (hlo : 781 ≤ n) (hhi : n ≤ 800) (h474 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
  · exact exists_781
  · exact exists_782
  · exact exists_783
  · exact exists_784
  · exact exists_785
  · exact exists_786
  · exact exists_787
  · exact exists_788
  · exact exists_789
  · exact exists_790
  · exact exists_791
  · exact exists_792
  · exact exists_793
  · exact exists_794
  · exact exists_795
  · exact exists_796
  · exact exists_797
  · exact exists_798
  · exact exists_799
  · exact exists_800
private theorem exists_block_801_820 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 820) (h474 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
  · exact exists_801
  · exact exists_802
  · exact exists_803
  · exact exists_804
  · exact exists_805
  · exact exists_806
  · exact exists_807
  · exact exists_808
  · exact exists_809
  · exact exists_810
  · exact exists_811
  · exact exists_812
  · exact exists_813
  · exact exists_814
  · exact exists_815
  · exact exists_816
  · exact exists_817
  · exact exists_818
  · exact exists_819
  · exact exists_820
private theorem exists_block_821_840 (n : ℕ) (hlo : 821 ≤ n) (hhi : n ≤ 840) (h474 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
  · exact exists_821
  · exact exists_822
  · exact exists_823
  · exact exists_824
  · exact exists_825
  · exact exists_826
  · exact exists_827
  · exact exists_828
  · exact exists_829
  · exact exists_830
  · exact exists_831
  · exact exists_832
  · exact exists_833
  · exact exists_834
  · exact exists_835
  · exact exists_836
  · exact exists_837
  · exact exists_838
  · exact exists_839
  · exact exists_840
private theorem exists_block_841_850 (n : ℕ) (hlo : 841 ≤ n) (hhi : n ≤ 850) (h474 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
  · exact exists_841
  · exact exists_842
  · exact exists_843
  · exact exists_844
  · exact exists_845
  · exact exists_846
  · exact exists_847
  · exact exists_848
  · exact exists_849
  · exact exists_850

private theorem exists_of_range (n : ℕ) (hn : 700 < n) (hN : n ≤ 850) (h474 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  have hlo : 701 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 850 := hN
  rcases Nat.lt_or_ge n 721 with hcut721 | hcut721
  · exact exists_block_701_720 n hlo (Nat.lt_succ_iff.mp hcut721) h474
  rcases Nat.lt_or_ge n 741 with hcut741 | hcut741
  · exact exists_block_721_740 n hcut721 (Nat.lt_succ_iff.mp hcut741) h474
  rcases Nat.lt_or_ge n 761 with hcut761 | hcut761
  · exact exists_block_741_760 n hcut741 (Nat.lt_succ_iff.mp hcut761) h474
  rcases Nat.lt_or_ge n 781 with hcut781 | hcut781
  · exact exists_block_761_780 n hcut761 (Nat.lt_succ_iff.mp hcut781) h474
  rcases Nat.lt_or_ge n 801 with hcut801 | hcut801
  · exact exists_block_781_800 n hcut781 (Nat.lt_succ_iff.mp hcut801) h474
  rcases Nat.lt_or_ge n 821 with hcut821 | hcut821
  · exact exists_block_801_820 n hcut801 (Nat.lt_succ_iff.mp hcut821) h474
  rcases Nat.lt_or_ge n 841 with hcut841 | hcut841
  · exact exists_block_821_840 n hcut821 (Nat.lt_succ_iff.mp hcut841) h474
  exact exists_block_841_850 n hcut841 hhi h474

def H1 : Prop :=
  ∀ n : ℕ, 700 < n → n ≤ 850 → 474 ≤ n →
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧
      IsNextPrime q q' ∧ 2 * n = p + p' + q + q'

def H2 : Prop :=
  ∀ n : ℕ, 850 < n → 474 ≤ n →
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧
      IsNextPrime q q' ∧ 2 * n = p + p' + q + q'

theorem H1_holds : H1 := by
  intro n hn hN h474
  exact exists_of_range n hn hN h474

theorem main : H1 → H2 → OMA.R_oeis_a389790_R1.H2 := by
  intro h1 h2 n hn h474
  rcases Nat.lt_or_ge 850 n with h | h
  · exact h2 n h h474
  · exact h1 n hn h h474

end OMA.R_oeis_a389790_R1_H2_R1
