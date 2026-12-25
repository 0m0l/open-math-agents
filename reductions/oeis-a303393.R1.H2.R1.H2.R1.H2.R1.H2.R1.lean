import OMAReductions.R_oeis_a303393_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a303393.R1.H2.R1.H2.R1.H2.R1 at n = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a303393_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a303393

private theorem exists_601 (_h5 : ¬ 5 ∣ 4 * 601 + 1) :
    ∃ i j m : ℕ, 601 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_602 (_h5 : ¬ 5 ∣ 4 * 602 + 1) :
    ∃ i j m : ℕ, 602 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 600, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨0, 49, by norm_num⟩
private theorem exists_603 (_h5 : ¬ 5 ∣ 4 * 603 + 1) :
    ∃ i j m : ℕ, 603 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 601, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 49, by norm_num⟩
private theorem exists_604 (_h5 : ¬ 5 ∣ 4 * 604 + 1) :
    ∃ i j m : ℕ, 604 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 598, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨32, 37, by norm_num⟩
private theorem exists_605 (_h5 : ¬ 5 ∣ 4 * 605 + 1) :
    ∃ i j m : ℕ, 605 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨1, 1, 595, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨34, 35, by norm_num⟩
private theorem exists_606 (_h5 : ¬ 5 ∣ 4 * 606 + 1) :
    ∃ i j m : ℕ, 606 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_607 (_h5 : ¬ 5 ∣ 4 * 607 + 1) :
    ∃ i j m : ℕ, 607 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 605, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨30, 39, by norm_num⟩
private theorem exists_608 (_h5 : ¬ 5 ∣ 4 * 608 + 1) :
    ∃ i j m : ℕ, 608 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 606, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨11, 48, by norm_num⟩
private theorem exists_609 (_h5 : ¬ 5 ∣ 4 * 609 + 1) :
    ∃ i j m : ℕ, 609 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 583, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨22, 43, by norm_num⟩
private theorem exists_610 (_h5 : ¬ 5 ∣ 4 * 610 + 1) :
    ∃ i j m : ℕ, 610 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 604, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 49, by norm_num⟩
private theorem exists_611 (_h5 : ¬ 5 ∣ 4 * 611 + 1) :
    ∃ i j m : ℕ, 611 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_612 (_h5 : ¬ 5 ∣ 4 * 612 + 1) :
    ∃ i j m : ℕ, 612 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 610, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨29, 40, by norm_num⟩
private theorem exists_613 (_h5 : ¬ 5 ∣ 4 * 613 + 1) :
    ∃ i j m : ℕ, 613 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 587, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨18, 45, by norm_num⟩
private theorem exists_614 (_h5 : ¬ 5 ∣ 4 * 614 + 1) :
    ∃ i j m : ℕ, 614 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 588, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 48, by norm_num⟩
private theorem exists_615 (_h5 : ¬ 5 ∣ 4 * 615 + 1) :
    ∃ i j m : ℕ, 615 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 609, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨6, 49, by norm_num⟩
private theorem exists_616 (_h5 : ¬ 5 ∣ 4 * 616 + 1) :
    ∃ i j m : ℕ, 616 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_617 (_h5 : ¬ 5 ∣ 4 * 617 + 1) :
    ∃ i j m : ℕ, 617 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨1, 2, 587, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨18, 45, by norm_num⟩
private theorem exists_618 (_h5 : ¬ 5 ∣ 4 * 618 + 1) :
    ∃ i j m : ℕ, 618 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 616, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 49, by norm_num⟩
private theorem exists_619 (_h5 : ¬ 5 ∣ 4 * 619 + 1) :
    ∃ i j m : ℕ, 619 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 3, 493, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨23, 38, by norm_num⟩
private theorem exists_620 (_h5 : ¬ 5 ∣ 4 * 620 + 1) :
    ∃ i j m : ℕ, 620 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 618, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 48, by norm_num⟩
private theorem exists_621 (_h5 : ¬ 5 ∣ 4 * 621 + 1) :
    ∃ i j m : ℕ, 621 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_622 (_h5 : ¬ 5 ∣ 4 * 622 + 1) :
    ∃ i j m : ℕ, 622 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 616, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 49, by norm_num⟩
private theorem exists_623 (_h5 : ¬ 5 ∣ 4 * 623 + 1) :
    ∃ i j m : ℕ, 623 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 597, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨25, 42, by norm_num⟩
private theorem exists_624 (_h5 : ¬ 5 ∣ 4 * 624 + 1) :
    ∃ i j m : ℕ, 624 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 618, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 48, by norm_num⟩
private theorem exists_625 (_h5 : ¬ 5 ∣ 4 * 625 + 1) :
    ∃ i j m : ℕ, 625 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 623, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨27, 42, by norm_num⟩
private theorem exists_626 (_h5 : ¬ 5 ∣ 4 * 626 + 1) :
    ∃ i j m : ℕ, 626 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_627 (_h5 : ¬ 5 ∣ 4 * 627 + 1) :
    ∃ i j m : ℕ, 627 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 625, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨1, 50, by norm_num⟩
private theorem exists_628 (_h5 : ¬ 5 ∣ 4 * 628 + 1) :
    ∃ i j m : ℕ, 628 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 3, 502, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨28, 35, by norm_num⟩
private theorem exists_629 (_h5 : ¬ 5 ∣ 4 * 629 + 1) :
    ∃ i j m : ℕ, 629 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 627, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨3, 50, by norm_num⟩
private theorem exists_630 (_h5 : ¬ 5 ∣ 4 * 630 + 1) :
    ∃ i j m : ℕ, 630 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 604, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 49, by norm_num⟩
private theorem exists_631 (_h5 : ¬ 5 ∣ 4 * 631 + 1) :
    ∃ i j m : ℕ, 631 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_632 (_h5 : ¬ 5 ∣ 4 * 632 + 1) :
    ∃ i j m : ℕ, 632 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 630, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨35, 36, by norm_num⟩
private theorem exists_633 (_h5 : ¬ 5 ∣ 4 * 633 + 1) :
    ∃ i j m : ℕ, 633 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 631, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨5, 50, by norm_num⟩
private theorem exists_634 (_h5 : ¬ 5 ∣ 4 * 634 + 1) :
    ∃ i j m : ℕ, 634 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 632, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨15, 48, by norm_num⟩
private theorem exists_635 (_h5 : ¬ 5 ∣ 4 * 635 + 1) :
    ∃ i j m : ℕ, 635 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 633, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨18, 47, by norm_num⟩
private theorem exists_636 (_h5 : ¬ 5 ∣ 4 * 636 + 1) :
    ∃ i j m : ℕ, 636 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_637 (_h5 : ¬ 5 ∣ 4 * 637 + 1) :
    ∃ i j m : ℕ, 637 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 631, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨5, 50, by norm_num⟩
private theorem exists_638 (_h5 : ¬ 5 ∣ 4 * 638 + 1) :
    ∃ i j m : ℕ, 638 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 636, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨12, 49, by norm_num⟩
private theorem exists_639 (_h5 : ¬ 5 ∣ 4 * 639 + 1) :
    ∃ i j m : ℕ, 639 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 637, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 50, by norm_num⟩
private theorem exists_640 (_h5 : ¬ 5 ∣ 4 * 640 + 1) :
    ∃ i j m : ℕ, 640 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 3, 514, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨11, 44, by norm_num⟩
private theorem exists_641 (_h5 : ¬ 5 ∣ 4 * 641 + 1) :
    ∃ i j m : ℕ, 641 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_642 (_h5 : ¬ 5 ∣ 4 * 642 + 1) :
    ∃ i j m : ℕ, 642 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 640, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨25, 44, by norm_num⟩
private theorem exists_643 (_h5 : ¬ 5 ∣ 4 * 643 + 1) :
    ∃ i j m : ℕ, 643 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 637, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 50, by norm_num⟩
private theorem exists_644 (_h5 : ¬ 5 ∣ 4 * 644 + 1) :
    ∃ i j m : ℕ, 644 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 618, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 48, by norm_num⟩
private theorem exists_645 (_h5 : ¬ 5 ∣ 4 * 645 + 1) :
    ∃ i j m : ℕ, 645 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 639, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨21, 46, by norm_num⟩
private theorem exists_646 (_h5 : ¬ 5 ∣ 4 * 646 + 1) :
    ∃ i j m : ℕ, 646 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_647 (_h5 : ¬ 5 ∣ 4 * 647 + 1) :
    ∃ i j m : ℕ, 647 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 645, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨9, 50, by norm_num⟩
private theorem exists_648 (_h5 : ¬ 5 ∣ 4 * 648 + 1) :
    ∃ i j m : ℕ, 648 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 3, 522, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 45, by norm_num⟩
private theorem exists_649 (_h5 : ¬ 5 ∣ 4 * 649 + 1) :
    ∃ i j m : ℕ, 649 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 623, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨27, 42, by norm_num⟩
private theorem exists_650 (_h5 : ¬ 5 ∣ 4 * 650 + 1) :
    ∃ i j m : ℕ, 650 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 648, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 48, by norm_num⟩
private theorem exists_651 (_h5 : ¬ 5 ∣ 4 * 651 + 1) :
    ∃ i j m : ℕ, 651 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_652 (_h5 : ¬ 5 ∣ 4 * 652 + 1) :
    ∃ i j m : ℕ, 652 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 650, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨0, 51, by norm_num⟩
private theorem exists_653 (_h5 : ¬ 5 ∣ 4 * 653 + 1) :
    ∃ i j m : ℕ, 653 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 651, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 51, by norm_num⟩
private theorem exists_654 (_h5 : ¬ 5 ∣ 4 * 654 + 1) :
    ∃ i j m : ℕ, 654 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 652, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨20, 47, by norm_num⟩
private theorem exists_655 (_h5 : ¬ 5 ∣ 4 * 655 + 1) :
    ∃ i j m : ℕ, 655 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 649, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨14, 49, by norm_num⟩
private theorem exists_656 (_h5 : ¬ 5 ∣ 4 * 656 + 1) :
    ∃ i j m : ℕ, 656 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_657 (_h5 : ¬ 5 ∣ 4 * 657 + 1) :
    ∃ i j m : ℕ, 657 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 655, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨11, 50, by norm_num⟩
private theorem exists_658 (_h5 : ¬ 5 ∣ 4 * 658 + 1) :
    ∃ i j m : ℕ, 658 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 652, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨20, 47, by norm_num⟩
private theorem exists_659 (_h5 : ¬ 5 ∣ 4 * 659 + 1) :
    ∃ i j m : ℕ, 659 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 633, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨18, 47, by norm_num⟩
private theorem exists_660 (_h5 : ¬ 5 ∣ 4 * 660 + 1) :
    ∃ i j m : ℕ, 660 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 658, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨28, 43, by norm_num⟩
private theorem exists_661 (_h5 : ¬ 5 ∣ 4 * 661 + 1) :
    ∃ i j m : ℕ, 661 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_662 (_h5 : ¬ 5 ∣ 4 * 662 + 1) :
    ∃ i j m : ℕ, 662 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 636, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨12, 49, by norm_num⟩
private theorem exists_663 (_h5 : ¬ 5 ∣ 4 * 663 + 1) :
    ∃ i j m : ℕ, 663 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 661, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨23, 46, by norm_num⟩
private theorem exists_664 (_h5 : ¬ 5 ∣ 4 * 664 + 1) :
    ∃ i j m : ℕ, 664 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 658, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨28, 43, by norm_num⟩
private theorem exists_665 (_h5 : ¬ 5 ∣ 4 * 665 + 1) :
    ∃ i j m : ℕ, 665 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 659, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨6, 51, by norm_num⟩
private theorem exists_666 (_h5 : ¬ 5 ∣ 4 * 666 + 1) :
    ∃ i j m : ℕ, 666 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_667 (_h5 : ¬ 5 ∣ 4 * 667 + 1) :
    ∃ i j m : ℕ, 667 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 661, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨23, 46, by norm_num⟩
private theorem exists_668 (_h5 : ¬ 5 ∣ 4 * 668 + 1) :
    ∃ i j m : ℕ, 668 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 666, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 51, by norm_num⟩
private theorem exists_669 (_h5 : ¬ 5 ∣ 4 * 669 + 1) :
    ∃ i j m : ℕ, 669 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 667, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 50, by norm_num⟩
private theorem exists_670 (_h5 : ¬ 5 ∣ 4 * 670 + 1) :
    ∃ i j m : ℕ, 670 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 664, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨16, 49, by norm_num⟩
private theorem exists_671 (_h5 : ¬ 5 ∣ 4 * 671 + 1) :
    ∃ i j m : ℕ, 671 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_672 (_h5 : ¬ 5 ∣ 4 * 672 + 1) :
    ∃ i j m : ℕ, 672 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 666, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 51, by norm_num⟩
private theorem exists_673 (_h5 : ¬ 5 ∣ 4 * 673 + 1) :
    ∃ i j m : ℕ, 673 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 667, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 50, by norm_num⟩
private theorem exists_674 (_h5 : ¬ 5 ∣ 4 * 674 + 1) :
    ∃ i j m : ℕ, 674 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 672, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨33, 40, by norm_num⟩
private theorem exists_675 (_h5 : ¬ 5 ∣ 4 * 675 + 1) :
    ∃ i j m : ℕ, 675 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 673, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨22, 47, by norm_num⟩
private theorem exists_676 (_h5 : ¬ 5 ∣ 4 * 676 + 1) :
    ∃ i j m : ℕ, 676 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_677 (_h5 : ¬ 5 ∣ 4 * 677 + 1) :
    ∃ i j m : ℕ, 677 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 675, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨10, 51, by norm_num⟩
private theorem exists_678 (_h5 : ¬ 5 ∣ 4 * 678 + 1) :
    ∃ i j m : ℕ, 678 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 676, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨1, 52, by norm_num⟩
private theorem exists_679 (_h5 : ¬ 5 ∣ 4 * 679 + 1) :
    ∃ i j m : ℕ, 679 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 673, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨22, 47, by norm_num⟩
private theorem exists_680 (_h5 : ¬ 5 ∣ 4 * 680 + 1) :
    ∃ i j m : ℕ, 680 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 678, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨3, 52, by norm_num⟩
private theorem exists_681 (_h5 : ¬ 5 ∣ 4 * 681 + 1) :
    ∃ i j m : ℕ, 681 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_682 (_h5 : ¬ 5 ∣ 4 * 682 + 1) :
    ∃ i j m : ℕ, 682 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 676, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨1, 52, by norm_num⟩
private theorem exists_683 (_h5 : ¬ 5 ∣ 4 * 683 + 1) :
    ∃ i j m : ℕ, 683 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 681, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨15, 50, by norm_num⟩
private theorem exists_684 (_h5 : ¬ 5 ∣ 4 * 684 + 1) :
    ∃ i j m : ℕ, 684 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 682, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨5, 52, by norm_num⟩
private theorem exists_685 (_h5 : ¬ 5 ∣ 4 * 685 + 1) :
    ∃ i j m : ℕ, 685 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 659, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨6, 51, by norm_num⟩
private theorem exists_686 (_h5 : ¬ 5 ∣ 4 * 686 + 1) :
    ∃ i j m : ℕ, 686 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_687 (_h5 : ¬ 5 ∣ 4 * 687 + 1) :
    ∃ i j m : ℕ, 687 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 685, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨25, 46, by norm_num⟩
private theorem exists_688 (_h5 : ¬ 5 ∣ 4 * 688 + 1) :
    ∃ i j m : ℕ, 688 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 686, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨12, 51, by norm_num⟩
private theorem exists_689 (_h5 : ¬ 5 ∣ 4 * 689 + 1) :
    ∃ i j m : ℕ, 689 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 687, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨30, 43, by norm_num⟩
private theorem exists_690 (_h5 : ¬ 5 ∣ 4 * 690 + 1) :
    ∃ i j m : ℕ, 690 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 688, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 52, by norm_num⟩
private theorem exists_691 (_h5 : ¬ 5 ∣ 4 * 691 + 1) :
    ∃ i j m : ℕ, 691 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_692 (_h5 : ¬ 5 ∣ 4 * 692 + 1) :
    ∃ i j m : ℕ, 692 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 686, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨12, 51, by norm_num⟩
private theorem exists_693 (_h5 : ¬ 5 ∣ 4 * 693 + 1) :
    ∃ i j m : ℕ, 693 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 687, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨30, 43, by norm_num⟩
private theorem exists_694 (_h5 : ¬ 5 ∣ 4 * 694 + 1) :
    ∃ i j m : ℕ, 694 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 688, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 52, by norm_num⟩
private theorem exists_695 (_h5 : ¬ 5 ∣ 4 * 695 + 1) :
    ∃ i j m : ℕ, 695 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 669, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨34, 39, by norm_num⟩
private theorem exists_696 (_h5 : ¬ 5 ∣ 4 * 696 + 1) :
    ∃ i j m : ℕ, 696 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_697 (_h5 : ¬ 5 ∣ 4 * 697 + 1) :
    ∃ i j m : ℕ, 697 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 3, 571, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨13, 46, by norm_num⟩
private theorem exists_698 (_h5 : ¬ 5 ∣ 4 * 698 + 1) :
    ∃ i j m : ℕ, 698 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 696, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨9, 52, by norm_num⟩
private theorem exists_699 (_h5 : ¬ 5 ∣ 4 * 699 + 1) :
    ∃ i j m : ℕ, 699 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 697, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 50, by norm_num⟩
private theorem exists_700 (_h5 : ¬ 5 ∣ 4 * 700 + 1) :
    ∃ i j m : ℕ, 700 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 694, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨29, 44, by norm_num⟩
private theorem exists_701 (_h5 : ¬ 5 ∣ 4 * 701 + 1) :
    ∃ i j m : ℕ, 701 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_702 (_h5 : ¬ 5 ∣ 4 * 702 + 1) :
    ∃ i j m : ℕ, 702 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 700, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨20, 49, by norm_num⟩
private theorem exists_703 (_h5 : ¬ 5 ∣ 4 * 703 + 1) :
    ∃ i j m : ℕ, 703 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 697, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 50, by norm_num⟩
private theorem exists_704 (_h5 : ¬ 5 ∣ 4 * 704 + 1) :
    ∃ i j m : ℕ, 704 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 702, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨0, 53, by norm_num⟩
private theorem exists_705 (_h5 : ¬ 5 ∣ 4 * 705 + 1) :
    ∃ i j m : ℕ, 705 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 703, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 53, by norm_num⟩
private theorem exists_706 (_h5 : ¬ 5 ∣ 4 * 706 + 1) :
    ∃ i j m : ℕ, 706 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_707 (_h5 : ¬ 5 ∣ 4 * 707 + 1) :
    ∃ i j m : ℕ, 707 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 681, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨15, 50, by norm_num⟩
private theorem exists_708 (_h5 : ¬ 5 ∣ 4 * 708 + 1) :
    ∃ i j m : ℕ, 708 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 706, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 53, by norm_num⟩
private theorem exists_709 (_h5 : ¬ 5 ∣ 4 * 709 + 1) :
    ∃ i j m : ℕ, 709 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 703, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨2, 53, by norm_num⟩
private theorem exists_710 (_h5 : ¬ 5 ∣ 4 * 710 + 1) :
    ∃ i j m : ℕ, 710 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 708, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨23, 48, by norm_num⟩
private theorem exists_711 (_h5 : ¬ 5 ∣ 4 * 711 + 1) :
    ∃ i j m : ℕ, 711 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_712 (_h5 : ¬ 5 ∣ 4 * 712 + 1) :
    ∃ i j m : ℕ, 712 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 706, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 53, by norm_num⟩
private theorem exists_713 (_h5 : ¬ 5 ∣ 4 * 713 + 1) :
    ∃ i j m : ℕ, 713 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 711, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨6, 53, by norm_num⟩
private theorem exists_714 (_h5 : ¬ 5 ∣ 4 * 714 + 1) :
    ∃ i j m : ℕ, 714 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 708, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨23, 48, by norm_num⟩
private theorem exists_715 (_h5 : ¬ 5 ∣ 4 * 715 + 1) :
    ∃ i j m : ℕ, 715 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 713, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨33, 42, by norm_num⟩
private theorem exists_716 (_h5 : ¬ 5 ∣ 4 * 716 + 1) :
    ∃ i j m : ℕ, 716 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_717 (_h5 : ¬ 5 ∣ 4 * 717 + 1) :
    ∃ i j m : ℕ, 717 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 715, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨19, 50, by norm_num⟩
private theorem exists_718 (_h5 : ¬ 5 ∣ 4 * 718 + 1) :
    ∃ i j m : ℕ, 718 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 4, 92, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨12, 15, by norm_num⟩
private theorem exists_719 (_h5 : ¬ 5 ∣ 4 * 719 + 1) :
    ∃ i j m : ℕ, 719 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 713, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨33, 42, by norm_num⟩
private theorem exists_720 (_h5 : ¬ 5 ∣ 4 * 720 + 1) :
    ∃ i j m : ℕ, 720 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 718, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 53, by norm_num⟩
private theorem exists_721 (_h5 : ¬ 5 ∣ 4 * 721 + 1) :
    ∃ i j m : ℕ, 721 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_722 (_h5 : ¬ 5 ∣ 4 * 722 + 1) :
    ∃ i j m : ℕ, 722 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 696, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨9, 52, by norm_num⟩
private theorem exists_723 (_h5 : ¬ 5 ∣ 4 * 723 + 1) :
    ∃ i j m : ℕ, 723 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 721, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨22, 49, by norm_num⟩
private theorem exists_724 (_h5 : ¬ 5 ∣ 4 * 724 + 1) :
    ∃ i j m : ℕ, 724 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 718, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 53, by norm_num⟩
private theorem exists_725 (_h5 : ¬ 5 ∣ 4 * 725 + 1) :
    ∃ i j m : ℕ, 725 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 699, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨14, 51, by norm_num⟩
private theorem exists_726 (_h5 : ¬ 5 ∣ 4 * 726 + 1) :
    ∃ i j m : ℕ, 726 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_727 (_h5 : ¬ 5 ∣ 4 * 727 + 1) :
    ∃ i j m : ℕ, 727 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 721, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨22, 49, by norm_num⟩
private theorem exists_728 (_h5 : ¬ 5 ∣ 4 * 728 + 1) :
    ∃ i j m : ℕ, 728 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 702, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨0, 53, by norm_num⟩
private theorem exists_729 (_h5 : ¬ 5 ∣ 4 * 729 + 1) :
    ∃ i j m : ℕ, 729 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 727, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨10, 53, by norm_num⟩
private theorem exists_730 (_h5 : ¬ 5 ∣ 4 * 730 + 1) :
    ∃ i j m : ℕ, 730 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 724, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨31, 44, by norm_num⟩
private theorem exists_731 (_h5 : ¬ 5 ∣ 4 * 731 + 1) :
    ∃ i j m : ℕ, 731 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_732 (_h5 : ¬ 5 ∣ 4 * 732 + 1) :
    ∃ i j m : ℕ, 732 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 706, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨4, 53, by norm_num⟩
private theorem exists_733 (_h5 : ¬ 5 ∣ 4 * 733 + 1) :
    ∃ i j m : ℕ, 733 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 731, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨3, 54, by norm_num⟩
private theorem exists_734 (_h5 : ¬ 5 ∣ 4 * 734 + 1) :
    ∃ i j m : ℕ, 734 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 732, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨15, 52, by norm_num⟩
private theorem exists_735 (_h5 : ¬ 5 ∣ 4 * 735 + 1) :
    ∃ i j m : ℕ, 735 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 729, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨1, 54, by norm_num⟩
private theorem exists_736 (_h5 : ¬ 5 ∣ 4 * 736 + 1) :
    ∃ i j m : ℕ, 736 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_737 (_h5 : ¬ 5 ∣ 4 * 737 + 1) :
    ∃ i j m : ℕ, 737 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 735, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨5, 54, by norm_num⟩
private theorem exists_738 (_h5 : ¬ 5 ∣ 4 * 738 + 1) :
    ∃ i j m : ℕ, 738 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 732, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨15, 52, by norm_num⟩
private theorem exists_739 (_h5 : ¬ 5 ∣ 4 * 739 + 1) :
    ∃ i j m : ℕ, 739 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 2, 713, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨33, 42, by norm_num⟩
private theorem exists_740 (_h5 : ¬ 5 ∣ 4 * 740 + 1) :
    ∃ i j m : ℕ, 740 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 738, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨12, 53, by norm_num⟩
private theorem exists_741 (_h5 : ¬ 5 ∣ 4 * 741 + 1) :
    ∃ i j m : ℕ, 741 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_742 (_h5 : ¬ 5 ∣ 4 * 742 + 1) :
    ∃ i j m : ℕ, 742 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 3, 616, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨8, 49, by norm_num⟩
private theorem exists_743 (_h5 : ¬ 5 ∣ 4 * 743 + 1) :
    ∃ i j m : ℕ, 743 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 741, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 54, by norm_num⟩
private theorem exists_744 (_h5 : ¬ 5 ∣ 4 * 744 + 1) :
    ∃ i j m : ℕ, 744 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 742, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨37, 40, by norm_num⟩
private theorem exists_745 (_h5 : ¬ 5 ∣ 4 * 745 + 1) :
    ∃ i j m : ℕ, 745 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 739, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨29, 46, by norm_num⟩
private theorem exists_746 (_h5 : ¬ 5 ∣ 4 * 746 + 1) :
    ∃ i j m : ℕ, 746 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
  absurd (by decide) _h5
private theorem exists_747 (_h5 : ¬ 5 ∣ 4 * 747 + 1) :
    ∃ i j m : ℕ, 747 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 741, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨7, 54, by norm_num⟩
private theorem exists_748 (_h5 : ¬ 5 ∣ 4 * 748 + 1) :
    ∃ i j m : ℕ, 748 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 1, 742, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨37, 40, by norm_num⟩
private theorem exists_749 (_h5 : ¬ 5 ∣ 4 * 749 + 1) :
    ∃ i j m : ℕ, 749 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 747, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨35, 42, by norm_num⟩
private theorem exists_750 (_h5 : ¬ 5 ∣ 4 * 750 + 1) :
    ∃ i j m : ℕ, 750 = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) :=
by
  refine ⟨0, 0, 748, by norm_num, ?_⟩
  apply Nat.eq_sq_add_sq_iff.mp
  exact ⟨17, 52, by norm_num⟩

private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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

private theorem of_range (n : ℕ) (hlo : 601 ≤ n) (hN : n ≤ 750) (h0 : ¬ 5 ∣ 4 * n + 1) :
    ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1)) := by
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

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 750 → ¬ 5 ∣ 4 * n + 1 → ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1))

def H2 : Prop := ∀ n : ℕ, 750 < n → ¬ 5 ∣ 4 * n + 1 → ∃ i j m : ℕ, n = 5 ^ i + 5 ^ j + m ∧
    ∀ q ∈ (4 * m + 1).primeFactors, q % 4 = 3 → Even (padicValNat q (4 * m + 1))

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 601 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a303393_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 750
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a303393_R1_H2_R1_H2_R1_H2_R1_H2_R1
