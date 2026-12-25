import OMAReductions.R_oeis_a303934_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a303934.R1.H2.R1.H2.R1 at n = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a303934_R1_H2_R1_H2_R1_H2_R1

private theorem exists_601 (_h1 : 1 < 601) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 601 = p + 2 ^ k + 5 ^ m :=
  ⟨1181, 4, 1, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 1 = 21 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 7).squarefree⟩), by norm_num⟩
private theorem exists_602 (_h1 : 1 < 602) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 602 = p + 2 ^ k + 5 ^ m :=
  ⟨1201, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_603 (_h1 : 1 < 603) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 603 = p + 2 ^ k + 5 ^ m :=
  ⟨1201, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_604 (_h1 : 1 < 604) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 604 = p + 2 ^ k + 5 ^ m :=
  ⟨1201, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_605 (_h1 : 1 < 605) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 605 = p + 2 ^ k + 5 ^ m :=
  ⟨1193, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_606 (_h1 : 1 < 606) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 606 = p + 2 ^ k + 5 ^ m :=
  ⟨1171, 4, 2, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 2 = 41 by norm_num]; exact (by norm_num : Nat.Prime 41).squarefree), by norm_num⟩
private theorem exists_607 (_h1 : 1 < 607) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 607 = p + 2 ^ k + 5 ^ m :=
  ⟨1181, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_608 (_h1 : 1 < 608) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 608 = p + 2 ^ k + 5 ^ m :=
  ⟨1213, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_609 (_h1 : 1 < 609) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 609 = p + 2 ^ k + 5 ^ m :=
  ⟨1213, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_610 (_h1 : 1 < 610) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 610 = p + 2 ^ k + 5 ^ m :=
  ⟨1217, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_611 (_h1 : 1 < 611) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 611 = p + 2 ^ k + 5 ^ m :=
  ⟨1217, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_612 (_h1 : 1 < 612) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 612 = p + 2 ^ k + 5 ^ m :=
  ⟨967, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_613 (_h1 : 1 < 613) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 613 = p + 2 ^ k + 5 ^ m :=
  ⟨1223, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_614 (_h1 : 1 < 614) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 614 = p + 2 ^ k + 5 ^ m :=
  ⟨1223, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_615 (_h1 : 1 < 615) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 615 = p + 2 ^ k + 5 ^ m :=
  ⟨1213, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_616 (_h1 : 1 < 616) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 616 = p + 2 ^ k + 5 ^ m :=
  ⟨1229, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_617 (_h1 : 1 < 617) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 617 = p + 2 ^ k + 5 ^ m :=
  ⟨1231, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_618 (_h1 : 1 < 618) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 618 = p + 2 ^ k + 5 ^ m :=
  ⟨1231, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_619 (_h1 : 1 < 619) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 619 = p + 2 ^ k + 5 ^ m :=
  ⟨1109, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_620 (_h1 : 1 < 620) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 620 = p + 2 ^ k + 5 ^ m :=
  ⟨1237, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_621 (_h1 : 1 < 621) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 621 = p + 2 ^ k + 5 ^ m :=
  ⟨1237, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_622 (_h1 : 1 < 622) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 622 = p + 2 ^ k + 5 ^ m :=
  ⟨1237, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_623 (_h1 : 1 < 623) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 623 = p + 2 ^ k + 5 ^ m :=
  ⟨1229, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_624 (_h1 : 1 < 624) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 624 = p + 2 ^ k + 5 ^ m :=
  ⟨1231, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_625 (_h1 : 1 < 625) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 625 = p + 2 ^ k + 5 ^ m :=
  ⟨1217, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_626 (_h1 : 1 < 626) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 626 = p + 2 ^ k + 5 ^ m :=
  ⟨1249, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_627 (_h1 : 1 < 627) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 627 = p + 2 ^ k + 5 ^ m :=
  ⟨1249, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_628 (_h1 : 1 < 628) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 628 = p + 2 ^ k + 5 ^ m :=
  ⟨1223, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_629 (_h1 : 1 < 629) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 629 = p + 2 ^ k + 5 ^ m :=
  ⟨1193, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_630 (_h1 : 1 < 630) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 630 = p + 2 ^ k + 5 ^ m :=
  ⟨1223, 5, 1, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 1 = 37 by norm_num]; exact (by norm_num : Nat.Prime 37).squarefree), by norm_num⟩
private theorem exists_631 (_h1 : 1 < 631) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 631 = p + 2 ^ k + 5 ^ m :=
  ⟨1259, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_632 (_h1 : 1 < 632) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 632 = p + 2 ^ k + 5 ^ m :=
  ⟨1259, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_633 (_h1 : 1 < 633) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 633 = p + 2 ^ k + 5 ^ m :=
  ⟨1249, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_634 (_h1 : 1 < 634) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 634 = p + 2 ^ k + 5 ^ m :=
  ⟨1231, 5, 1, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 1 = 37 by norm_num]; exact (by norm_num : Nat.Prime 37).squarefree), by norm_num⟩
private theorem exists_635 (_h1 : 1 < 635) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 635 = p + 2 ^ k + 5 ^ m :=
  ⟨1237, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_636 (_h1 : 1 < 636) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 636 = p + 2 ^ k + 5 ^ m :=
  ⟨1259, 3, 1, by norm_num, (by rw [show (2 : ℕ) ^ 3 + 5 ^ 1 = 13 by norm_num]; exact (by norm_num : Nat.Prime 13).squarefree), by norm_num⟩
private theorem exists_637 (_h1 : 1 < 637) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 637 = p + 2 ^ k + 5 ^ m :=
  ⟨1237, 5, 1, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 1 = 37 by norm_num]; exact (by norm_num : Nat.Prime 37).squarefree), by norm_num⟩
private theorem exists_638 (_h1 : 1 < 638) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 638 = p + 2 ^ k + 5 ^ m :=
  ⟨1259, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_639 (_h1 : 1 < 639) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 639 = p + 2 ^ k + 5 ^ m :=
  ⟨1213, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_640 (_h1 : 1 < 640) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 640 = p + 2 ^ k + 5 ^ m :=
  ⟨1277, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_641 (_h1 : 1 < 641) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 641 = p + 2 ^ k + 5 ^ m :=
  ⟨1279, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_642 (_h1 : 1 < 642) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 642 = p + 2 ^ k + 5 ^ m :=
  ⟨1279, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_643 (_h1 : 1 < 643) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 643 = p + 2 ^ k + 5 ^ m :=
  ⟨1283, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_644 (_h1 : 1 < 644) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 644 = p + 2 ^ k + 5 ^ m :=
  ⟨1283, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_645 (_h1 : 1 < 645) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 645 = p + 2 ^ k + 5 ^ m :=
  ⟨1033, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_646 (_h1 : 1 < 646) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 646 = p + 2 ^ k + 5 ^ m :=
  ⟨1289, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_647 (_h1 : 1 < 647) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 647 = p + 2 ^ k + 5 ^ m :=
  ⟨1291, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_648 (_h1 : 1 < 648) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 648 = p + 2 ^ k + 5 ^ m :=
  ⟨1291, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_649 (_h1 : 1 < 649) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 649 = p + 2 ^ k + 5 ^ m :=
  ⟨1291, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_650 (_h1 : 1 < 650) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 650 = p + 2 ^ k + 5 ^ m :=
  ⟨1297, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_651 (_h1 : 1 < 651) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 651 = p + 2 ^ k + 5 ^ m :=
  ⟨1297, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_652 (_h1 : 1 < 652) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 652 = p + 2 ^ k + 5 ^ m :=
  ⟨1301, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_653 (_h1 : 1 < 653) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 653 = p + 2 ^ k + 5 ^ m :=
  ⟨1303, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_654 (_h1 : 1 < 654) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 654 = p + 2 ^ k + 5 ^ m :=
  ⟨1303, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_655 (_h1 : 1 < 655) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 655 = p + 2 ^ k + 5 ^ m :=
  ⟨1307, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_656 (_h1 : 1 < 656) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 656 = p + 2 ^ k + 5 ^ m :=
  ⟨1307, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_657 (_h1 : 1 < 657) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 657 = p + 2 ^ k + 5 ^ m :=
  ⟨1297, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_658 (_h1 : 1 < 658) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 658 = p + 2 ^ k + 5 ^ m :=
  ⟨1283, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_659 (_h1 : 1 < 659) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 659 = p + 2 ^ k + 5 ^ m :=
  ⟨1301, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_660 (_h1 : 1 < 660) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 660 = p + 2 ^ k + 5 ^ m :=
  ⟨1303, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_661 (_h1 : 1 < 661) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 661 = p + 2 ^ k + 5 ^ m :=
  ⟨1319, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_662 (_h1 : 1 < 662) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 662 = p + 2 ^ k + 5 ^ m :=
  ⟨1321, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_663 (_h1 : 1 < 663) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 663 = p + 2 ^ k + 5 ^ m :=
  ⟨1321, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_664 (_h1 : 1 < 664) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 664 = p + 2 ^ k + 5 ^ m :=
  ⟨1321, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_665 (_h1 : 1 < 665) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 665 = p + 2 ^ k + 5 ^ m :=
  ⟨1327, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_666 (_h1 : 1 < 666) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 666 = p + 2 ^ k + 5 ^ m :=
  ⟨1327, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_667 (_h1 : 1 < 667) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 667 = p + 2 ^ k + 5 ^ m :=
  ⟨1301, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_668 (_h1 : 1 < 668) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 668 = p + 2 ^ k + 5 ^ m :=
  ⟨1319, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_669 (_h1 : 1 < 669) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 669 = p + 2 ^ k + 5 ^ m :=
  ⟨1321, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_670 (_h1 : 1 < 670) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 670 = p + 2 ^ k + 5 ^ m :=
  ⟨1307, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_671 (_h1 : 1 < 671) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 671 = p + 2 ^ k + 5 ^ m :=
  ⟨1277, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_672 (_h1 : 1 < 672) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 672 = p + 2 ^ k + 5 ^ m :=
  ⟨1327, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_673 (_h1 : 1 < 673) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 673 = p + 2 ^ k + 5 ^ m :=
  ⟨1217, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_674 (_h1 : 1 < 674) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 674 = p + 2 ^ k + 5 ^ m :=
  ⟨1283, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_675 (_h1 : 1 < 675) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 675 = p + 2 ^ k + 5 ^ m :=
  ⟨1093, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_676 (_h1 : 1 < 676) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 676 = p + 2 ^ k + 5 ^ m :=
  ⟨1319, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_677 (_h1 : 1 < 677) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 677 = p + 2 ^ k + 5 ^ m :=
  ⟨1321, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_678 (_h1 : 1 < 678) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 678 = p + 2 ^ k + 5 ^ m :=
  ⟨1291, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_679 (_h1 : 1 < 679) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 679 = p + 2 ^ k + 5 ^ m :=
  ⟨1229, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_680 (_h1 : 1 < 680) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 680 = p + 2 ^ k + 5 ^ m :=
  ⟨1327, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_681 (_h1 : 1 < 681) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 681 = p + 2 ^ k + 5 ^ m :=
  ⟨1297, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_682 (_h1 : 1 < 682) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 682 = p + 2 ^ k + 5 ^ m :=
  ⟨1361, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_683 (_h1 : 1 < 683) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 683 = p + 2 ^ k + 5 ^ m :=
  ⟨1361, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_684 (_h1 : 1 < 684) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 684 = p + 2 ^ k + 5 ^ m :=
  ⟨1303, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_685 (_h1 : 1 < 685) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 685 = p + 2 ^ k + 5 ^ m :=
  ⟨1367, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_686 (_h1 : 1 < 686) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 686 = p + 2 ^ k + 5 ^ m :=
  ⟨1367, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_687 (_h1 : 1 < 687) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 687 = p + 2 ^ k + 5 ^ m :=
  ⟨1117, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_688 (_h1 : 1 < 688) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 688 = p + 2 ^ k + 5 ^ m :=
  ⟨1373, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_689 (_h1 : 1 < 689) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 689 = p + 2 ^ k + 5 ^ m :=
  ⟨1373, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_690 (_h1 : 1 < 690) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 690 = p + 2 ^ k + 5 ^ m :=
  ⟨1123, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_691 (_h1 : 1 < 691) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 691 = p + 2 ^ k + 5 ^ m :=
  ⟨1361, 4, 1, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 1 = 21 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 7).squarefree⟩), by norm_num⟩
private theorem exists_692 (_h1 : 1 < 692) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 692 = p + 2 ^ k + 5 ^ m :=
  ⟨1381, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_693 (_h1 : 1 < 693) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 693 = p + 2 ^ k + 5 ^ m :=
  ⟨1381, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_694 (_h1 : 1 < 694) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 694 = p + 2 ^ k + 5 ^ m :=
  ⟨1259, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_695 (_h1 : 1 < 695) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 695 = p + 2 ^ k + 5 ^ m :=
  ⟨1373, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_696 (_h1 : 1 < 696) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 696 = p + 2 ^ k + 5 ^ m :=
  ⟨1327, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_697 (_h1 : 1 < 697) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 697 = p + 2 ^ k + 5 ^ m :=
  ⟨1361, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_698 (_h1 : 1 < 698) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 698 = p + 2 ^ k + 5 ^ m :=
  ⟨1327, 6, 1, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 1 = 69 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩), by norm_num⟩
private theorem exists_699 (_h1 : 1 < 699) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 699 = p + 2 ^ k + 5 ^ m :=
  ⟨1381, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_700 (_h1 : 1 < 700) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 700 = p + 2 ^ k + 5 ^ m :=
  ⟨1367, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_701 (_h1 : 1 < 701) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 701 = p + 2 ^ k + 5 ^ m :=
  ⟨1399, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_702 (_h1 : 1 < 702) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 702 = p + 2 ^ k + 5 ^ m :=
  ⟨1399, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_703 (_h1 : 1 < 703) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 703 = p + 2 ^ k + 5 ^ m :=
  ⟨1373, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_704 (_h1 : 1 < 704) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 704 = p + 2 ^ k + 5 ^ m :=
  ⟨1279, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_705 (_h1 : 1 < 705) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 705 = p + 2 ^ k + 5 ^ m :=
  ⟨1153, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_706 (_h1 : 1 < 706) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 706 = p + 2 ^ k + 5 ^ m :=
  ⟨1409, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_707 (_h1 : 1 < 707) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 707 = p + 2 ^ k + 5 ^ m :=
  ⟨1409, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_708 (_h1 : 1 < 708) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 708 = p + 2 ^ k + 5 ^ m :=
  ⟨1399, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_709 (_h1 : 1 < 709) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 709 = p + 2 ^ k + 5 ^ m :=
  ⟨1289, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_710 (_h1 : 1 < 710) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 710 = p + 2 ^ k + 5 ^ m :=
  ⟨1291, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_711 (_h1 : 1 < 711) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 711 = p + 2 ^ k + 5 ^ m :=
  ⟨1409, 3, 1, by norm_num, (by rw [show (2 : ℕ) ^ 3 + 5 ^ 1 = 13 by norm_num]; exact (by norm_num : Nat.Prime 13).squarefree), by norm_num⟩
private theorem exists_712 (_h1 : 1 < 712) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 712 = p + 2 ^ k + 5 ^ m :=
  ⟨1291, 7, 1, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 1 = 133 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩), by norm_num⟩
private theorem exists_713 (_h1 : 1 < 713) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 713 = p + 2 ^ k + 5 ^ m :=
  ⟨1423, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_714 (_h1 : 1 < 714) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 714 = p + 2 ^ k + 5 ^ m :=
  ⟨1423, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_715 (_h1 : 1 < 715) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 715 = p + 2 ^ k + 5 ^ m :=
  ⟨1427, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_716 (_h1 : 1 < 716) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 716 = p + 2 ^ k + 5 ^ m :=
  ⟨1429, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_717 (_h1 : 1 < 717) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 717 = p + 2 ^ k + 5 ^ m :=
  ⟨1429, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_718 (_h1 : 1 < 718) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 718 = p + 2 ^ k + 5 ^ m :=
  ⟨1433, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_719 (_h1 : 1 < 719) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 719 = p + 2 ^ k + 5 ^ m :=
  ⟨1433, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_720 (_h1 : 1 < 720) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 720 = p + 2 ^ k + 5 ^ m :=
  ⟨1423, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_721 (_h1 : 1 < 721) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 721 = p + 2 ^ k + 5 ^ m :=
  ⟨1439, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_722 (_h1 : 1 < 722) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 722 = p + 2 ^ k + 5 ^ m :=
  ⟨1439, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_723 (_h1 : 1 < 723) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 723 = p + 2 ^ k + 5 ^ m :=
  ⟨1429, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_724 (_h1 : 1 < 724) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 724 = p + 2 ^ k + 5 ^ m :=
  ⟨1319, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_725 (_h1 : 1 < 725) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 725 = p + 2 ^ k + 5 ^ m :=
  ⟨1447, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_726 (_h1 : 1 < 726) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 726 = p + 2 ^ k + 5 ^ m :=
  ⟨1447, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_727 (_h1 : 1 < 727) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 727 = p + 2 ^ k + 5 ^ m :=
  ⟨1451, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_728 (_h1 : 1 < 728) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 728 = p + 2 ^ k + 5 ^ m :=
  ⟨1453, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_729 (_h1 : 1 < 729) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 729 = p + 2 ^ k + 5 ^ m :=
  ⟨1453, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_730 (_h1 : 1 < 730) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 730 = p + 2 ^ k + 5 ^ m :=
  ⟨1427, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_731 (_h1 : 1 < 731) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 731 = p + 2 ^ k + 5 ^ m :=
  ⟨1459, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_732 (_h1 : 1 < 732) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 732 = p + 2 ^ k + 5 ^ m :=
  ⟨1459, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_733 (_h1 : 1 < 733) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 733 = p + 2 ^ k + 5 ^ m :=
  ⟨1433, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_734 (_h1 : 1 < 734) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 734 = p + 2 ^ k + 5 ^ m :=
  ⟨1451, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_735 (_h1 : 1 < 735) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 735 = p + 2 ^ k + 5 ^ m :=
  ⟨1453, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_736 (_h1 : 1 < 736) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 736 = p + 2 ^ k + 5 ^ m :=
  ⟨1439, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_737 (_h1 : 1 < 737) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 737 = p + 2 ^ k + 5 ^ m :=
  ⟨1471, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_738 (_h1 : 1 < 738) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 738 = p + 2 ^ k + 5 ^ m :=
  ⟨1471, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_739 (_h1 : 1 < 739) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 739 = p + 2 ^ k + 5 ^ m :=
  ⟨1471, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_740 (_h1 : 1 < 740) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 740 = p + 2 ^ k + 5 ^ m :=
  ⟨1447, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_741 (_h1 : 1 < 741) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 741 = p + 2 ^ k + 5 ^ m :=
  ⟨1453, 2, 2, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 2 = 29 by norm_num]; exact (by norm_num : Nat.Prime 29).squarefree), by norm_num⟩
private theorem exists_742 (_h1 : 1 < 742) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 742 = p + 2 ^ k + 5 ^ m :=
  ⟨1481, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_743 (_h1 : 1 < 743) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 743 = p + 2 ^ k + 5 ^ m :=
  ⟨1483, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_744 (_h1 : 1 < 744) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 744 = p + 2 ^ k + 5 ^ m :=
  ⟨1483, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_745 (_h1 : 1 < 745) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 745 = p + 2 ^ k + 5 ^ m :=
  ⟨1487, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_746 (_h1 : 1 < 746) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 746 = p + 2 ^ k + 5 ^ m :=
  ⟨1489, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_747 (_h1 : 1 < 747) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 747 = p + 2 ^ k + 5 ^ m :=
  ⟨1489, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_748 (_h1 : 1 < 748) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 748 = p + 2 ^ k + 5 ^ m :=
  ⟨1493, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_749 (_h1 : 1 < 749) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 749 = p + 2 ^ k + 5 ^ m :=
  ⟨1493, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_750 (_h1 : 1 < 750) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 750 = p + 2 ^ k + 5 ^ m :=
  ⟨1483, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩

private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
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
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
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
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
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
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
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
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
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
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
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

private theorem of_range (n : ℕ) (hlo : 601 ≤ n) (hN : n ≤ 750) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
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

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 750 → 1 < n → ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m

def H2 : Prop := ∀ n : ℕ, 750 < n → 1 < n → ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 601 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a303934_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 750
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a303934_R1_H2_R1_H2_R1_H2_R1
