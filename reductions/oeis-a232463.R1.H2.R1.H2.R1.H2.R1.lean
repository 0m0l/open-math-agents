import OMAReductions.R_oeis_a232463_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a232463.R1.H2.R1.H2.R1 at n = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a232463_R1_H2_R1_H2_R1_H2_R1

private theorem exists_601 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 601 ∧ q ≤ 601 ∧
      601 + Nat.primeCounting q = p + q :=
  ⟨599, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_602 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 602 ∧ q ≤ 602 ∧
      602 + Nat.primeCounting q = p + q :=
  ⟨601, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_603 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 603 ∧ q ≤ 603 ∧
      603 + Nat.primeCounting q = p + q :=
  ⟨601, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_604 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 604 ∧ q ≤ 604 ∧
      604 + Nat.primeCounting q = p + q :=
  ⟨601, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_605 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 605 ∧ q ≤ 605 ∧
      605 + Nat.primeCounting q = p + q :=
  ⟨599, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_606 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 606 ∧ q ≤ 606 ∧
      606 + Nat.primeCounting q = p + q :=
  ⟨599, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_607 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 607 ∧ q ≤ 607 ∧
      607 + Nat.primeCounting q = p + q :=
  ⟨601, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_608 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 608 ∧ q ≤ 608 ∧
      608 + Nat.primeCounting q = p + q :=
  ⟨607, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_609 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 609 ∧ q ≤ 609 ∧
      609 + Nat.primeCounting q = p + q :=
  ⟨607, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_610 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 610 ∧ q ≤ 610 ∧
      610 + Nat.primeCounting q = p + q :=
  ⟨607, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_611 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 611 ∧ q ≤ 611 ∧
      611 + Nat.primeCounting q = p + q :=
  ⟨601, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_612 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 612 ∧ q ≤ 612 ∧
      612 + Nat.primeCounting q = p + q :=
  ⟨601, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_613 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 613 ∧ q ≤ 613 ∧
      613 + Nat.primeCounting q = p + q :=
  ⟨607, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_614 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 614 ∧ q ≤ 614 ∧
      614 + Nat.primeCounting q = p + q :=
  ⟨613, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_615 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 615 ∧ q ≤ 615 ∧
      615 + Nat.primeCounting q = p + q :=
  ⟨613, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_616 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 616 ∧ q ≤ 616 ∧
      616 + Nat.primeCounting q = p + q :=
  ⟨613, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_617 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 617 ∧ q ≤ 617 ∧
      617 + Nat.primeCounting q = p + q :=
  ⟨607, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_618 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 618 ∧ q ≤ 618 ∧
      618 + Nat.primeCounting q = p + q :=
  ⟨617, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_619 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 619 ∧ q ≤ 619 ∧
      619 + Nat.primeCounting q = p + q :=
  ⟨617, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_620 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 620 ∧ q ≤ 620 ∧
      620 + Nat.primeCounting q = p + q :=
  ⟨619, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_621 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 621 ∧ q ≤ 621 ∧
      621 + Nat.primeCounting q = p + q :=
  ⟨619, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_622 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 622 ∧ q ≤ 622 ∧
      622 + Nat.primeCounting q = p + q :=
  ⟨619, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_623 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 623 ∧ q ≤ 623 ∧
      623 + Nat.primeCounting q = p + q :=
  ⟨617, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_624 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 624 ∧ q ≤ 624 ∧
      624 + Nat.primeCounting q = p + q :=
  ⟨617, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_625 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 625 ∧ q ≤ 625 ∧
      625 + Nat.primeCounting q = p + q :=
  ⟨619, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_626 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 626 ∧ q ≤ 626 ∧
      626 + Nat.primeCounting q = p + q :=
  ⟨619, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_627 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 627 ∧ q ≤ 627 ∧
      627 + Nat.primeCounting q = p + q :=
  ⟨617, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_628 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 628 ∧ q ≤ 628 ∧
      628 + Nat.primeCounting q = p + q :=
  ⟨617, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_629 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 629 ∧ q ≤ 629 ∧
      629 + Nat.primeCounting q = p + q :=
  ⟨619, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_630 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 630 ∧ q ≤ 630 ∧
      630 + Nat.primeCounting q = p + q :=
  ⟨619, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_631 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 631 ∧ q ≤ 631 ∧
      631 + Nat.primeCounting q = p + q :=
  ⟨617, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_632 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 632 ∧ q ≤ 632 ∧
      632 + Nat.primeCounting q = p + q :=
  ⟨631, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_633 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 633 ∧ q ≤ 633 ∧
      633 + Nat.primeCounting q = p + q :=
  ⟨631, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_634 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 634 ∧ q ≤ 634 ∧
      634 + Nat.primeCounting q = p + q :=
  ⟨631, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_635 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 635 ∧ q ≤ 635 ∧
      635 + Nat.primeCounting q = p + q :=
  ⟨607, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 41 = 13 by decide +kernel]⟩
private theorem exists_636 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 636 ∧ q ≤ 636 ∧
      636 + Nat.primeCounting q = p + q :=
  ⟨617, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 29 = 10 by decide +kernel]⟩
private theorem exists_637 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 637 ∧ q ≤ 637 ∧
      637 + Nat.primeCounting q = p + q :=
  ⟨631, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_638 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 638 ∧ q ≤ 638 ∧
      638 + Nat.primeCounting q = p + q :=
  ⟨631, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_639 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 639 ∧ q ≤ 639 ∧
      639 + Nat.primeCounting q = p + q :=
  ⟨619, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 31 = 11 by decide +kernel]⟩
private theorem exists_640 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 640 ∧ q ≤ 640 ∧
      640 + Nat.primeCounting q = p + q :=
  ⟨557, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 113 = 30 by decide +kernel]⟩
private theorem exists_641 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 641 ∧ q ≤ 641 ∧
      641 + Nat.primeCounting q = p + q :=
  ⟨631, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_642 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 642 ∧ q ≤ 642 ∧
      642 + Nat.primeCounting q = p + q :=
  ⟨641, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_643 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 643 ∧ q ≤ 643 ∧
      643 + Nat.primeCounting q = p + q :=
  ⟨641, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_644 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 644 ∧ q ≤ 644 ∧
      644 + Nat.primeCounting q = p + q :=
  ⟨643, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_645 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 645 ∧ q ≤ 645 ∧
      645 + Nat.primeCounting q = p + q :=
  ⟨643, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_646 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 646 ∧ q ≤ 646 ∧
      646 + Nat.primeCounting q = p + q :=
  ⟨643, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_647 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 647 ∧ q ≤ 647 ∧
      647 + Nat.primeCounting q = p + q :=
  ⟨641, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_648 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 648 ∧ q ≤ 648 ∧
      648 + Nat.primeCounting q = p + q :=
  ⟨647, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_649 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 649 ∧ q ≤ 649 ∧
      649 + Nat.primeCounting q = p + q :=
  ⟨647, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_650 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 650 ∧ q ≤ 650 ∧
      650 + Nat.primeCounting q = p + q :=
  ⟨647, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_651 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 651 ∧ q ≤ 651 ∧
      651 + Nat.primeCounting q = p + q :=
  ⟨641, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_652 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 652 ∧ q ≤ 652 ∧
      652 + Nat.primeCounting q = p + q :=
  ⟨641, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_653 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 653 ∧ q ≤ 653 ∧
      653 + Nat.primeCounting q = p + q :=
  ⟨647, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_654 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 654 ∧ q ≤ 654 ∧
      654 + Nat.primeCounting q = p + q :=
  ⟨653, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_655 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 655 ∧ q ≤ 655 ∧
      655 + Nat.primeCounting q = p + q :=
  ⟨653, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_656 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 656 ∧ q ≤ 656 ∧
      656 + Nat.primeCounting q = p + q :=
  ⟨653, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_657 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 657 ∧ q ≤ 657 ∧
      657 + Nat.primeCounting q = p + q :=
  ⟨647, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_658 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 658 ∧ q ≤ 658 ∧
      658 + Nat.primeCounting q = p + q :=
  ⟨647, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_659 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 659 ∧ q ≤ 659 ∧
      659 + Nat.primeCounting q = p + q :=
  ⟨653, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_660 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 660 ∧ q ≤ 660 ∧
      660 + Nat.primeCounting q = p + q :=
  ⟨659, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_661 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 661 ∧ q ≤ 661 ∧
      661 + Nat.primeCounting q = p + q :=
  ⟨659, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_662 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 662 ∧ q ≤ 662 ∧
      662 + Nat.primeCounting q = p + q :=
  ⟨661, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_663 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 663 ∧ q ≤ 663 ∧
      663 + Nat.primeCounting q = p + q :=
  ⟨661, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_664 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 664 ∧ q ≤ 664 ∧
      664 + Nat.primeCounting q = p + q :=
  ⟨661, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_665 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 665 ∧ q ≤ 665 ∧
      665 + Nat.primeCounting q = p + q :=
  ⟨659, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_666 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 666 ∧ q ≤ 666 ∧
      666 + Nat.primeCounting q = p + q :=
  ⟨659, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_667 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 667 ∧ q ≤ 667 ∧
      667 + Nat.primeCounting q = p + q :=
  ⟨661, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_668 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 668 ∧ q ≤ 668 ∧
      668 + Nat.primeCounting q = p + q :=
  ⟨661, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_669 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 669 ∧ q ≤ 669 ∧
      669 + Nat.primeCounting q = p + q :=
  ⟨659, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_670 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 670 ∧ q ≤ 670 ∧
      670 + Nat.primeCounting q = p + q :=
  ⟨659, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_671 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 671 ∧ q ≤ 671 ∧
      671 + Nat.primeCounting q = p + q :=
  ⟨661, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_672 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 672 ∧ q ≤ 672 ∧
      672 + Nat.primeCounting q = p + q :=
  ⟨661, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_673 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 673 ∧ q ≤ 673 ∧
      673 + Nat.primeCounting q = p + q :=
  ⟨659, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_674 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 674 ∧ q ≤ 674 ∧
      674 + Nat.primeCounting q = p + q :=
  ⟨673, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_675 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 675 ∧ q ≤ 675 ∧
      675 + Nat.primeCounting q = p + q :=
  ⟨673, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_676 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 676 ∧ q ≤ 676 ∧
      676 + Nat.primeCounting q = p + q :=
  ⟨673, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_677 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 677 ∧ q ≤ 677 ∧
      677 + Nat.primeCounting q = p + q :=
  ⟨617, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 83 = 23 by decide +kernel]⟩
private theorem exists_678 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 678 ∧ q ≤ 678 ∧
      678 + Nat.primeCounting q = p + q :=
  ⟨677, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_679 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 679 ∧ q ≤ 679 ∧
      679 + Nat.primeCounting q = p + q :=
  ⟨677, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_680 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 680 ∧ q ≤ 680 ∧
      680 + Nat.primeCounting q = p + q :=
  ⟨677, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_681 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 681 ∧ q ≤ 681 ∧
      681 + Nat.primeCounting q = p + q :=
  ⟨661, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 31 = 11 by decide +kernel]⟩
private theorem exists_682 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 682 ∧ q ≤ 682 ∧
      682 + Nat.primeCounting q = p + q :=
  ⟨653, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 43 = 14 by decide +kernel]⟩
private theorem exists_683 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 683 ∧ q ≤ 683 ∧
      683 + Nat.primeCounting q = p + q :=
  ⟨677, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_684 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 684 ∧ q ≤ 684 ∧
      684 + Nat.primeCounting q = p + q :=
  ⟨683, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_685 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 685 ∧ q ≤ 685 ∧
      685 + Nat.primeCounting q = p + q :=
  ⟨683, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_686 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 686 ∧ q ≤ 686 ∧
      686 + Nat.primeCounting q = p + q :=
  ⟨683, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_687 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 687 ∧ q ≤ 687 ∧
      687 + Nat.primeCounting q = p + q :=
  ⟨677, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_688 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 688 ∧ q ≤ 688 ∧
      688 + Nat.primeCounting q = p + q :=
  ⟨677, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_689 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 689 ∧ q ≤ 689 ∧
      689 + Nat.primeCounting q = p + q :=
  ⟨683, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_690 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 690 ∧ q ≤ 690 ∧
      690 + Nat.primeCounting q = p + q :=
  ⟨683, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_691 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 691 ∧ q ≤ 691 ∧
      691 + Nat.primeCounting q = p + q :=
  ⟨677, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_692 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 692 ∧ q ≤ 692 ∧
      692 + Nat.primeCounting q = p + q :=
  ⟨691, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_693 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 693 ∧ q ≤ 693 ∧
      693 + Nat.primeCounting q = p + q :=
  ⟨691, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_694 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 694 ∧ q ≤ 694 ∧
      694 + Nat.primeCounting q = p + q :=
  ⟨691, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_695 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 695 ∧ q ≤ 695 ∧
      695 + Nat.primeCounting q = p + q :=
  ⟨653, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 59 = 17 by decide +kernel]⟩
private theorem exists_696 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 696 ∧ q ≤ 696 ∧
      696 + Nat.primeCounting q = p + q :=
  ⟨677, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 29 = 10 by decide +kernel]⟩
private theorem exists_697 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 697 ∧ q ≤ 697 ∧
      697 + Nat.primeCounting q = p + q :=
  ⟨691, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_698 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 698 ∧ q ≤ 698 ∧
      698 + Nat.primeCounting q = p + q :=
  ⟨691, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_699 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 699 ∧ q ≤ 699 ∧
      699 + Nat.primeCounting q = p + q :=
  ⟨647, 73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 73 = 21 by decide +kernel]⟩
private theorem exists_700 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 700 ∧ q ≤ 700 ∧
      700 + Nat.primeCounting q = p + q :=
  ⟨643, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 79 = 22 by decide +kernel]⟩
private theorem exists_701 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 701 ∧ q ≤ 701 ∧
      701 + Nat.primeCounting q = p + q :=
  ⟨691, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_702 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 702 ∧ q ≤ 702 ∧
      702 + Nat.primeCounting q = p + q :=
  ⟨701, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_703 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 703 ∧ q ≤ 703 ∧
      703 + Nat.primeCounting q = p + q :=
  ⟨701, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_704 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 704 ∧ q ≤ 704 ∧
      704 + Nat.primeCounting q = p + q :=
  ⟨701, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_705 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 705 ∧ q ≤ 705 ∧
      705 + Nat.primeCounting q = p + q :=
  ⟨691, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_706 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 706 ∧ q ≤ 706 ∧
      706 + Nat.primeCounting q = p + q :=
  ⟨677, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 43 = 14 by decide +kernel]⟩
private theorem exists_707 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 707 ∧ q ≤ 707 ∧
      707 + Nat.primeCounting q = p + q :=
  ⟨701, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_708 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 708 ∧ q ≤ 708 ∧
      708 + Nat.primeCounting q = p + q :=
  ⟨701, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_709 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 709 ∧ q ≤ 709 ∧
      709 + Nat.primeCounting q = p + q :=
  ⟨677, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 47 = 15 by decide +kernel]⟩
private theorem exists_710 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 710 ∧ q ≤ 710 ∧
      710 + Nat.primeCounting q = p + q :=
  ⟨709, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_711 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 711 ∧ q ≤ 711 ∧
      711 + Nat.primeCounting q = p + q :=
  ⟨709, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_712 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 712 ∧ q ≤ 712 ∧
      712 + Nat.primeCounting q = p + q :=
  ⟨709, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_713 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 713 ∧ q ≤ 713 ∧
      713 + Nat.primeCounting q = p + q :=
  ⟨661, 73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 73 = 21 by decide +kernel]⟩
private theorem exists_714 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 714 ∧ q ≤ 714 ∧
      714 + Nat.primeCounting q = p + q :=
  ⟨677, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 53 = 16 by decide +kernel]⟩
private theorem exists_715 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 715 ∧ q ≤ 715 ∧
      715 + Nat.primeCounting q = p + q :=
  ⟨709, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_716 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 716 ∧ q ≤ 716 ∧
      716 + Nat.primeCounting q = p + q :=
  ⟨709, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_717 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 717 ∧ q ≤ 717 ∧
      717 + Nat.primeCounting q = p + q :=
  ⟨641, 103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 103 = 27 by decide +kernel]⟩
private theorem exists_718 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 718 ∧ q ≤ 718 ∧
      718 + Nat.primeCounting q = p + q :=
  ⟨661, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 79 = 22 by decide +kernel]⟩
private theorem exists_719 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 719 ∧ q ≤ 719 ∧
      719 + Nat.primeCounting q = p + q :=
  ⟨709, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_720 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 720 ∧ q ≤ 720 ∧
      720 + Nat.primeCounting q = p + q :=
  ⟨719, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_721 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 721 ∧ q ≤ 721 ∧
      721 + Nat.primeCounting q = p + q :=
  ⟨719, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_722 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 722 ∧ q ≤ 722 ∧
      722 + Nat.primeCounting q = p + q :=
  ⟨719, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_723 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 723 ∧ q ≤ 723 ∧
      723 + Nat.primeCounting q = p + q :=
  ⟨709, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_724 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 724 ∧ q ≤ 724 ∧
      724 + Nat.primeCounting q = p + q :=
  ⟨673, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 71 = 20 by decide +kernel]⟩
private theorem exists_725 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 725 ∧ q ≤ 725 ∧
      725 + Nat.primeCounting q = p + q :=
  ⟨719, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_726 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 726 ∧ q ≤ 726 ∧
      726 + Nat.primeCounting q = p + q :=
  ⟨719, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_727 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 727 ∧ q ≤ 727 ∧
      727 + Nat.primeCounting q = p + q :=
  ⟨647, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 109 = 29 by decide +kernel]⟩
private theorem exists_728 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 728 ∧ q ≤ 728 ∧
      728 + Nat.primeCounting q = p + q :=
  ⟨727, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_729 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 729 ∧ q ≤ 729 ∧
      729 + Nat.primeCounting q = p + q :=
  ⟨727, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_730 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 730 ∧ q ≤ 730 ∧
      730 + Nat.primeCounting q = p + q :=
  ⟨727, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_731 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 731 ∧ q ≤ 731 ∧
      731 + Nat.primeCounting q = p + q :=
  ⟨683, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 67 = 19 by decide +kernel]⟩
private theorem exists_732 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 732 ∧ q ≤ 732 ∧
      732 + Nat.primeCounting q = p + q :=
  ⟨653, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 107 = 28 by decide +kernel]⟩
private theorem exists_733 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 733 ∧ q ≤ 733 ∧
      733 + Nat.primeCounting q = p + q :=
  ⟨727, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_734 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 734 ∧ q ≤ 734 ∧
      734 + Nat.primeCounting q = p + q :=
  ⟨733, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_735 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 735 ∧ q ≤ 735 ∧
      735 + Nat.primeCounting q = p + q :=
  ⟨733, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_736 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 736 ∧ q ≤ 736 ∧
      736 + Nat.primeCounting q = p + q :=
  ⟨733, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_737 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 737 ∧ q ≤ 737 ∧
      737 + Nat.primeCounting q = p + q :=
  ⟨727, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_738 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 738 ∧ q ≤ 738 ∧
      738 + Nat.primeCounting q = p + q :=
  ⟨727, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_739 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 739 ∧ q ≤ 739 ∧
      739 + Nat.primeCounting q = p + q :=
  ⟨733, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_740 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 740 ∧ q ≤ 740 ∧
      740 + Nat.primeCounting q = p + q :=
  ⟨739, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_741 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 741 ∧ q ≤ 741 ∧
      741 + Nat.primeCounting q = p + q :=
  ⟨739, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_742 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 742 ∧ q ≤ 742 ∧
      742 + Nat.primeCounting q = p + q :=
  ⟨739, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_743 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 743 ∧ q ≤ 743 ∧
      743 + Nat.primeCounting q = p + q :=
  ⟨733, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_744 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 744 ∧ q ≤ 744 ∧
      744 + Nat.primeCounting q = p + q :=
  ⟨743, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_745 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 745 ∧ q ≤ 745 ∧
      745 + Nat.primeCounting q = p + q :=
  ⟨743, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_746 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 746 ∧ q ≤ 746 ∧
      746 + Nat.primeCounting q = p + q :=
  ⟨743, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_747 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 747 ∧ q ≤ 747 ∧
      747 + Nat.primeCounting q = p + q :=
  ⟨733, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_748 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 748 ∧ q ≤ 748 ∧
      748 + Nat.primeCounting q = p + q :=
  ⟨719, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 43 = 14 by decide +kernel]⟩
private theorem exists_749 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 749 ∧ q ≤ 749 ∧
      749 + Nat.primeCounting q = p + q :=
  ⟨743, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_750 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 750 ∧ q ≤ 750 ∧
      750 + Nat.primeCounting q = p + q :=
  ⟨743, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩

private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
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
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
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
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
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
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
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
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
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
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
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

private theorem of_range (n : ℕ) (hlo : 601 ≤ n) (hN : n ≤ 750) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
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

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 750 → 3 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q

def H2 : Prop := ∀ n : ℕ, 750 < n → 3 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 601 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a232463_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 750
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a232463_R1_H2_R1_H2_R1_H2_R1
