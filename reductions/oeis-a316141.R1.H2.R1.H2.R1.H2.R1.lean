import OMAReductions.R_oeis_a316141_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a316141.R1.H2.R1.H2.R1 at n = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a316141_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a316141

private theorem exists_601 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 601 :=
  ⟨599, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_602 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 602 :=
  ⟨601, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_603 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 603 :=
  ⟨599, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_604 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 604 :=
  ⟨601, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_605 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 605 :=
  ⟨601, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_606 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 606 :=
  ⟨599, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_607 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 607 :=
  ⟨601, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_608 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 608 :=
  ⟨607, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_609 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 609 :=
  ⟨607, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_610 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 610 :=
  ⟨607, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_611 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 611 :=
  ⟨607, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_612 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 612 :=
  ⟨601, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_613 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 613 :=
  ⟨607, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_614 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 614 :=
  ⟨613, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_615 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 615 :=
  ⟨293, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_616 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 616 :=
  ⟨613, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_617 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 617 :=
  ⟨613, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_618 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 618 :=
  ⟨617, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_619 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 619 :=
  ⟨601, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_620 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 620 :=
  ⟨619, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_621 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 621 :=
  ⟨617, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_622 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 622 :=
  ⟨619, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_623 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 623 :=
  ⟨619, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_624 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 624 :=
  ⟨617, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_625 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 625 :=
  ⟨607, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_626 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 626 :=
  ⟨619, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_627 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 627 :=
  ⟨619, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_628 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 628 :=
  ⟨617, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_629 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 629 :=
  ⟨307, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_630 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 630 :=
  ⟨619, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_631 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 631 :=
  ⟨613, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_632 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 632 :=
  ⟨631, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_633 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 633 :=
  ⟨557, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_634 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 634 :=
  ⟨631, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_635 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 635 :=
  ⟨631, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_636 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 636 :=
  ⟨607, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_637 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 637 :=
  ⟨619, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_638 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 638 :=
  ⟨631, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_639 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 639 :=
  ⟨563, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_640 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 640 :=
  ⟨593, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_641 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 641 :=
  ⟨619, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_642 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 642 :=
  ⟨641, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_643 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 643 :=
  ⟨641, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_644 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 644 :=
  ⟨643, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_645 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 645 :=
  ⟨641, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_646 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 646 :=
  ⟨643, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_647 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 647 :=
  ⟨643, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_648 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 648 :=
  ⟨647, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_649 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 649 :=
  ⟨631, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_650 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 650 :=
  ⟨647, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_651 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 651 :=
  ⟨647, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_652 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 652 :=
  ⟨641, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_653 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 653 :=
  ⟨577, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_654 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 654 :=
  ⟨653, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_655 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 655 :=
  ⟨653, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_656 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 656 :=
  ⟨653, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_657 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 657 :=
  ⟨653, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_658 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 658 :=
  ⟨647, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_659 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 659 :=
  ⟨641, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_660 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 660 :=
  ⟨659, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_661 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 661 :=
  ⟨643, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_662 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 662 :=
  ⟨661, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_663 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 663 :=
  ⟨659, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_664 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 664 :=
  ⟨661, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_665 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 665 :=
  ⟨661, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_666 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 666 :=
  ⟨659, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_667 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 667 :=
  ⟨661, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_668 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 668 :=
  ⟨661, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_669 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 669 :=
  ⟨593, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_670 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 670 :=
  ⟨659, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_671 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 671 :=
  ⟨653, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_672 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 672 :=
  ⟨661, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_673 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 673 :=
  ⟨659, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_674 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 674 :=
  ⟨673, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_675 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 675 :=
  ⟨599, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_676 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 676 :=
  ⟨673, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_677 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 677 :=
  ⟨673, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_678 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 678 :=
  ⟨677, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_679 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 679 :=
  ⟨661, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_680 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 680 :=
  ⟨677, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_681 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 681 :=
  ⟨677, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_682 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 682 :=
  ⟨653, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_683 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 683 :=
  ⟨607, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_684 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 684 :=
  ⟨683, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_685 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 685 :=
  ⟨683, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_686 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 686 :=
  ⟨683, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_687 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 687 :=
  ⟨683, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_688 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 688 :=
  ⟨677, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_689 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 689 :=
  ⟨613, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_690 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 690 :=
  ⟨683, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_691 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 691 :=
  ⟨673, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_692 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 692 :=
  ⟨691, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_693 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 693 :=
  ⟨617, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_694 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 694 :=
  ⟨691, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_695 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 695 :=
  ⟨691, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_696 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 696 :=
  ⟨691, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_697 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 697 :=
  ⟨691, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_698 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 698 :=
  ⟨691, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_699 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 699 :=
  ⟨691, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_700 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 700 :=
  ⟨653, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_701 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 701 :=
  ⟨683, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_702 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 702 :=
  ⟨701, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_703 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 703 :=
  ⟨701, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_704 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 704 :=
  ⟨701, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_705 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 705 :=
  ⟨701, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_706 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 706 :=
  ⟨677, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_707 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 707 :=
  ⟨631, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_708 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 708 :=
  ⟨701, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_709 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 709 :=
  ⟨691, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_710 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 710 :=
  ⟨709, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_711 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 711 :=
  ⟨389, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_712 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 712 :=
  ⟨709, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_713 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 713 :=
  ⟨709, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_714 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 714 :=
  ⟨193, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_715 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 715 :=
  ⟨709, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_716 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 716 :=
  ⟨709, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_717 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 717 :=
  ⟨641, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_718 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 718 :=
  ⟨197, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_719 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 719 :=
  ⟨701, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_720 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 720 :=
  ⟨719, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_721 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 721 :=
  ⟨719, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_722 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 722 :=
  ⟨719, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_723 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 723 :=
  ⟨719, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_724 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 724 :=
  ⟨677, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_725 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 725 :=
  ⟨719, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_726 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 726 :=
  ⟨719, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_727 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 727 :=
  ⟨709, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_728 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 728 :=
  ⟨727, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_729 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 729 :=
  ⟨653, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_730 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 730 :=
  ⟨727, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_731 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 731 :=
  ⟨727, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_732 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 732 :=
  ⟨211, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_733 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 733 :=
  ⟨727, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_734 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 734 :=
  ⟨733, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_735 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 735 :=
  ⟨659, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_736 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 736 :=
  ⟨733, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_737 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 737 :=
  ⟨733, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_738 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 738 :=
  ⟨727, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_739 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 739 :=
  ⟨733, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_740 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 740 :=
  ⟨739, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_741 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 741 :=
  ⟨419, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_742 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 742 :=
  ⟨739, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_743 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 743 :=
  ⟨739, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_744 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 744 :=
  ⟨743, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_745 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 745 :=
  ⟨727, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_746 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 746 :=
  ⟨743, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_747 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 747 :=
  ⟨743, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_748 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 748 :=
  ⟨719, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_749 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 749 :=
  ⟨673, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_750 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 750 :=
  ⟨743, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩

private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 750 → ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n

def H2 : Prop := ∀ n : ℕ, 750 < n → ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 601 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a316141_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 750
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a316141_R1_H2_R1_H2_R1_H2_R1
