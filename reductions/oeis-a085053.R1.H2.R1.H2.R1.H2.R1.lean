import OMAReductions.R_oeis_a085053_R1_H2_R1_H2_R1
import Mathlib

/-
Every n with 1650 < n <= 1670 has 1 <= k <= n with n*k + 1 prime.
The leftover is every n > 1670.
-/

namespace OMA.R_oeis_a085053_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1651 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1651 ∧ Nat.Prime (1651 * k + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1652 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1652 ∧ Nat.Prime (1652 * k + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1653 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1653 ∧ Nat.Prime (1653 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1654 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1654 ∧ Nat.Prime (1654 * k + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1655 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1655 ∧ Nat.Prime (1655 * k + 1) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1656 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1656 ∧ Nat.Prime (1656 * k + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1657 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1657 ∧ Nat.Prime (1657 * k + 1) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1658 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1658 ∧ Nat.Prime (1658 * k + 1) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1659 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1659 ∧ Nat.Prime (1659 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1660 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1660 ∧ Nat.Prime (1660 * k + 1) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1661 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1661 ∧ Nat.Prime (1661 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1662 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1662 ∧ Nat.Prime (1662 * k + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1663 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1663 ∧ Nat.Prime (1663 * k + 1) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1664 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1664 ∧ Nat.Prime (1664 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1665 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1665 ∧ Nat.Prime (1665 * k + 1) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1666 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1666 ∧ Nat.Prime (1666 * k + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1667 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1667 ∧ Nat.Prime (1667 * k + 1) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1668 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1668 ∧ Nat.Prime (1668 * k + 1) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1669 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1669 ∧ Nat.Prime (1669 * k + 1) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1670 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1670 ∧ Nat.Prime (1670 * k + 1) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩

private theorem exists_of_range (n : ℕ) (hn : 1650 < n) (hN : n ≤ 1670) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.Prime (n * k + 1) := by
  have h0 : 1651 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
  · exact exists_1651
  · exact exists_1652
  · exact exists_1653
  · exact exists_1654
  · exact exists_1655
  · exact exists_1656
  · exact exists_1657
  · exact exists_1658
  · exact exists_1659
  · exact exists_1660
  · exact exists_1661
  · exact exists_1662
  · exact exists_1663
  · exact exists_1664
  · exact exists_1665
  · exact exists_1666
  · exact exists_1667
  · exact exists_1668
  · exact exists_1669
  · exact exists_1670

def H1 : Prop :=
  ∀ n : ℕ, 1650 < n → n ≤ 1670 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.Prime (n * k + 1)

def H2 : Prop :=
  ∀ n : ℕ, 1670 < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.Prime (n * k + 1)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a085053_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hgt
  by_cases hle : n ≤ 1670
  · exact h1 n hgt hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a085053_R1_H2_R1_H2_R1_H2_R1
