import OMAReductions.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-
Every n with 3650 < n <= 3670 has 1 <= k <= n with n*k + 1 prime.
The leftover is every n > 3670.
-/

namespace OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_3651 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3651 ∧ (3651 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3652 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3652 ∧ (3652 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3653 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3653 ∧ (3653 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3654 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3654 ∧ (3654 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3655 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3655 ∧ (3655 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3656 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3656 ∧ (3656 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3657 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3657 ∧ (3657 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3658 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3658 ∧ (3658 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3659 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3659 ∧ (3659 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3660 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3660 ∧ (3660 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3661 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3661 ∧ (3661 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3662 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3662 ∧ (3662 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3663 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3663 ∧ (3663 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3664 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3664 ∧ (3664 * k + 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3665 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3665 ∧ (3665 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3666 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3666 ∧ (3666 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3667 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3667 ∧ (3667 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3668 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3668 ∧ (3668 * k + 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3669 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3669 ∧ (3669 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_3670 :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3670 ∧ (3670 * k + 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩

private theorem exists_of_range (n : ℕ) (hn : 3650 < n) (hN : n ≤ 3670) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime := by
  have h0 : 3651 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
  · exact exists_3651
  · exact exists_3652
  · exact exists_3653
  · exact exists_3654
  · exact exists_3655
  · exact exists_3656
  · exact exists_3657
  · exact exists_3658
  · exact exists_3659
  · exact exists_3660
  · exact exists_3661
  · exact exists_3662
  · exact exists_3663
  · exact exists_3664
  · exact exists_3665
  · exact exists_3666
  · exact exists_3667
  · exact exists_3668
  · exact exists_3669
  · exact exists_3670

def H1 : Prop :=
  ∀ n : ℕ, 3650 < n → n ≤ 3670 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 3670 < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hgt
  by_cases hle : n ≤ 3670
  · exact h1 n hgt hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a171751_R1_H2_R1_H2_R1_H2_R1_H2_R1
