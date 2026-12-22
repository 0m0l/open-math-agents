import OMAReductions.R_oeis_a064915_R1_H2_R1_H1_R1
import Mathlib

/-
Every m with 780 < m <= 800 and 3 not dividing m has a prime q
such that 2 * m - 9 * q is prime. The leftover is every such m > 800.
-/

namespace OMA.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1

private theorem exists_781 (hd : (¬ 3 ∣ 781)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 781 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_782 (hd : (¬ 3 ∣ 782)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 782 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_783 (hd : (¬ 3 ∣ 783)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 783 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_784 (hd : (¬ 3 ∣ 784)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 784 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_785 (hd : (¬ 3 ∣ 785)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 785 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_786 (hd : (¬ 3 ∣ 786)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 786 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_787 (hd : (¬ 3 ∣ 787)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 787 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_788 (hd : (¬ 3 ∣ 788)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 788 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_789 (hd : (¬ 3 ∣ 789)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 789 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_790 (hd : (¬ 3 ∣ 790)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 790 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_791 (hd : (¬ 3 ∣ 791)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 791 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_792 (hd : (¬ 3 ∣ 792)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 792 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_793 (hd : (¬ 3 ∣ 793)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 793 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_794 (hd : (¬ 3 ∣ 794)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 794 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_795 (hd : (¬ 3 ∣ 795)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 795 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_796 (hd : (¬ 3 ∣ 796)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 796 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_797 (hd : (¬ 3 ∣ 797)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 797 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_798 (hd : (¬ 3 ∣ 798)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 798 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_799 (hd : (¬ 3 ∣ 799)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 799 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_800 (hd : (¬ 3 ∣ 800)) :
    ∃ q : ℕ, q.Prime ∧ (2 * 800 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩

private theorem exists_of_range (m : ℕ) (hn : 780 < m) (hN : m ≤ 800) (hd : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  have h0 : 781 ≤ m := Nat.succ_le_of_lt hn
  interval_cases m
  · exact exists_781 hd
  · exact exists_782 hd
  · exact exists_783 hd
  · exact exists_784 hd
  · exact exists_785 hd
  · exact exists_786 hd
  · exact exists_787 hd
  · exact exists_788 hd
  · exact exists_789 hd
  · exact exists_790 hd
  · exact exists_791 hd
  · exact exists_792 hd
  · exact exists_793 hd
  · exact exists_794 hd
  · exact exists_795 hd
  · exact exists_796 hd
  · exact exists_797 hd
  · exact exists_798 hd
  · exact exists_799 hd
  · exact exists_800 hd

def H1 : Prop :=
  ∀ m : ℕ, 780 < m → m ≤ 800 → (¬ 3 ∣ m) → ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime

def H2 : Prop :=
  ∀ m : ℕ, 800 < m → (¬ 3 ∣ m) → ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime

theorem H1_holds : H1 := by
  intro m hn hN hd
  exact exists_of_range m hn hN hd

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 m hgt hd
  by_cases hle : m ≤ 800
  · exact h1 m hgt hle hd
  · exact h2 m (Nat.lt_of_not_ge hle) hd

end OMA.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1
