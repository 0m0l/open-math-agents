import OMAReductions.R_oeis_a014091_R1_H2_R1_H2_R1
import Mathlib

/-
Every even n with 5152 < n <= 5172 is a sum of two primes.
The leftover is every even n > 5172.
-/

namespace OMA.R_oeis_a014091_R1_H2_R1_H2_R1_H2_R1

private theorem exists_5154 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5154 = p + q :=
  ⟨7, 5147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5156 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5156 = p + q :=
  ⟨3, 5153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5158 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5158 = p + q :=
  ⟨5, 5153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5160 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5160 = p + q :=
  ⟨7, 5153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5162 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5162 = p + q :=
  ⟨43, 5119, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5164 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5164 = p + q :=
  ⟨11, 5153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5166 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5166 = p + q :=
  ⟨13, 5153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5168 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5168 = p + q :=
  ⟨61, 5107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5170 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5170 = p + q :=
  ⟨3, 5167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_5172 :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 5172 = p + q :=
  ⟨5, 5167, by norm_num, by norm_num, by norm_num⟩

private theorem exists_of_range (n : ℕ) (h2 : 2 < n) (he : n % 2 = 0) (hn : 5152 < n) (hN : n ≤ 5172) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q := by
  have hdis : n = 5154 ∨ n = 5156 ∨ n = 5158 ∨ n = 5160 ∨ n = 5162 ∨ n = 5164 ∨ n = 5166 ∨ n = 5168 ∨ n = 5170 ∨ n = 5172 := by omega
  rcases hdis with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exists_5154
  · exact exists_5156
  · exact exists_5158
  · exact exists_5160
  · exact exists_5162
  · exact exists_5164
  · exact exists_5166
  · exact exists_5168
  · exact exists_5170
  · exact exists_5172

def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n % 2 = 0 → 5152 < n → n ≤ 5172 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q

def H2 : Prop :=
  ∀ n : ℕ, 2 < n → n % 2 = 0 → 5172 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q

theorem H1_holds : H1 := by
  intro n h2 he hn hN
  exact exists_of_range n h2 he hn hN

theorem main : H1 → H2 → OMA.R_oeis_a014091_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n h2n he hgt
  by_cases hle : n ≤ 5172
  · exact h1 n h2n he hgt hle
  · exact h2 n h2n he (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a014091_R1_H2_R1_H2_R1_H2_R1
