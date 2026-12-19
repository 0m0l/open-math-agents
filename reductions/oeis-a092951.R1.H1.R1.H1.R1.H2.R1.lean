import OMAReductions.R_oeis_a092951_R1_H1_R1_H1_R1
import Mathlib

/-
Every even n with 180 < n <= 200 and 2*n + 1 composite has an odd k <= n
such that 2*n + k^2 is prime. The leftover is every such n > 200.
-/

namespace OMA.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1

private theorem exists_181 (he : 181 % 2 = 0) (_hc : ¬ Nat.Prime (2 * 181 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 181 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 181 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_182 (_he : 182 % 2 = 0) (_hc : ¬ Nat.Prime (2 * 182 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 182 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 182 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_183 (he : 183 % 2 = 0) (_hc : ¬ Nat.Prime (2 * 183 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 183 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 183 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_184 (_he : 184 % 2 = 0) (_hc : ¬ Nat.Prime (2 * 184 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 184 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 184 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_185 (he : 185 % 2 = 0) (_hc : ¬ Nat.Prime (2 * 185 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 185 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 185 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_186 (_he : 186 % 2 = 0) (hc : ¬ Nat.Prime (2 * 186 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 186 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 186 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_187 (he : 187 % 2 = 0) (_hc : ¬ Nat.Prime (2 * 187 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 187 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 187 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_188 (_he : 188 % 2 = 0) (_hc : ¬ Nat.Prime (2 * 188 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 188 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 188 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_189 (he : 189 % 2 = 0) (_hc : ¬ Nat.Prime (2 * 189 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 189 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 189 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_190 (_he : 190 % 2 = 0) (_hc : ¬ Nat.Prime (2 * 190 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 190 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 190 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_191 (he : 191 % 2 = 0) (_hc : ¬ Nat.Prime (2 * 191 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 191 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 191 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_192 (_he : 192 % 2 = 0) (_hc : ¬ Nat.Prime (2 * 192 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 192 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 192 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_193 (he : 193 % 2 = 0) (_hc : ¬ Nat.Prime (2 * 193 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 193 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 193 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_194 (_he : 194 % 2 = 0) (hc : ¬ Nat.Prime (2 * 194 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 194 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 194 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_195 (he : 195 % 2 = 0) (_hc : ¬ Nat.Prime (2 * 195 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 195 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 195 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_196 (_he : 196 % 2 = 0) (_hc : ¬ Nat.Prime (2 * 196 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 196 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 196 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_197 (he : 197 % 2 = 0) (_hc : ¬ Nat.Prime (2 * 197 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 197 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 197 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_198 (_he : 198 % 2 = 0) (hc : ¬ Nat.Prime (2 * 198 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 198 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 198 + k ^ 2) :=
  (hc (by norm_num)).elim
private theorem exists_199 (he : 199 % 2 = 0) (_hc : ¬ Nat.Prime (2 * 199 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 199 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 199 + k ^ 2) :=
  absurd he (by norm_num)
private theorem exists_200 (_he : 200 % 2 = 0) (hc : ¬ Nat.Prime (2 * 200 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 200 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 200 + k ^ 2) :=
  (hc (by norm_num)).elim

private theorem exists_of_range (n : ℕ) (hn : 180 < n) (hN : n ≤ 200)
    (he : n % 2 = 0) (hc : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  have h0 : 181 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
  · exact exists_181 he hc
  · exact exists_182 he hc
  · exact exists_183 he hc
  · exact exists_184 he hc
  · exact exists_185 he hc
  · exact exists_186 he hc
  · exact exists_187 he hc
  · exact exists_188 he hc
  · exact exists_189 he hc
  · exact exists_190 he hc
  · exact exists_191 he hc
  · exact exists_192 he hc
  · exact exists_193 he hc
  · exact exists_194 he hc
  · exact exists_195 he hc
  · exact exists_196 he hc
  · exact exists_197 he hc
  · exact exists_198 he hc
  · exact exists_199 he hc
  · exact exists_200 he hc

def H1 : Prop :=
  ∀ n : ℕ, 180 < n → n ≤ 200 → n % 2 = 0 → ¬ Nat.Prime (2 * n + 1) →
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 200 < n → n % 2 = 0 → ¬ Nat.Prime (2 * n + 1) →
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2)

theorem H1_holds : H1 := by
  intro n hn hN he hc
  exact exists_of_range n hn hN he hc

theorem main : H1 → H2 → OMA.R_oeis_a092951_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hgt he hc
  by_cases hle : n ≤ 200
  · exact h1 n hgt hle he hc
  · exact h2 n (Nat.lt_of_not_ge hle) he hc

end OMA.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1
