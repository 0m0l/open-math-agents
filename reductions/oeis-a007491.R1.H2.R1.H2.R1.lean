import OMAReductions.R_oeis_a007491_R1_H2_R1
import Mathlib

/-
Every n with 250 < n <= 256 has a prime strictly between n^2 and (n+1)^2.
The leftover is every n > 256.
-/

namespace OMA.R_oeis_a007491_R1_H2_R1_H2_R1

private theorem at_251 :
    ∃ p : ℕ, 251 ^ 2 < p ∧ p < (251 + 1) ^ 2 ∧ p.Prime :=
  ⟨63029, by norm_num, by norm_num, by norm_num⟩

private theorem at_252 :
    ∃ p : ℕ, 252 ^ 2 < p ∧ p < (252 + 1) ^ 2 ∧ p.Prime :=
  ⟨63521, by norm_num, by norm_num, by norm_num⟩

private theorem at_253 :
    ∃ p : ℕ, 253 ^ 2 < p ∧ p < (253 + 1) ^ 2 ∧ p.Prime :=
  ⟨64013, by norm_num, by norm_num, by norm_num⟩

private theorem at_254 :
    ∃ p : ℕ, 254 ^ 2 < p ∧ p < (254 + 1) ^ 2 ∧ p.Prime :=
  ⟨64553, by norm_num, by norm_num, by norm_num⟩

private theorem at_255 :
    ∃ p : ℕ, 255 ^ 2 < p ∧ p < (255 + 1) ^ 2 ∧ p.Prime :=
  ⟨65027, by norm_num, by norm_num, by norm_num⟩

private theorem at_256 :
    ∃ p : ℕ, 256 ^ 2 < p ∧ p < (256 + 1) ^ 2 ∧ p.Prime :=
  ⟨65537, by norm_num, by norm_num, by norm_num⟩

private theorem band (n : ℕ) (hgt : 250 < n) (hle : n ≤ 256) (h1 : 1 ≤ n) :
    ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime := by
  have h0 : 251 ≤ n := Nat.succ_le_of_lt hgt
  interval_cases n
  · exact at_251
  · exact at_252
  · exact at_253
  · exact at_254
  · exact at_255
  · exact at_256

def H1 : Prop :=
  ∀ n : ℕ, 250 < n → n ≤ 256 → 1 ≤ n → ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime

def H2 : Prop :=
  ∀ n : ℕ, 256 < n → 1 ≤ n → ∃ p : ℕ, n ^ 2 < p ∧ p < (n + 1) ^ 2 ∧ p.Prime

theorem H1_holds : H1 := by
  intro n hgt hle h1
  exact band n hgt hle h1

theorem main : H1 → H2 → OMA.R_oeis_a007491_R1_H2_R1.H2 := by
  intro h1 h2 n hgt hpos
  by_cases hle : n ≤ 256
  · exact h1 n hgt hle hpos
  · exact h2 n (Nat.lt_of_not_ge hle) hpos

end OMA.R_oeis_a007491_R1_H2_R1_H2_R1
