import OMAReductions.R_oeis_a391038_R1
import Mathlib

/-
Every n with 300 < n <= 308 is (p-1)^4/8 + (q-1)^2/4 + (r-1)^2/4 + (s+1)^2/4
with each of p, q, r, s equal to 1 or an odd prime.
The leftover is every n > 308.
-/

namespace OMA.R_oeis_a391038_R1_H2_R1

open OMA.S_oeis_a391038

private theorem at_301 :
    ∃ p q r s : ℕ, OneOrOddPrime p ∧ OneOrOddPrime q ∧ OneOrOddPrime r ∧ OneOrOddPrime s ∧
      301 = (p - 1) ^ 4 / 8 + (q - 1) ^ 2 / 4 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4 :=
  ⟨1, 7, 13, 31, Or.inl rfl, Or.inr ⟨by norm_num, by norm_num⟩, Or.inr ⟨by norm_num, by norm_num⟩, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num⟩

private theorem at_302 :
    ∃ p q r s : ℕ, OneOrOddPrime p ∧ OneOrOddPrime q ∧ OneOrOddPrime r ∧ OneOrOddPrime s ∧
      302 = (p - 1) ^ 4 / 8 + (q - 1) ^ 2 / 4 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4 :=
  ⟨1, 11, 29, 17, Or.inl rfl, Or.inr ⟨by norm_num, by norm_num⟩, Or.inr ⟨by norm_num, by norm_num⟩, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num⟩

private theorem at_303 :
    ∃ p q r s : ℕ, OneOrOddPrime p ∧ OneOrOddPrime q ∧ OneOrOddPrime r ∧ OneOrOddPrime s ∧
      303 = (p - 1) ^ 4 / 8 + (q - 1) ^ 2 / 4 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4 :=
  ⟨3, 7, 13, 31, Or.inr ⟨by norm_num, by norm_num⟩, Or.inr ⟨by norm_num, by norm_num⟩, Or.inr ⟨by norm_num, by norm_num⟩, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num⟩

private theorem at_304 :
    ∃ p q r s : ℕ, OneOrOddPrime p ∧ OneOrOddPrime q ∧ OneOrOddPrime r ∧ OneOrOddPrime s ∧
      304 = (p - 1) ^ 4 / 8 + (q - 1) ^ 2 / 4 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4 :=
  ⟨3, 11, 29, 17, Or.inr ⟨by norm_num, by norm_num⟩, Or.inr ⟨by norm_num, by norm_num⟩, Or.inr ⟨by norm_num, by norm_num⟩, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num⟩

private theorem at_305 :
    ∃ p q r s : ℕ, OneOrOddPrime p ∧ OneOrOddPrime q ∧ OneOrOddPrime r ∧ OneOrOddPrime s ∧
      305 = (p - 1) ^ 4 / 8 + (q - 1) ^ 2 / 4 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4 :=
  ⟨1, 7, 29, 19, Or.inl rfl, Or.inr ⟨by norm_num, by norm_num⟩, Or.inr ⟨by norm_num, by norm_num⟩, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num⟩

private theorem at_306 :
    ∃ p q r s : ℕ, OneOrOddPrime p ∧ OneOrOddPrime q ∧ OneOrOddPrime r ∧ OneOrOddPrime s ∧
      306 = (p - 1) ^ 4 / 8 + (q - 1) ^ 2 / 4 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4 :=
  ⟨1, 1, 19, 29, Or.inl rfl, Or.inl rfl, Or.inr ⟨by norm_num, by norm_num⟩, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num⟩

private theorem at_307 :
    ∃ p q r s : ℕ, OneOrOddPrime p ∧ OneOrOddPrime q ∧ OneOrOddPrime r ∧ OneOrOddPrime s ∧
      307 = (p - 1) ^ 4 / 8 + (q - 1) ^ 2 / 4 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4 :=
  ⟨1, 3, 19, 29, Or.inl rfl, Or.inr ⟨by norm_num, by norm_num⟩, Or.inr ⟨by norm_num, by norm_num⟩, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num⟩

private theorem at_308 :
    ∃ p q r s : ℕ, OneOrOddPrime p ∧ OneOrOddPrime q ∧ OneOrOddPrime r ∧ OneOrOddPrime s ∧
      308 = (p - 1) ^ 4 / 8 + (q - 1) ^ 2 / 4 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4 :=
  ⟨3, 1, 19, 29, Or.inr ⟨by norm_num, by norm_num⟩, Or.inl rfl, Or.inr ⟨by norm_num, by norm_num⟩, Or.inr ⟨by norm_num, by norm_num⟩, by norm_num⟩

private theorem band (n : ℕ) (hgt : 300 < n) (hle : n ≤ 308) (hpos : 0 < n) :
    ∃ p q r s : ℕ, OneOrOddPrime p ∧ OneOrOddPrime q ∧ OneOrOddPrime r ∧ OneOrOddPrime s ∧
      n = (p - 1) ^ 4 / 8 + (q - 1) ^ 2 / 4 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4 := by
  have h0 : 301 ≤ n := Nat.succ_le_of_lt hgt
  interval_cases n
  · exact at_301
  · exact at_302
  · exact at_303
  · exact at_304
  · exact at_305
  · exact at_306
  · exact at_307
  · exact at_308

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 308 →
    (0 < n → ∃ p q r s : ℕ, OneOrOddPrime p ∧ OneOrOddPrime q ∧
    OneOrOddPrime r ∧ OneOrOddPrime s ∧
    n = (p - 1) ^ 4 / 8 + (q - 1) ^ 2 / 4 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4)

def H2 : Prop :=
  ∀ n : ℕ, 308 < n →
    (0 < n → ∃ p q r s : ℕ, OneOrOddPrime p ∧ OneOrOddPrime q ∧
    OneOrOddPrime r ∧ OneOrOddPrime s ∧
    n = (p - 1) ^ 4 / 8 + (q - 1) ^ 2 / 4 + (r - 1) ^ 2 / 4 + (s + 1) ^ 2 / 4)

theorem H1_holds : H1 := by
  intro n hgt hle hpos
  exact band n hgt hle hpos

theorem main : H1 → H2 → OMA.R_oeis_a391038_R1.H2 := by
  intro h1 h2 n hgt hpos
  by_cases hle : n ≤ 308
  · exact h1 n hgt hle hpos
  · exact h2 n (Nat.lt_of_not_ge hle) hpos

end OMA.R_oeis_a391038_R1_H2_R1
