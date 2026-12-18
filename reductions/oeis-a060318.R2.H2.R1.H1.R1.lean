import OMAReductions.R_oeis_a060318_R2_H2_R1
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic

-- Reduction oeis-a060318.R2.H2.R1.H1.R1 of step oeis-a060318.R2.H2.R1.H1
-- Credit: @EN1AK

/-!
 modulo 27 reduces the even case to four residue classes modulo 18.  Only the
exponents 0, 1 and 2 contribute to a sum of distinct powers of three modulo 27;
every later term vanishes.  Comparing these eight possible contributions with
the powers of two leaves `n % 18 = 0, 2, 6, 8`.
-/

namespace OMA.R_oeis_a060318_R2_H2_R1_H1_R1

open scoped BigOperators

private lemma three_pow_mod (i : ℕ) :
    (3 : ℕ) ^ i ≡ (if i = 0 then 1 else 0) + (if i = 1 then 3 else 0) +
      (if i = 2 then 9 else 0) [MOD 27] := by
  by_cases h0 : i = 0
  · subst i; decide
  by_cases h1 : i = 1
  · subst i; decide
  by_cases h2 : i = 2
  · subst i; decide
  have hi : 3 ≤ i := by omega
  have hd : 27 ∣ (3 : ℕ) ^ i := by
    rw [show 27 = 3 ^ 3 by norm_num]
    exact pow_dvd_pow 3 hi
  simp [h0, h1, h2, Nat.ModEq, Nat.mod_eq_zero_of_dvd hd]

private lemma sum_three_pow_mod (s : Finset ℕ) :
    (∑ i ∈ s, (3 : ℕ) ^ i) % 27 =
      ((if 0 ∈ s then 1 else 0) + (if 1 ∈ s then 3 else 0) +
        (if 2 ∈ s then 9 else 0)) % 27 := by
  have h := Nat.ModEq.sum (s := s) (fun i _ => three_pow_mod i)
  simpa [Nat.ModEq, Finset.sum_add_distrib, Finset.sum_ite_eq'] using h

private lemma two_pow_mod_eighteen (n : ℕ) :
    (2 : ℕ) ^ n % 27 = 2 ^ (n % 18) % 27 := by
  have hp : (2 : ℕ) ^ 18 ≡ 1 [MOD 27] := by decide
  have h := (Nat.ModEq.refl ((2 : ℕ) ^ (n % 18))).mul (hp.pow (n / 18))
  change (2 : ℕ) ^ n ≡ 2 ^ (n % 18) [MOD 27]
  simpa only [Nat.ModEq, one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] using h

/-- The case `n % 18 = 0`. -/
def H1 : Prop := ∀ (s : Finset ℕ) (n : ℕ), 5 ≤ s.card → s.card % 2 = 1 →
  8192 ≤ n → n % 2 = 0 → n % 18 = 0 → 2 ^ n ≠ 1 + ∑ i ∈ s, 3 ^ i

/-- The case `n % 18 = 2`. -/
def H2 : Prop := ∀ (s : Finset ℕ) (n : ℕ), 5 ≤ s.card → s.card % 2 = 1 →
  8192 ≤ n → n % 2 = 0 → n % 18 = 2 → 2 ^ n ≠ 1 + ∑ i ∈ s, 3 ^ i

/-- The case `n % 18 = 6`. -/
def H3 : Prop := ∀ (s : Finset ℕ) (n : ℕ), 5 ≤ s.card → s.card % 2 = 1 →
  8192 ≤ n → n % 2 = 0 → n % 18 = 6 → 2 ^ n ≠ 1 + ∑ i ∈ s, 3 ^ i

/-- The case `n % 18 = 8`. -/
def H4 : Prop := ∀ (s : Finset ℕ) (n : ℕ), 5 ≤ s.card → s.card % 2 = 1 →
  8192 ≤ n → n % 2 = 0 → n % 18 = 8 → 2 ^ n ≠ 1 + ∑ i ∈ s, 3 ^ i

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a060318_R2_H2_R1.H1 := by
  intro h0 h2 h6 h8 s n hs hodd hlarge heven hpass
  by_cases hn0 : n % 18 = 0
  · exact h0 s n hs hodd hlarge heven hn0
  by_cases hn2 : n % 18 = 2
  · exact h2 s n hs hodd hlarge heven hn2
  by_cases hn6 : n % 18 = 6
  · exact h6 s n hs hodd hlarge heven hn6
  by_cases hn8 : n % 18 = 8
  · exact h8 s n hs hodd hlarge heven hn8
  intro heq
  have hp := two_pow_mod_eighteen n
  have hsum := sum_three_pow_mod s
  have hm := congrArg (fun x : ℕ => x % 27) heq
  rw [hp, Nat.add_mod, hsum] at hm
  have hn : n % 18 = 1 ∨ n % 18 = 3 ∨ n % 18 = 4 ∨ n % 18 = 5 ∨
      n % 18 = 7 ∨ n % 18 = 9 ∨ n % 18 = 10 ∨ n % 18 = 11 ∨
      n % 18 = 12 ∨ n % 18 = 13 ∨ n % 18 = 14 ∨ n % 18 = 15 ∨
      n % 18 = 16 ∨ n % 18 = 17 := by
    have := Nat.mod_lt n (by decide : 0 < 18)
    omega
  by_cases h0s : 0 ∈ s <;> by_cases h1s : 1 ∈ s <;> by_cases h2s : 2 ∈ s <;>
    simp [h0s, h1s, h2s] at hm <;>
    rcases hn with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    norm_num [h] at hm <;> omega

end OMA.R_oeis_a060318_R2_H2_R1_H1_R1
