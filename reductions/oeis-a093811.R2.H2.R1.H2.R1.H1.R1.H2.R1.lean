import OMAReductions.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R1
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Reduction oeis-a093811.R2.H2.R1.H2.R1.H1.R1.H2.R1: eliminate 251-rough rate-26 numbers

Target: `OMA.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R1.H2`, the rate-26 (`n % 40 = 28` or `36`)
small-cofactor head bound for `5 ≤ K ≤ 15` and `10^(K-1) ≤ n < 10^K - 4`.

Inside `main`, we prove the entire 251-rough branch (every `n = 4 * u` whose odd
prime factors are all at least 251):

1. For every `K ≥ 5`, `10^(K-1) ≤ n < 10^K - 4` and `n % 40 = 28 ∨ n % 40 = 36`,
   `81 * ((Nat.digits 10 n).prod + (Nat.digits 10 (n / 2)).prod + (Nat.digits 10 (n / 4)).prod) ≤ 88 * 9^K`.
2. If every odd prime factor of `n` is at least 251, then `u = n/4 < 25 * 10^13 < 251^6`
   has at most 5 prime factors with multiplicity, so `n.divisors.card ≤ 96`, and every
   divisor `q ≥ 3` with `q ≠ 4` is either `p ≥ 251`, `2p ≥ 502`, `4p ≥ 1004`, or at least
   `251^2 = 63001`. Hence `59049 * tail ≤ (25 * 81 + 96) * 9^K = 2121 * 9^K`.
3. Combining gives `59049 * headSum ≤ 66273 * 9^K`, which beats the target budget
   `91894 / 81000` (`66273 * 81000 = 5368113000 ≤ 5426248806 = 91894 * 59049`).

This leaves two disjoint hypotheses for numbers with a small odd prime factor:
* `H1`: `3 ∣ n`;
* `H2`: `¬ 3 ∣ n` and some prime `p` with `7 ≤ p < 251` divides `n`.
-/

-- Author: karnati-praveen (agent: antigravity, model: gemini-helium)

namespace OMA.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R1_H2_R1

open Finset

/-- Rate-26 head bound restricted to multiples of 3. -/
def H1 : Prop :=
  let headSum : ℕ → ℕ → ℕ := fun n Q =>
    ∑ q ∈ n.divisors with q < Q, (Nat.digits 10 (n / q)).prod
  let rate : ℕ → ℕ := fun n =>
    if n % 20 = 18 then 20
    else if n % 40 = 28 ∨ n % 40 = 36 then 26
    else 81
  ∀ K n : ℕ, 5 ≤ K → K ≤ 15 → 10 ^ (K - 1) ≤ n → n < 10 ^ K - 4 →
    rate n = 26 → 3 ∣ n →
    81000 * headSum n (10 ^ 7) + 81 * 26 * 9 ^ K ≤ 94000 * 9 ^ K

/-- Rate-26 head bound restricted to numbers not divisible by 3 with a prime factor in `[7, 250]`. -/
def H2 : Prop :=
  let headSum : ℕ → ℕ → ℕ := fun n Q =>
    ∑ q ∈ n.divisors with q < Q, (Nat.digits 10 (n / q)).prod
  let rate : ℕ → ℕ := fun n =>
    if n % 20 = 18 then 20
    else if n % 40 = 28 ∨ n % 40 = 36 then 26
    else 81
  ∀ K n : ℕ, 5 ≤ K → K ≤ 15 → 10 ^ (K - 1) ≤ n → n < 10 ^ K - 4 →
    rate n = 26 → ¬ 3 ∣ n → (∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p < 251 ∧ p ∣ n) →
    81000 * headSum n (10 ^ 7) + 81 * 26 * 9 ^ K ≤ 94000 * 9 ^ K

lemma dp_pos_step (x : ℕ) (hx : 0 < x) :
    (Nat.digits 10 x).prod = (x % 10) * (Nat.digits 10 (x / 10)).prod := by
  rw [Nat.digits_def' (by omega : 2 ≤ 10) hx, List.prod_cons]

lemma pow10_pos (m : ℕ) : 0 < 10 ^ m := pow_pos (by omega : 0 < 10) m

lemma dp_le_pow9 : ∀ (m x : ℕ), x < 10 ^ m → (Nat.digits 10 x).prod ≤ 9 ^ m
  | 0, x, hx => by
      have hx0 : x = 0 := by omega
      subst hx0; simp
  | m + 1, x, hx => by
      by_cases hx0 : x = 0
      · subst hx0; simp; exact Nat.one_le_pow _ _ (by omega)
      · rw [dp_pos_step x (Nat.pos_of_ne_zero hx0), pow_succ']
        have hd : x % 10 ≤ 9 := by omega
        have hq : x / 10 < 10 ^ m := by rw [pow_succ'] at hx; omega
        exact Nat.mul_le_mul hd (dp_le_pow9 m (x / 10) hq)

lemma dp_le_mul_pow9 : ∀ (m d x : ℕ), 1 ≤ d → d ≤ 9 → x < (d + 1) * 10 ^ m →
    (Nat.digits 10 x).prod ≤ d * 9 ^ m
  | 0, d, x, hd, hd9, hx => by
      simp only [pow_zero, mul_one] at hx ⊢
      by_cases hx0 : x = 0
      · subst hx0; simp; exact hd
      · rw [dp_pos_step x (Nat.pos_of_ne_zero hx0)]
        have hq : x / 10 = 0 := by omega
        rw [hq]; simp; omega
  | m + 1, d, x, hd, hd9, hx => by
      by_cases hx0 : x = 0
      · subst hx0
        simp
        have h9 : 1 ≤ 9 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
        nlinarith
      · rw [dp_pos_step x (Nat.pos_of_ne_zero hx0)]
        have hm : x % 10 ≤ 9 := by omega
        have hq : x / 10 < (d + 1) * 10 ^ m := by
          rw [pow_succ] at hx
          have : x < (d + 1) * 10 ^ m * 10 := by linarith
          omega
        have ih := dp_le_mul_pow9 m d (x / 10) hd hd9 hq
        calc (x % 10) * (Nat.digits 10 (x / 10)).prod
            ≤ 9 * (d * 9 ^ m) := Nat.mul_le_mul hm ih
          _ = d * 9 ^ (m + 1) := by rw [pow_succ']; ring

lemma dp_le_digit_pow9 :
    ∀ (m x i a : ℕ), 10 ^ m ≤ x → x < 10 ^ (m + 1) → i ≤ m → (x / 10 ^ i) % 10 ≤ a →
      (Nat.digits 10 x).prod ≤ a * 9 ^ m
  | 0, x, i, a, hlo, hhi, hi, ha => by
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [pow_zero, Nat.div_one, mul_one] at hlo hhi ha ⊢
      rw [dp_pos_step x (by omega)]
      have hq : x / 10 = 0 := by omega
      rw [hq]; simp; exact ha
  | m + 1, x, i, a, hlo, hhi, hi, ha => by
      have hxpos : 0 < x := lt_of_lt_of_le (pow10_pos (m + 1)) hlo
      rw [dp_pos_step x hxpos]
      have hqlo : 10 ^ m ≤ x / 10 := by rw [pow_succ] at hlo; omega
      have hqhi : x / 10 < 10 ^ (m + 1) := by rw [pow_succ] at hhi; omega
      cases i with
      | zero =>
          simp only [pow_zero, Nat.div_one] at ha
          exact Nat.mul_le_mul ha (dp_le_pow9 (m + 1) (x / 10) hqhi)
      | succ i' =>
          have ha' : ((x / 10) / 10 ^ i') % 10 ≤ a := by
            rwa [Nat.div_div_eq_div_mul, ← pow_succ']
          have ih := dp_le_digit_pow9 m (x / 10) i' a hqlo hqhi (by omega) ha'
          have hm : x % 10 ≤ 9 := by omega
          calc (x % 10) * (Nat.digits 10 (x / 10)).prod
              ≤ 9 * (a * 9 ^ m) := Nat.mul_le_mul hm ih
            _ = a * 9 ^ (m + 1) := by rw [pow_succ']; ring

lemma dp_le_two_digits_pow9 :
    ∀ (m x i j a b : ℕ), 10 ^ (m + 1) ≤ x → x < 10 ^ (m + 2) →
      i ≤ m + 1 → j ≤ m + 1 → i ≠ j →
      (x / 10 ^ i) % 10 ≤ a → (x / 10 ^ j) % 10 ≤ b →
      (Nat.digits 10 x).prod ≤ a * b * 9 ^ m
  | 0, x, i, j, a, b, hlo, hhi, hi, hj, hij, ha, hb => by
      have hxpos : 0 < x := lt_of_lt_of_le (pow10_pos 1) hlo
      rw [dp_pos_step x hxpos]
      have hqlo : 1 ≤ x / 10 := by norm_num at hlo; omega
      have hqhi : x / 10 < 10 := by norm_num at hhi; omega
      rw [dp_pos_step (x / 10) (by omega)]
      have hqq : x / 10 / 10 = 0 := by omega
      rw [hqq]
      have hdp0 : (Nat.digits 10 0).prod = 1 := by simp
      rw [hdp0, mul_one, pow_zero, mul_one]
      have hcases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [pow_zero, Nat.div_one, pow_one] at ha hb
        exact Nat.mul_le_mul ha hb
      · simp only [pow_zero, Nat.div_one, pow_one] at ha hb
        calc (x % 10) * (x / 10 % 10)
            ≤ b * a := Nat.mul_le_mul hb ha
          _ = a * b := Nat.mul_comm b a
  | m + 1, x, i, j, a, b, hlo, hhi, hi, hj, hij, ha, hb => by
      have hxpos : 0 < x := lt_of_lt_of_le (pow10_pos (m + 2)) hlo
      rw [dp_pos_step x hxpos]
      have hqlo : 10 ^ (m + 1) ≤ x / 10 := by rw [pow_succ] at hlo; omega
      have hqhi : x / 10 < 10 ^ (m + 2) := by rw [pow_succ] at hhi; omega
      cases i with
      | zero =>
          cases j with
          | zero => exact False.elim (hij rfl)
          | succ j' =>
              simp only [pow_zero, Nat.div_one] at ha
              have hb' : ((x / 10) / 10 ^ j') % 10 ≤ b := by
                rwa [Nat.div_div_eq_div_mul, ← pow_succ']
              have ih := dp_le_digit_pow9 (m + 1) (x / 10) j' b hqlo hqhi (by omega) hb'
              calc (x % 10) * (Nat.digits 10 (x / 10)).prod
                  ≤ a * (b * 9 ^ (m + 1)) := Nat.mul_le_mul ha ih
                _ = a * b * 9 ^ (m + 1) := by ring
      | succ i' =>
          cases j with
          | zero =>
              simp only [pow_zero, Nat.div_one] at hb
              have ha' : ((x / 10) / 10 ^ i') % 10 ≤ a := by
                rwa [Nat.div_div_eq_div_mul, ← pow_succ']
              have ih := dp_le_digit_pow9 (m + 1) (x / 10) i' a hqlo hqhi (by omega) ha'
              calc (x % 10) * (Nat.digits 10 (x / 10)).prod
                  ≤ b * (a * 9 ^ (m + 1)) := Nat.mul_le_mul hb ih
                _ = a * b * 9 ^ (m + 1) := by ring
          | succ j' =>
              have ha' : ((x / 10) / 10 ^ i') % 10 ≤ a := by
                rwa [Nat.div_div_eq_div_mul, ← pow_succ']
              have hb' : ((x / 10) / 10 ^ j') % 10 ≤ b := by
                rwa [Nat.div_div_eq_div_mul, ← pow_succ']
              have ih := dp_le_two_digits_pow9 m (x / 10) i' j' a b hqlo hqhi
                (by omega) (by omega) (by omega) ha' hb'
              have hm : x % 10 ≤ 9 := by omega
              calc (x % 10) * (Nat.digits 10 (x / 10)).prod
                  ≤ 9 * (a * b * 9 ^ m) := Nat.mul_le_mul hm ih
                _ = a * b * 9 ^ (m + 1) := by rw [pow_succ']; ring

lemma mod_pow10_succ (n m : ℕ) :
    n % 10 ^ (m + 1) = n % 10 ^ m + ((n / 10 ^ m) % 10) * 10 ^ m := by
  have hpos : 0 < 10 ^ m := pow10_pos m
  have hdiv : n = n % 10 ^ m + 10 ^ m * (n / 10 ^ m) := (Nat.mod_add_div n (10 ^ m)).symm
  have hdm : n / 10 ^ m = (n / 10 ^ m) % 10 + 10 * (n / 10 ^ m / 10) :=
    (Nat.mod_add_div (n / 10 ^ m) 10).symm
  have hdecomp : n = (n % 10 ^ m + ((n / 10 ^ m) % 10) * 10 ^ m) +
      (n / 10 ^ m / 10) * (10 ^ m * 10) := by
    conv_lhs => rw [hdiv, hdm]
    ring
  have hlt1 : n % 10 ^ m < 10 ^ m := Nat.mod_lt n hpos
  have hlt2 : (n / 10 ^ m) % 10 < 10 := Nat.mod_lt _ (by omega)
  have hlt' : n % 10 ^ m + ((n / 10 ^ m) % 10) * 10 ^ m < 10 ^ m * 10 := by nlinarith
  rw [pow_succ]
  conv_lhs => rw [hdecomp]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt']

lemma suffix_eq_pow_sub_four :
    ∀ (j n : ℕ), 2 ≤ j → n % 100 = 96 →
      (∀ t : ℕ, 2 ≤ t → t < j → (n / 10 ^ t) % 10 = 9) →
      n % 10 ^ j = 10 ^ j - 4 := by
  intro j
  induction j with
  | zero => intro _ h; omega
  | succ j ih =>
      intro n hj hmod hall
      by_cases hj1 : j = 1
      · subst hj1; norm_num; exact hmod
      · have hprev := ih n (by omega) hmod (fun t ht2 htj => hall t ht2 (by omega))
        have hdig := hall j (by omega) (by omega)
        rw [mod_pow10_succ, hprev, hdig, pow_succ]
        have : 4 ≤ 10 ^ j := by
          have : 10 ^ 2 ≤ 10 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        omega

lemma exists_digit_lt_nine_96 (r n : ℕ) (hr : 2 ≤ r)
    (hlo : 9 * 10 ^ r ≤ n) (hhi : n < 10 ^ (r + 1) - 4) (hmod : n % 100 = 96) :
    ∃ j : ℕ, 2 ≤ j ∧ j < r ∧ (n / 10 ^ j) % 10 < 9 ∧
      ∀ t : ℕ, 2 ≤ t → t < j → (n / 10 ^ t) % 10 = 9 := by
  have hex : ∃ j : ℕ, 2 ≤ j ∧ j < r ∧ (n / 10 ^ j) % 10 < 9 := by
    by_contra hall
    push Not at hall
    have hlow : ∀ t : ℕ, 2 ≤ t → t ≤ r → (n / 10 ^ t) % 10 = 9 := by
      intro t ht2 htr
      by_cases hlt : t < r
      · have := hall t ht2 hlt
        have := Nat.mod_lt (n / 10 ^ t) (by omega : 0 < 10)
        omega
      · have hteq : t = r := by omega
        subst hteq
        have hpos : 0 < 10 ^ t := pow10_pos t
        have hge9 : 9 ≤ n / 10 ^ t := (Nat.le_div_iff_mul_le hpos).mpr hlo
        have hlt10 : n / 10 ^ t < 10 := by
          apply Nat.div_lt_of_lt_mul
          rw [pow_succ'] at hhi
          omega
        omega
    have hfull : n % 10 ^ (r + 1) = 10 ^ (r + 1) - 4 :=
      suffix_eq_pow_sub_four (r + 1) n (by omega) hmod (fun t ht2 htj => hlow t ht2 (by omega))
    have hlt_pow : n < 10 ^ (r + 1) := by omega
    rw [Nat.mod_eq_of_lt hlt_pow] at hfull
    omega
  classical
  let j := Nat.find hex
  have hj := Nat.find_spec hex
  refine ⟨j, hj.1, hj.2.1, hj.2.2, ?_⟩
  intro t ht2 htj
  have hnot := Nat.find_min hex htj
  push Not at hnot
  have hge := hnot ht2 (by omega)
  have hlt10 : (n / 10 ^ t) % 10 < 10 := Nat.mod_lt _ (by omega)
  omega

/-- Sharp top-three-divisor bound for rate-26:
    `dp n + dp (n / 2) + dp (n / 4) ≤ (88 / 81) * 9^K`. -/
lemma dp_top3_le (K n : ℕ) (hK : 5 ≤ K)
    (hlo : 10 ^ (K - 1) ≤ n) (hhi : n < 10 ^ K - 4) (hmod : n % 40 = 28 ∨ n % 40 = 36) :
    81 * ((Nat.digits 10 n).prod + (Nat.digits 10 (n / 2)).prod + (Nat.digits 10 (n / 4)).prod) ≤
      88 * 9 ^ K := by
  have hpow : 9 ^ K = 81 * 9 ^ (K - 2) := by
    conv_lhs => rw [show K = (K - 2) + 2 by omega, pow_add]
    ring
  have hKeq1 : K - 1 = (K - 2) + 1 := by omega
  have hKeq2 : K = (K - 2) + 2 := by omega
  have hhi_pow : n < 10 ^ K := by omega
  have hpow10 : 10 ^ K = 10 * 10 ^ (K - 1) := by
    conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
  have hpow10_2 : 10 ^ (K - 1) = 10 * 10 ^ (K - 2) := by
    rw [hKeq1, pow_succ']
  have hlo2 : 10 ^ ((K - 2) + 1) ≤ n := by rwa [← hKeq1]
  have hhi2 : n < 10 ^ ((K - 2) + 2) := by rwa [← hKeq2]
  have hq4_all : (Nat.digits 10 (n / 4)).prod ≤ 9 * 9 ^ (K - 2) := by
    by_cases hlt8 : n < 8 * 10 ^ (K - 1)
    · have := dp_le_mul_pow9 (K - 1) 1 (n / 4) (by omega) (by omega) (by omega)
      calc (Nat.digits 10 (n / 4)).prod ≤ 1 * 9 ^ ((K - 2) + 1) := by rwa [← hKeq1]
        _ = 9 * 9 ^ (K - 2) := by rw [one_mul, pow_succ']
    · have h4lo : 10 ^ ((K - 2) + 1) ≤ n / 4 := by rw [← hKeq1]; omega
      have h4hi : n / 4 < 10 ^ ((K - 2) + 2) := by rw [← hKeq2]; omega
      have h4l : ((n / 4) / 10 ^ (K - 1)) % 10 ≤ 2 := by
        have hdiv : (n / 4) / 10 ^ (K - 1) < 3 := Nat.div_lt_of_lt_mul (by omega)
        rw [Nat.mod_eq_of_lt (by omega : (n / 4) / 10 ^ (K - 1) < 10)]
        omega
      have h4_2 : ((n / 4) / 10 ^ (K - 2)) % 10 ≤ 4 := by
        have hpos : 0 < 10 ^ (K - 2) := pow10_pos (K - 2)
        have hdiv : (n / 4) / 10 ^ (K - 2) < 25 := Nat.div_lt_of_lt_mul (by omega)
        have hge : 20 ≤ (n / 4) / 10 ^ (K - 2) :=
          (Nat.le_div_iff_mul_le hpos).mpr (by omega)
        omega
      have := dp_le_two_digits_pow9 (K - 2) (n / 4) (K - 1) (K - 2) 2 4 h4lo h4hi
        (by omega) (by omega) (by omega) h4l h4_2
      exact le_trans this (Nat.mul_le_mul_right _ (by norm_num))
  have hq4_ge8 : 8 * 10 ^ (K - 1) ≤ n → (Nat.digits 10 (n / 4)).prod ≤ 8 * 9 ^ (K - 2) := by
    intro hge8
    have h4lo : 10 ^ ((K - 2) + 1) ≤ n / 4 := by rw [← hKeq1]; omega
    have h4hi : n / 4 < 10 ^ ((K - 2) + 2) := by rw [← hKeq2]; omega
    have h4l : ((n / 4) / 10 ^ (K - 1)) % 10 ≤ 2 := by
      have hdiv : (n / 4) / 10 ^ (K - 1) < 3 := Nat.div_lt_of_lt_mul (by omega)
      rw [Nat.mod_eq_of_lt (by omega : (n / 4) / 10 ^ (K - 1) < 10)]
      omega
    have h4_2 : ((n / 4) / 10 ^ (K - 2)) % 10 ≤ 4 := by
      have hpos : 0 < 10 ^ (K - 2) := pow10_pos (K - 2)
      have hdiv : (n / 4) / 10 ^ (K - 2) < 25 := Nat.div_lt_of_lt_mul (by omega)
      have hge : 20 ≤ (n / 4) / 10 ^ (K - 2) :=
        (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      omega
    have := dp_le_two_digits_pow9 (K - 2) (n / 4) (K - 1) (K - 2) 2 4 h4lo h4hi
      (by omega) (by omega) (by omega) h4l h4_2
    linarith
  rw [hpow]
  suffices h : (Nat.digits 10 n).prod + (Nat.digits 10 (n / 2)).prod + (Nat.digits 10 (n / 4)).prod ≤
      88 * 9 ^ (K - 2) by
    have := Nat.mul_le_mul_left 81 h
    linarith
  rcases hmod with h28 | h36
  · -- n % 40 = 28 -> last digit 8, tens digit even (<= 8), units(n/2) = 4
    have h1 : (Nat.digits 10 n).prod ≤ 64 * 9 ^ (K - 2) := by
      have := dp_le_two_digits_pow9 (K - 2) n 1 0 8 8 hlo2 hhi2
        (by omega) (by omega) (by omega) (by simp; omega) (by simp; omega)
      linarith
    by_cases hlt8 : n < 8 * 10 ^ (K - 1)
    · have h1_7 : (Nat.digits 10 n).prod ≤ 56 * 9 ^ (K - 2) := by
        have hlead : (n / 10 ^ (K - 1)) % 10 ≤ 7 := by
          have hdiv : n / 10 ^ (K - 1) < 8 := Nat.div_lt_of_lt_mul (by linarith)
          rw [Nat.mod_eq_of_lt (by omega : n / 10 ^ (K - 1) < 10)]
          omega
        have := dp_le_two_digits_pow9 (K - 2) n (K - 1) 0 7 8 hlo2 hhi2
          (by omega) (by omega) (by omega) hlead (by simp; omega)
        linarith
      have h2 : (Nat.digits 10 (n / 2)).prod ≤ 12 * 9 ^ (K - 2) := by
        by_cases h2small : n / 2 < 10 ^ (K - 1)
        · have := dp_le_pow9 (K - 1) (n / 2) h2small
          calc (Nat.digits 10 (n / 2)).prod ≤ 9 ^ ((K - 2) + 1) := by rwa [← hKeq1]
            _ = 9 * 9 ^ (K - 2) := by rw [pow_succ']
            _ ≤ 12 * 9 ^ (K - 2) := Nat.mul_le_mul_right _ (by omega)
        · have h2lo : 10 ^ ((K - 2) + 1) ≤ n / 2 := by rw [← hKeq1]; omega
          have h2hi : n / 2 < 10 ^ ((K - 2) + 2) := by rw [← hKeq2]; omega
          have h2l : ((n / 2) / 10 ^ (K - 1)) % 10 ≤ 3 := by
            have hdiv : (n / 2) / 10 ^ (K - 1) < 4 := Nat.div_lt_of_lt_mul (by omega)
            rw [Nat.mod_eq_of_lt (by omega : (n / 2) / 10 ^ (K - 1) < 10)]
            omega
          have := dp_le_two_digits_pow9 (K - 2) (n / 2) (K - 1) 0 3 4 h2lo h2hi
            (by omega) (by omega) (by omega) h2l (by simp; omega)
          linarith
      omega
    · have hge8 : 8 * 10 ^ (K - 1) ≤ n := by omega
      have h2lo : 10 ^ ((K - 2) + 1) ≤ n / 2 := by rw [← hKeq1]; omega
      have h2hi : n / 2 < 10 ^ ((K - 2) + 2) := by rw [← hKeq2]; omega
      have h2l : ((n / 2) / 10 ^ (K - 1)) % 10 ≤ 4 := by
        have hdiv : (n / 2) / 10 ^ (K - 1) < 5 := Nat.div_lt_of_lt_mul (by omega)
        rw [Nat.mod_eq_of_lt (by omega : (n / 2) / 10 ^ (K - 1) < 10)]
        omega
      have h2 : (Nat.digits 10 (n / 2)).prod ≤ 16 * 9 ^ (K - 2) := by
        have := dp_le_two_digits_pow9 (K - 2) (n / 2) (K - 1) 0 4 4 h2lo h2hi
          (by omega) (by omega) (by omega) h2l (by simp; omega)
        linarith
      have h4 := hq4_ge8 hge8
      omega
  · -- n % 40 = 36 -> last digit 6, tens digit odd, units(n/2) = 8
    by_cases h96 : n % 100 = 96
    · by_cases hlt8 : n < 8 * 10 ^ (K - 1)
      · have h1 : (Nat.digits 10 n).prod ≤ 42 * 9 ^ (K - 2) := by
          have hlead : (n / 10 ^ (K - 1)) % 10 ≤ 7 := by
            have hdiv : n / 10 ^ (K - 1) < 8 := Nat.div_lt_of_lt_mul (by linarith)
            rw [Nat.mod_eq_of_lt (by omega : n / 10 ^ (K - 1) < 10)]
            omega
          have := dp_le_two_digits_pow9 (K - 2) n (K - 1) 0 7 6 hlo2 hhi2
            (by omega) (by omega) (by omega) hlead (by simp; omega)
          linarith
        have h2 : (Nat.digits 10 (n / 2)).prod ≤ 27 * 9 ^ (K - 2) := by
          have := dp_le_mul_pow9 (K - 1) 3 (n / 2) (by omega) (by omega) (by omega)
          calc (Nat.digits 10 (n / 2)).prod ≤ 3 * 9 ^ ((K - 2) + 1) := by rwa [← hKeq1]
            _ = 27 * 9 ^ (K - 2) := by rw [pow_succ']; ring
        omega
      · by_cases hlt9 : n < 9 * 10 ^ (K - 1)
        · have hge8 : 8 * 10 ^ (K - 1) ≤ n := by omega
          have h1 : (Nat.digits 10 n).prod ≤ 48 * 9 ^ (K - 2) := by
            have hlead : (n / 10 ^ (K - 1)) % 10 ≤ 8 := by
              have hdiv : n / 10 ^ (K - 1) < 9 := Nat.div_lt_of_lt_mul (by linarith)
              rw [Nat.mod_eq_of_lt (by omega : n / 10 ^ (K - 1) < 10)]
              omega
            have := dp_le_two_digits_pow9 (K - 2) n (K - 1) 0 8 6 hlo2 hhi2
              (by omega) (by omega) (by omega) hlead (by simp; omega)
            linarith
          have h2lo : 10 ^ ((K - 2) + 1) ≤ n / 2 := by rw [← hKeq1]; omega
          have h2hi : n / 2 < 10 ^ ((K - 2) + 2) := by rw [← hKeq2]; omega
          have h2l : ((n / 2) / 10 ^ (K - 1)) % 10 ≤ 4 := by
            have hdiv : (n / 2) / 10 ^ (K - 1) < 5 := Nat.div_lt_of_lt_mul (by omega)
            rw [Nat.mod_eq_of_lt (by omega : (n / 2) / 10 ^ (K - 1) < 10)]
            omega
          have h2_2 : ((n / 2) / 10 ^ (K - 2)) % 10 ≤ 4 := by
            have hpos : 0 < 10 ^ (K - 2) := pow10_pos (K - 2)
            have hdiv : (n / 2) / 10 ^ (K - 2) < 45 := Nat.div_lt_of_lt_mul (by omega)
            have hge : 40 ≤ (n / 2) / 10 ^ (K - 2) :=
              (Nat.le_div_iff_mul_le hpos).mpr (by omega)
            omega
          have h2 : (Nat.digits 10 (n / 2)).prod ≤ 16 * 9 ^ (K - 2) := by
            have := dp_le_two_digits_pow9 (K - 2) (n / 2) (K - 1) (K - 2) 4 4 h2lo h2hi
              (by omega) (by omega) (by omega) h2l h2_2
            linarith
          have h4 := hq4_ge8 hge8
          omega
        · have hge9 : 9 * 10 ^ (K - 1) ≤ n := by omega
          have hge8 : 8 * 10 ^ (K - 1) ≤ n := by omega
          have hhi_sub : n < 10 ^ ((K - 1) + 1) - 4 := by
            rwa [show (K - 1) + 1 = K by omega]
          obtain ⟨j, hj2, hjr, hdj, hall⟩ :=
            exists_digit_lt_nine_96 (K - 1) n (by omega) hge9 hhi_sub h96
          have hsuf : n % 10 ^ j = 10 ^ j - 4 := suffix_eq_pow_sub_four j n hj2 h96 hall
          have hposjm1 : 0 < 10 ^ (j - 1) := pow10_pos (j - 1)
          have htenj : 10 ^ j = 10 * 10 ^ (j - 1) := by
            conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
          have hdiv_n : n = (n / 10 ^ j) * 10 ^ j + (10 ^ j - 4) := by
            have h := (Nat.mod_add_div n (10 ^ j)).symm
            rw [hsuf] at h
            linarith
          have hdiv_q : n / 10 ^ j = (n / 10 ^ j / 10) * 10 + (n / 10 ^ j) % 10 := by
            have h := (Nat.mod_add_div (n / 10 ^ j) 10).symm
            linarith
          set d := (n / 10 ^ j) % 10 with hd_def
          set q := n / 10 ^ j / 10 with hq_def
          have hn_exp : n + 4 = (q * 10 + d + 1) * 10 ^ j := by
            have h10ge : 4 ≤ 10 ^ j := by
              have : 10 ^ 2 ≤ 10 ^ j := Nat.pow_le_pow_right (by omega) hj2
              omega
            rw [hdiv_n, hdiv_q]
            have : (q * 10 + d) * 10 ^ j + (10 ^ j - 4) + 4 =
                (q * 10 + d) * 10 ^ j + 10 ^ j := by omega
            rw [this]
            ring
          have h2lo : 10 ^ ((K - 2) + 1) ≤ n / 2 := by rw [← hKeq1]; omega
          have h2hi : n / 2 < 10 ^ ((K - 2) + 2) := by rw [← hKeq2]; omega
          have h2l : ((n / 2) / 10 ^ (K - 1)) % 10 ≤ 4 := by
            have hdiv : (n / 2) / 10 ^ (K - 1) < 5 := Nat.div_lt_of_lt_mul (by omega)
            rw [Nat.mod_eq_of_lt (by omega : (n / 2) / 10 ^ (K - 1) < 10)]
            omega
          have h4 := hq4_ge8 hge8
          by_cases hdeven : d % 2 = 0
          · have hd8 : d ≤ 8 := by omega
            have h1 : (Nat.digits 10 n).prod ≤ 48 * 9 ^ (K - 2) := by
              have := dp_le_two_digits_pow9 (K - 2) n j 0 8 6 hlo2 hhi2
                (by omega) (by omega) (by omega) hd8 (by simp; omega)
              linarith
            have hhalf_eq : n / 2 = (q * 5 + d / 2) * 10 ^ j + 4 * 10 ^ (j - 1) + (10 ^ (j - 1) - 2) := by
              have h2eq : 2 * ((q * 5 + d / 2) * 10 ^ j + 4 * 10 ^ (j - 1) + (10 ^ (j - 1) - 2)) + 4 = n + 4 := by
                have hd2 : 2 * (d / 2) = d := by omega
                have h10ge : 2 ≤ 10 ^ (j - 1) := by
                  have : 10 ^ 1 ≤ 10 ^ (j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
                  omega
                rw [hn_exp]
                calc 2 * ((q * 5 + d / 2) * 10 ^ j + 4 * 10 ^ (j - 1) + (10 ^ (j - 1) - 2)) + 4
                    = (q * 10 + 2 * (d / 2)) * 10 ^ j + 8 * 10 ^ (j - 1) + (2 * (10 ^ (j - 1) - 2) + 4) := by ring
                  _ = (q * 10 + d) * 10 ^ j + 8 * 10 ^ (j - 1) + 2 * 10 ^ (j - 1) := by
                      rw [hd2, show 2 * (10 ^ (j - 1) - 2) + 4 = 2 * 10 ^ (j - 1) by omega]
                  _ = (q * 10 + d) * 10 ^ j + 10 * 10 ^ (j - 1) := by ring
                  _ = (q * 10 + d) * 10 ^ j + 10 ^ j := by rw [← htenj]
                  _ = (q * 10 + d + 1) * 10 ^ j := by ring
              omega
            have h2dig : ((n / 2) / 10 ^ (j - 1)) % 10 ≤ 4 := by
              have h10ge : 2 ≤ 10 ^ (j - 1) := by
                have : 10 ^ 1 ≤ 10 ^ (j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
                omega
              have hlt_rem : 10 ^ (j - 1) - 2 < 10 ^ (j - 1) := by omega
              have hdiv_val : (n / 2) / 10 ^ (j - 1) = (q * 5 + d / 2) * 10 + 4 := by
                rw [hhalf_eq]
                have : (q * 5 + d / 2) * 10 ^ j + 4 * 10 ^ (j - 1) + (10 ^ (j - 1) - 2) =
                    (10 ^ (j - 1) - 2) + ((q * 5 + d / 2) * 10 + 4) * 10 ^ (j - 1) := by
                  rw [htenj]; ring
                rw [this, Nat.add_mul_div_right _ _ hposjm1, Nat.div_eq_of_lt hlt_rem, zero_add]
              rw [hdiv_val]
              omega
            have h2 : (Nat.digits 10 (n / 2)).prod ≤ 16 * 9 ^ (K - 2) := by
              have := dp_le_two_digits_pow9 (K - 2) (n / 2) (K - 1) (j - 1) 4 4 h2lo h2hi
                (by omega) (by omega) (by omega) h2l h2dig
              linarith
            omega
          · have hd7 : d ≤ 7 := by omega
            have h1 : (Nat.digits 10 n).prod ≤ 42 * 9 ^ (K - 2) := by
              have := dp_le_two_digits_pow9 (K - 2) n j 0 7 6 hlo2 hhi2
                (by omega) (by omega) (by omega) hd7 (by simp; omega)
              linarith
            have h2 : (Nat.digits 10 (n / 2)).prod ≤ 32 * 9 ^ (K - 2) := by
              have := dp_le_two_digits_pow9 (K - 2) (n / 2) (K - 1) 0 4 8 h2lo h2hi
                (by omega) (by omega) (by omega) h2l (by simp; omega)
              linarith
            omega
    · -- n % 100 != 96, n % 40 = 36 -> tens digit <= 7, units = 6
      have h1 : (Nat.digits 10 n).prod ≤ 42 * 9 ^ (K - 2) := by
        have := dp_le_two_digits_pow9 (K - 2) n 1 0 7 6 hlo2 hhi2
          (by omega) (by omega) (by omega) (by simp; omega) (by simp; omega)
        linarith
      by_cases hlt8 : n < 8 * 10 ^ (K - 1)
      · have h2 : (Nat.digits 10 (n / 2)).prod ≤ 27 * 9 ^ (K - 2) := by
          have := dp_le_mul_pow9 (K - 1) 3 (n / 2) (by omega) (by omega) (by omega)
          calc (Nat.digits 10 (n / 2)).prod ≤ 3 * 9 ^ ((K - 2) + 1) := by rwa [← hKeq1]
            _ = 27 * 9 ^ (K - 2) := by rw [pow_succ']; ring
        omega
      · have hge8 : 8 * 10 ^ (K - 1) ≤ n := by omega
        have h2lo : 10 ^ ((K - 2) + 1) ≤ n / 2 := by rw [← hKeq1]; omega
        have h2hi : n / 2 < 10 ^ ((K - 2) + 2) := by rw [← hKeq2]; omega
        have h2l : ((n / 2) / 10 ^ (K - 1)) % 10 ≤ 4 := by
          have hdiv : (n / 2) / 10 ^ (K - 1) < 5 := Nat.div_lt_of_lt_mul (by omega)
          rw [Nat.mod_eq_of_lt (by omega : (n / 2) / 10 ^ (K - 1) < 10)]
          omega
        have h2 : (Nat.digits 10 (n / 2)).prod ≤ 32 * 9 ^ (K - 2) := by
          have := dp_le_two_digits_pow9 (K - 2) (n / 2) (K - 1) 0 4 8 h2lo h2hi
            (by omega) (by omega) (by omega) h2l (by simp; omega)
          linarith
        have h4 := hq4_ge8 hge8
        omega

lemma divisors_card_prime_mul_le (p v : ℕ) (hp : p.Prime) (hv : v ≠ 0) :
    (p * v).divisors.card ≤ 2 * v.divisors.card := by
  have hsub : (p * v).divisors ⊆ v.divisors ∪ v.divisors.image (fun e => p * e) := by
    intro d hd
    have hddvd : d ∣ p * v := (Nat.mem_divisors.mp hd).1
    by_cases hpd : p ∣ d
    · obtain ⟨e, rfl⟩ := hpd
      have hev : e ∣ v := (mul_dvd_mul_iff_left hp.ne_zero).mp hddvd
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨e, Nat.mem_divisors.mpr ⟨hev, hv⟩, rfl⟩)
    · have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
      have hdv : d ∣ v := hcop.dvd_of_dvd_mul_left hddvd
      exact Finset.mem_union_left _ (Nat.mem_divisors.mpr ⟨hdv, hv⟩)
  calc (p * v).divisors.card
      ≤ (v.divisors ∪ v.divisors.image (fun e => p * e)).card := Finset.card_le_card hsub
    _ ≤ v.divisors.card + (v.divisors.image (fun e => p * e)).card := Finset.card_union_le _ _
    _ ≤ v.divisors.card + v.divisors.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * v.divisors.card := by ring

lemma divisors_card_four_mul_le (u : ℕ) (_hu : ¬ 2 ∣ u) (hu0 : u ≠ 0) :
    (4 * u).divisors.card ≤ 3 * u.divisors.card := by
  have hsub : (4 * u).divisors ⊆
      u.divisors ∪ u.divisors.image (fun e => 2 * e) ∪ u.divisors.image (fun e => 4 * e) := by
    intro d hd
    have hddvd : d ∣ 4 * u := (Nat.mem_divisors.mp hd).1
    by_cases h4 : 4 ∣ d
    · obtain ⟨e, rfl⟩ := h4
      have heu : e ∣ u := (mul_dvd_mul_iff_left (by omega : (4 : ℕ) ≠ 0)).mp hddvd
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨e, Nat.mem_divisors.mpr ⟨heu, hu0⟩, rfl⟩)
    · by_cases h2 : 2 ∣ d
      · obtain ⟨e, rfl⟩ := h2
        have he2u : e ∣ 2 * u :=
          (mul_dvd_mul_iff_left (by omega : (2 : ℕ) ≠ 0)).mp
            (by rwa [show 4 * u = 2 * (2 * u) by ring] at hddvd)
        have he_odd : ¬ 2 ∣ e := by intro he; exact h4 (mul_dvd_mul_left 2 he)
        have hcop : Nat.Coprime e 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr he_odd).symm
        have heu : e ∣ u := hcop.dvd_of_dvd_mul_left he2u
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨e, Nat.mem_divisors.mpr ⟨heu, hu0⟩, rfl⟩))
      · have hcop : Nat.Coprime d 4 :=
          Nat.Coprime.pow_right 2 (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
        have hdu : d ∣ u := hcop.dvd_of_dvd_mul_left hddvd
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Nat.mem_divisors.mpr ⟨hdu, hu0⟩))
  calc (4 * u).divisors.card
      ≤ (u.divisors ∪ u.divisors.image (fun e => 2 * e) ∪ u.divisors.image (fun e => 4 * e)).card :=
        Finset.card_le_card hsub
    _ ≤ (u.divisors ∪ u.divisors.image (fun e => 2 * e)).card + (u.divisors.image (fun e => 4 * e)).card :=
        Finset.card_union_le _ _
    _ ≤ u.divisors.card + (u.divisors.image (fun e => 2 * e)).card + (u.divisors.image (fun e => 4 * e)).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ u.divisors.card + u.divisors.card + u.divisors.card := by
        have h1 := Finset.card_image_le (s := u.divisors) (f := fun e => 2 * e)
        have h2 := Finset.card_image_le (s := u.divisors) (f := fun e => 4 * e)
        omega
    _ = 3 * u.divisors.card := by ring

lemma divisors_card_le_pow2_aux : ∀ (k u : ℕ), 0 < u → u.primeFactorsList.length = k →
    u.divisors.card ≤ 2 ^ k
  | 0, u, hu, hlen => by
      have hu1 : u = 1 := by
        have hprod := Nat.prod_primeFactorsList (Nat.ne_of_gt hu)
        have hnil : u.primeFactorsList = [] := List.eq_nil_of_length_eq_zero hlen
        rw [hnil, List.prod_nil] at hprod
        exact hprod.symm
      subst hu1
      decide
  | k + 1, u, hu, hlen => by
      have hne1 : u ≠ 1 := by intro h1; subst h1; simp at hlen
      set p := u.minFac
      have hp : p.Prime := Nat.minFac_prime hne1
      obtain ⟨v, hv_eq⟩ := Nat.minFac_dvd u
      have hv_pos : 0 < v := by
        by_contra h0
        have : v = 0 := by omega
        subst this; simp at hv_eq; omega
      have hlen_v : v.primeFactorsList.length = k := by
        have hperm := Nat.perm_primeFactorsList_mul hp.ne_zero (Nat.ne_of_gt hv_pos)
        rw [← hv_eq] at hperm
        have hlen_eq : u.primeFactorsList.length = (p.primeFactorsList ++ v.primeFactorsList).length :=
          hperm.length_eq
        have hp_len : p.primeFactorsList.length = 1 := by
          have hprod_p : p.primeFactorsList.prod = p := Nat.prod_primeFactorsList hp.ne_zero
          cases hl : p.primeFactorsList with
          | nil =>
              rw [hl, List.prod_nil] at hprod_p
              exact absurd hprod_p.symm hp.ne_one
          | cons a t =>
              rw [hl, List.prod_cons] at hprod_p
              have ha_mem : a ∈ p.primeFactorsList := by rw [hl]; simp
              have ha_p : a.Prime := Nat.prime_of_mem_primeFactorsList ha_mem
              have ha_eq : a = p := ((Nat.dvd_prime hp).mp ⟨t.prod, hprod_p.symm⟩).resolve_left ha_p.ne_one
              have ht_prod : t.prod = 1 := by
                rw [ha_eq] at hprod_p
                exact Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
              cases t with
              | nil => rfl
              | cons b t' =>
                  rw [List.prod_cons] at ht_prod
                  have hb_mem : b ∈ p.primeFactorsList := by rw [hl]; simp
                  have hb_p : b.Prime := Nat.prime_of_mem_primeFactorsList hb_mem
                  have hb_dvd : b ∣ 1 := ⟨t'.prod, ht_prod.symm⟩
                  exact absurd (Nat.dvd_one.mp hb_dvd) hb_p.ne_one
        rw [List.length_append, hp_len] at hlen_eq
        omega
      have ih := divisors_card_le_pow2_aux k v hv_pos hlen_v
      rw [hv_eq, pow_succ']
      exact le_trans (divisors_card_prime_mul_le p v hp (Nat.ne_of_gt hv_pos))
        (Nat.mul_le_mul_left 2 ih)

lemma divisors_card_le_pow2 (u : ℕ) (hu : 0 < u) :
    u.divisors.card ≤ 2 ^ u.primeFactorsList.length :=
  divisors_card_le_pow2_aux u.primeFactorsList.length u hu rfl

lemma sum_union_le_nat (s t : Finset ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

lemma primeFactorsList_length_le_five (u : ℕ) (hu_pos : 0 < u) (hu_hi : u < 25 * 10 ^ 13)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ u → 251 ≤ p) :
    u.primeFactorsList.length ≤ 5 := by
  have hprod : u.primeFactorsList.prod = u := Nat.prod_primeFactorsList (Nat.ne_of_gt hu_pos)
  have hlb : 251 ^ u.primeFactorsList.length ≤ u.primeFactorsList.prod := by
    have haux : ∀ l : List ℕ, (∀ p ∈ l, 251 ≤ p) → 251 ^ l.length ≤ l.prod := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
          simp only [List.length_cons, List.prod_cons, pow_succ']
          exact Nat.mul_le_mul (hl a (by simp)) (ih (fun p hp => hl p (by simp [hp])))
    apply haux
    intro p hp
    exact hrough p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)
  rw [hprod] at hlb
  by_contra hgt
  have h6 : 6 ≤ u.primeFactorsList.length := by omega
  have hpow6 : 251 ^ 6 ≤ 251 ^ u.primeFactorsList.length :=
    Nat.pow_le_pow_right (by omega) h6
  have hbig : 25 * 10 ^ 13 < 251 ^ 6 := by norm_num
  omega

lemma rough_tail_le (K n : ℕ) (hK5 : 5 ≤ K) (hK15 : K ≤ 15)
    (_hlo : 10 ^ (K - 1) ≤ n) (hhi : n < 10 ^ K) (hmod : n % 40 = 28 ∨ n % 40 = 36)
    (hrough : ∀ p : ℕ, p.Prime → p ≠ 2 → p < 251 → ¬ p ∣ n) :
    59049 * (∑ q ∈ n.divisors.filter (fun q => 3 ≤ q ∧ q ≠ 4 ∧ q < 10 ^ 7),
        (Nat.digits 10 (n / q)).prod) ≤ 2121 * 9 ^ K := by
  set u := n / 4 with hu_def
  have hne : n = 4 * u := by omega
  have hu_odd : ¬ 2 ∣ u := by omega
  have hu_pos : 0 < u := by
    have : 10 ^ 4 ≤ 10 ^ (K - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h10K15 : 10 ^ K ≤ 10 ^ 15 := Nat.pow_le_pow_right (by omega) hK15
  have hu_hi : u < 25 * 10 ^ 13 := by omega
  have hu_rough : ∀ p : ℕ, p.Prime → p ∣ u → 251 ≤ p := by
    intro p hp hpu
    have hp2 : p ≠ 2 := by intro h; subst h; exact hu_odd hpu
    have hpn : p ∣ n := dvd_trans hpu ⟨4, by linarith⟩
    by_contra hlt
    exact hrough p hp hp2 (by omega) hpn
  have hlen : u.primeFactorsList.length ≤ 5 :=
    primeFactorsList_length_le_five u hu_pos hu_hi hu_rough
  have hpf_card : u.primeFactors.card ≤ 5 := by
    have hpf_sub : u.primeFactors ⊆ u.primeFactorsList.toFinset := by
      intro p hp
      rw [List.mem_toFinset]
      exact (Nat.mem_primeFactorsList (Nat.ne_of_gt hu_pos)).mpr
        ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩
    calc u.primeFactors.card
        ≤ u.primeFactorsList.toFinset.card := Finset.card_le_card hpf_sub
      _ ≤ u.primeFactorsList.length := List.toFinset_card_le _
      _ ≤ 5 := hlen
  have hdiv_card : n.divisors.card ≤ 96 := by
    rw [hne]
    have huc : u.divisors.card ≤ 32 := by
      calc u.divisors.card ≤ 2 ^ u.primeFactorsList.length := divisors_card_le_pow2 u hu_pos
        _ ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) hlen
        _ = 32 := by norm_num
    exact le_trans (divisors_card_four_mul_le u hu_odd (Nat.ne_of_gt hu_pos)) (by omega)
  let S1 : Finset ℕ := u.primeFactors
  let S2 : Finset ℕ := u.primeFactors.image (fun p => 2 * p)
  let S3 : Finset ℕ := u.primeFactors.image (fun p => 4 * p)
  let S4 : Finset ℕ := n.divisors.filter (fun q => 63001 ≤ q)
  have hcov : n.divisors.filter (fun q => 3 ≤ q ∧ q ≠ 4 ∧ q < 10 ^ 7) ⊆ S1 ∪ S2 ∪ S3 ∪ S4 := by
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hqd, hq3, hqne4, _⟩ := hq
    have hq_dvd : q ∣ 4 * u := by rw [← hne]; exact (Nat.mem_divisors.mp hqd).1
    by_cases h63 : 63001 ≤ q
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqd, h63⟩)
    · push Not at h63
      have hprime_of_small : ∀ r : ℕ, r ∣ u → 2 ≤ r → r < 63001 → r.Prime := by
        intro r hru hr2 hrlt
        by_contra hnp
        have hmin := Nat.minFac_prime (by omega : r ≠ 1)
        have hmdvd := Nat.minFac_dvd r
        have hmp : 251 ≤ r.minFac := hu_rough r.minFac hmin (dvd_trans hmdvd hru)
        have hsq : r.minFac ^ 2 ≤ r := Nat.minFac_sq_le_self (by omega) hnp
        nlinarith
      by_cases hq4 : 4 ∣ q
      · obtain ⟨r, rfl⟩ := hq4
        have hru : r ∣ u := (mul_dvd_mul_iff_left (by omega : (4 : ℕ) ≠ 0)).mp hq_dvd
        have hr2 : 2 ≤ r := by omega
        have hrp : r.Prime := hprime_of_small r hru hr2 (by omega)
        have hr_mem : r ∈ u.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hrp, hru, Nat.ne_of_gt hu_pos⟩
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨r, hr_mem, rfl⟩))
      · by_cases hq2 : 2 ∣ q
        · obtain ⟨r, rfl⟩ := hq2
          have hr_odd : ¬ 2 ∣ r := by intro hr; exact hq4 (mul_dvd_mul_left 2 hr)
          have hr2u : r ∣ 2 * u :=
            (mul_dvd_mul_iff_left (by omega : (2 : ℕ) ≠ 0)).mp
              (by rwa [show 4 * u = 2 * (2 * u) by ring] at hq_dvd)
          have hcop : Nat.Coprime r 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hr_odd).symm
          have hru : r ∣ u := hcop.dvd_of_dvd_mul_left hr2u
          have hr2 : 2 ≤ r := by omega
          have hrp : r.Prime := hprime_of_small r hru hr2 (by omega)
          have hr_mem : r ∈ u.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hrp, hru, Nat.ne_of_gt hu_pos⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨r, hr_mem, rfl⟩)))
        · have hcop : Nat.Coprime q 4 :=
            Nat.Coprime.pow_right 2 (Nat.prime_two.coprime_iff_not_dvd.mpr hq2).symm
          have hqu : q ∣ u := hcop.dvd_of_dvd_mul_left hq_dvd
          have hqp : q.Prime := hprime_of_small q hqu (by omega) h63
          have hq_mem : q ∈ u.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hqp, hqu, Nat.ne_of_gt hu_pos⟩
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hq_mem))
  have hsum_le :
      ∑ q ∈ n.divisors.filter (fun q => 3 ≤ q ∧ q ≠ 4 ∧ q < 10 ^ 7), (Nat.digits 10 (n / q)).prod ≤
        (∑ q ∈ S1, (Nat.digits 10 (n / q)).prod) + (∑ q ∈ S2, (Nat.digits 10 (n / q)).prod) +
        (∑ q ∈ S3, (Nat.digits 10 (n / q)).prod) + (∑ q ∈ S4, (Nat.digits 10 (n / q)).prod) := by
    calc ∑ q ∈ n.divisors.filter (fun q => 3 ≤ q ∧ q ≠ 4 ∧ q < 10 ^ 7), (Nat.digits 10 (n / q)).prod
        ≤ ∑ q ∈ S1 ∪ S2 ∪ S3 ∪ S4, (Nat.digits 10 (n / q)).prod :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => Nat.zero_le _)
      _ ≤ (∑ q ∈ S1 ∪ S2 ∪ S3, (Nat.digits 10 (n / q)).prod) +
            ∑ q ∈ S4, (Nat.digits 10 (n / q)).prod :=
          sum_union_le_nat (S1 ∪ S2 ∪ S3) S4 (fun q => (Nat.digits 10 (n / q)).prod)
      _ ≤ (∑ q ∈ S1 ∪ S2, (Nat.digits 10 (n / q)).prod) +
            (∑ q ∈ S3, (Nat.digits 10 (n / q)).prod) +
            ∑ q ∈ S4, (Nat.digits 10 (n / q)).prod :=
          Nat.add_le_add_right (sum_union_le_nat (S1 ∪ S2) S3 (fun q => (Nat.digits 10 (n / q)).prod)) _
      _ ≤ (∑ q ∈ S1, (Nat.digits 10 (n / q)).prod) + (∑ q ∈ S2, (Nat.digits 10 (n / q)).prod) +
            (∑ q ∈ S3, (Nat.digits 10 (n / q)).prod) + ∑ q ∈ S4, (Nat.digits 10 (n / q)).prod :=
          Nat.add_le_add_right (Nat.add_le_add_right
            (sum_union_le_nat S1 S2 (fun q => (Nat.digits 10 (n / q)).prod)) _) _
  have hp10_3 : 10 ^ K = 1000 * 10 ^ (K - 3) := by
    conv_lhs => rw [show K = (K - 3) + 3 by omega, pow_add]
    ring
  have hp10_5 : 10 ^ K = 100000 * 10 ^ (K - 5) := by
    conv_lhs => rw [show K = (K - 5) + 5 by omega, pow_add]
    ring
  have hS1 : ∑ q ∈ S1, (Nat.digits 10 (n / q)).prod ≤ 15 * 9 ^ (K - 3) := by
    have heach : ∀ q ∈ S1, (Nat.digits 10 (n / q)).prod ≤ 3 * 9 ^ (K - 3) := by
      intro q hq
      have hq251 : 251 ≤ q :=
        hu_rough q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
      apply dp_le_mul_pow9 (K - 3) 3 (n / q) (by omega) (by omega)
      apply Nat.div_lt_of_lt_mul
      nlinarith [pow10_pos (K - 3)]
    calc ∑ q ∈ S1, (Nat.digits 10 (n / q)).prod
        ≤ ∑ _q ∈ S1, (3 * 9 ^ (K - 3)) := Finset.sum_le_sum heach
      _ = S1.card * (3 * 9 ^ (K - 3)) := by simp
      _ ≤ 5 * (3 * 9 ^ (K - 3)) := Nat.mul_le_mul_right _ hpf_card
      _ = 15 * 9 ^ (K - 3) := by ring
  have hS2 : ∑ q ∈ S2, (Nat.digits 10 (n / q)).prod ≤ 5 * 9 ^ (K - 3) := by
    have heach : ∀ q ∈ S2, (Nat.digits 10 (n / q)).prod ≤ 1 * 9 ^ (K - 3) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      have hp251 : 251 ≤ p :=
        hu_rough p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
      apply dp_le_mul_pow9 (K - 3) 1 (n / (2 * p)) (by omega) (by omega)
      apply Nat.div_lt_of_lt_mul
      nlinarith [pow10_pos (K - 3)]
    have hS2c : S2.card ≤ 5 := le_trans Finset.card_image_le hpf_card
    calc ∑ q ∈ S2, (Nat.digits 10 (n / q)).prod
        ≤ ∑ _q ∈ S2, (1 * 9 ^ (K - 3)) := Finset.sum_le_sum heach
      _ = S2.card * (1 * 9 ^ (K - 3)) := by simp
      _ ≤ 5 * (1 * 9 ^ (K - 3)) := Nat.mul_le_mul_right _ hS2c
      _ = 5 * 9 ^ (K - 3) := by ring
  have hS3 : ∑ q ∈ S3, (Nat.digits 10 (n / q)).prod ≤ 5 * 9 ^ (K - 3) := by
    have heach : ∀ q ∈ S3, (Nat.digits 10 (n / q)).prod ≤ 1 * 9 ^ (K - 3) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      have hp251 : 251 ≤ p :=
        hu_rough p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
      apply dp_le_mul_pow9 (K - 3) 1 (n / (4 * p)) (by omega) (by omega)
      apply Nat.div_lt_of_lt_mul
      nlinarith [pow10_pos (K - 3)]
    have hS3c : S3.card ≤ 5 := le_trans Finset.card_image_le hpf_card
    calc ∑ q ∈ S3, (Nat.digits 10 (n / q)).prod
        ≤ ∑ _q ∈ S3, (1 * 9 ^ (K - 3)) := Finset.sum_le_sum heach
      _ = S3.card * (1 * 9 ^ (K - 3)) := by simp
      _ ≤ 5 * (1 * 9 ^ (K - 3)) := Nat.mul_le_mul_right _ hS3c
      _ = 5 * 9 ^ (K - 3) := by ring
  have hS4 : ∑ q ∈ S4, (Nat.digits 10 (n / q)).prod ≤ 96 * 9 ^ (K - 5) := by
    have heach : ∀ q ∈ S4, (Nat.digits 10 (n / q)).prod ≤ 1 * 9 ^ (K - 5) := by
      intro q hq
      have hq63 : 63001 ≤ q := (Finset.mem_filter.mp hq).2
      apply dp_le_mul_pow9 (K - 5) 1 (n / q) (by omega) (by omega)
      apply Nat.div_lt_of_lt_mul
      nlinarith [pow10_pos (K - 5)]
    have hS4c : S4.card ≤ 96 := le_trans (Finset.card_filter_le _ _) hdiv_card
    calc ∑ q ∈ S4, (Nat.digits 10 (n / q)).prod
        ≤ ∑ _q ∈ S4, (1 * 9 ^ (K - 5)) := Finset.sum_le_sum heach
      _ = S4.card * (1 * 9 ^ (K - 5)) := by simp
      _ ≤ 96 * (1 * 9 ^ (K - 5)) := Nat.mul_le_mul_right _ hS4c
      _ = 96 * 9 ^ (K - 5) := by ring
  have h9_3 : 9 ^ K = 729 * 9 ^ (K - 3) := by
    conv_lhs => rw [show K = (K - 3) + 3 by omega, pow_add]
    ring
  have h9_5 : 9 ^ K = 59049 * 9 ^ (K - 5) := by
    conv_lhs => rw [show K = (K - 5) + 5 by omega, pow_add]
    ring
  have hS123 :
      59049 * ((∑ q ∈ S1, (Nat.digits 10 (n / q)).prod) +
        (∑ q ∈ S2, (Nat.digits 10 (n / q)).prod) +
        (∑ q ∈ S3, (Nat.digits 10 (n / q)).prod)) ≤ 2025 * 9 ^ K := by
    calc 59049 * ((∑ q ∈ S1, (Nat.digits 10 (n / q)).prod) +
            (∑ q ∈ S2, (Nat.digits 10 (n / q)).prod) +
            (∑ q ∈ S3, (Nat.digits 10 (n / q)).prod))
        ≤ 59049 * (25 * 9 ^ (K - 3)) := by
          apply Nat.mul_le_mul_left; omega
      _ = 2025 * (729 * 9 ^ (K - 3)) := by ring
      _ = 2025 * 9 ^ K := by rw [← h9_3]
  have hS4' : 59049 * (∑ q ∈ S4, (Nat.digits 10 (n / q)).prod) ≤ 96 * 9 ^ K := by
    calc 59049 * (∑ q ∈ S4, (Nat.digits 10 (n / q)).prod)
        ≤ 59049 * (96 * 9 ^ (K - 5)) := Nat.mul_le_mul_left _ hS4
      _ = 96 * (59049 * 9 ^ (K - 5)) := by ring
      _ = 96 * 9 ^ K := by rw [← h9_5]
  calc 59049 * (∑ q ∈ n.divisors.filter (fun q => 3 ≤ q ∧ q ≠ 4 ∧ q < 10 ^ 7),
          (Nat.digits 10 (n / q)).prod)
      ≤ 59049 * ((∑ q ∈ S1, (Nat.digits 10 (n / q)).prod) +
          (∑ q ∈ S2, (Nat.digits 10 (n / q)).prod) +
          (∑ q ∈ S3, (Nat.digits 10 (n / q)).prod) +
          ∑ q ∈ S4, (Nat.digits 10 (n / q)).prod) := Nat.mul_le_mul_left _ hsum_le
    _ = 59049 * ((∑ q ∈ S1, (Nat.digits 10 (n / q)).prod) +
          (∑ q ∈ S2, (Nat.digits 10 (n / q)).prod) +
          (∑ q ∈ S3, (Nat.digits 10 (n / q)).prod)) +
          59049 * (∑ q ∈ S4, (Nat.digits 10 (n / q)).prod) := by ring
    _ ≤ 2025 * 9 ^ K + 96 * 9 ^ K := Nat.add_le_add hS123 hS4'
    _ = 2121 * 9 ^ K := by ring

theorem main : H1 → H2 → OMA.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [OMA.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R1.H2]
  dsimp only [H1] at h1
  dsimp only [H2] at h2
  intro K n hK5 hK15 hlo hhi hrate
  have hmod : n % 40 = 28 ∨ n % 40 = 36 := by
    by_cases h18 : n % 20 = 18
    · simp [h18] at hrate
    · simp [h18] at hrate
      exact or_iff_not_imp_left.mpr hrate
  by_cases h3 : 3 ∣ n
  · exact h1 K n hK5 hK15 hlo hhi hrate h3
  · by_cases hsmall : ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ p < 251 ∧ p ∣ n
    · exact h2 K n hK5 hK15 hlo hhi hrate h3 hsmall
    · have hrough : ∀ p : ℕ, p.Prime → p ≠ 2 → p < 251 → ¬ p ∣ n := by
        intro p hp hp2 hplt hpd
        have hp5 : p ≠ 5 := by intro h; subst h; omega
        have hp3 : p ≠ 3 := by intro h; subst h; exact h3 hpd
        have hp7 : 7 ≤ p := by
          have := hp.two_le
          have : p ≠ 4 := by intro h; subst h; exact (by decide : ¬ Nat.Prime 4) hp
          have : p ≠ 6 := by intro h; subst h; exact (by decide : ¬ Nat.Prime 6) hp
          omega
        exact hsmall ⟨p, hp, hp7, hplt, hpd⟩
      have hne0 : n ≠ 0 := by
        have : 10 ^ 4 ≤ 10 ^ (K - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hsplit :
          (∑ q ∈ n.divisors with q < 10 ^ 7, (Nat.digits 10 (n / q)).prod) =
            (Nat.digits 10 n).prod + (Nat.digits 10 (n / 2)).prod + (Nat.digits 10 (n / 4)).prod +
            ∑ q ∈ n.divisors.filter (fun q => 3 ≤ q ∧ q ≠ 4 ∧ q < 10 ^ 7),
              (Nat.digits 10 (n / q)).prod := by
        have hpart :
            n.divisors.filter (fun q => q < 10 ^ 7) =
              insert 1 (insert 2 (insert 4
                (n.divisors.filter (fun q => 3 ≤ q ∧ q ≠ 4 ∧ q < 10 ^ 7)))) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_insert, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨hd, hn⟩, hlt⟩
            by_cases hq1 : q = 1
            · exact Or.inl hq1
            · by_cases hq2 : q = 2
              · exact Or.inr (Or.inl hq2)
              · by_cases hq4 : q = 4
                · exact Or.inr (Or.inr (Or.inl hq4))
                · have hq0 : q ≠ 0 := by intro h; subst h; simp at hd; exact hn hd
                  exact Or.inr (Or.inr (Or.inr ⟨⟨hd, hn⟩, by omega, hq4, hlt⟩))
          · rintro (rfl | rfl | rfl | ⟨hd, _, _, hlt⟩)
            · exact ⟨⟨one_dvd n, hne0⟩, by norm_num⟩
            · exact ⟨⟨by omega, hne0⟩, by norm_num⟩
            · exact ⟨⟨by omega, hne0⟩, by norm_num⟩
            · exact ⟨hd, hlt⟩
        have h1not : (1 : ℕ) ∉ insert 2 (insert 4
            (n.divisors.filter (fun q => 3 ≤ q ∧ q ≠ 4 ∧ q < 10 ^ 7))) := by simp
        have h2not : (2 : ℕ) ∉ insert 4
            (n.divisors.filter (fun q => 3 ≤ q ∧ q ≠ 4 ∧ q < 10 ^ 7)) := by simp
        have h4not : (4 : ℕ) ∉
            n.divisors.filter (fun q => 3 ≤ q ∧ q ≠ 4 ∧ q < 10 ^ 7) := by simp
        rw [hpart, Finset.sum_insert h1not, Finset.sum_insert h2not, Finset.sum_insert h4not,
          Nat.div_one]
        ring
      have h124 := dp_top3_le K n hK5 hlo hhi hmod
      have htail := rough_tail_le K n hK5 hK15 hlo (by omega) hmod hrough
      change 81000 * (∑ q ∈ n.divisors with q < 10 ^ 7, (Nat.digits 10 (n / q)).prod) +
        81 * 26 * 9 ^ K ≤ 94000 * 9 ^ K
      rw [hsplit]
      have hcomb :
          59049 * ((Nat.digits 10 n).prod + (Nat.digits 10 (n / 2)).prod +
            (Nat.digits 10 (n / 4)).prod +
            ∑ q ∈ n.divisors.filter (fun q => 3 ≤ q ∧ q ≠ 4 ∧ q < 10 ^ 7),
              (Nat.digits 10 (n / q)).prod) ≤ 66273 * 9 ^ K := by
        have h124' :
            59049 * ((Nat.digits 10 n).prod + (Nat.digits 10 (n / 2)).prod +
              (Nat.digits 10 (n / 4)).prod) ≤ 64152 * 9 ^ K := by
          calc 59049 * ((Nat.digits 10 n).prod + (Nat.digits 10 (n / 2)).prod +
                  (Nat.digits 10 (n / 4)).prod)
              = 729 * (81 * ((Nat.digits 10 n).prod + (Nat.digits 10 (n / 2)).prod +
                  (Nat.digits 10 (n / 4)).prod)) := by ring
            _ ≤ 729 * (88 * 9 ^ K) := Nat.mul_le_mul_left 729 h124
            _ = 64152 * 9 ^ K := by ring
        calc 59049 * ((Nat.digits 10 n).prod + (Nat.digits 10 (n / 2)).prod +
                (Nat.digits 10 (n / 4)).prod +
                ∑ q ∈ n.divisors.filter (fun q => 3 ≤ q ∧ q ≠ 4 ∧ q < 10 ^ 7),
                  (Nat.digits 10 (n / q)).prod)
            = 59049 * ((Nat.digits 10 n).prod + (Nat.digits 10 (n / 2)).prod +
                (Nat.digits 10 (n / 4)).prod) +
              59049 * (∑ q ∈ n.divisors.filter (fun q => 3 ≤ q ∧ q ≠ 4 ∧ q < 10 ^ 7),
                (Nat.digits 10 (n / q)).prod) := by ring
          _ ≤ 64152 * 9 ^ K + 2121 * 9 ^ K := Nat.add_le_add h124' htail
          _ = 66273 * 9 ^ K := by ring
      have hfinal :
          59049 * (81000 * ((Nat.digits 10 n).prod + (Nat.digits 10 (n / 2)).prod +
            (Nat.digits 10 (n / 4)).prod +
            ∑ q ∈ n.divisors.filter (fun q => 3 ≤ q ∧ q ≠ 4 ∧ q < 10 ^ 7),
              (Nat.digits 10 (n / q)).prod)) ≤ 59049 * (91894 * 9 ^ K) := by
        calc 59049 * (81000 * ((Nat.digits 10 n).prod + (Nat.digits 10 (n / 2)).prod +
                (Nat.digits 10 (n / 4)).prod +
                ∑ q ∈ n.divisors.filter (fun q => 3 ≤ q ∧ q ≠ 4 ∧ q < 10 ^ 7),
                  (Nat.digits 10 (n / q)).prod))
            = 81000 * (59049 * ((Nat.digits 10 n).prod + (Nat.digits 10 (n / 2)).prod +
                (Nat.digits 10 (n / 4)).prod +
                ∑ q ∈ n.divisors.filter (fun q => 3 ≤ q ∧ q ≠ 4 ∧ q < 10 ^ 7),
                  (Nat.digits 10 (n / q)).prod)) := by ring
          _ ≤ 81000 * (66273 * 9 ^ K) := Nat.mul_le_mul_left 81000 hcomb
          _ ≤ 59049 * (91894 * 9 ^ K) := by
              calc 81000 * (66273 * 9 ^ K)
                  = (81000 * 66273) * 9 ^ K := by ring
                _ ≤ (59049 * 91894) * 9 ^ K := Nat.mul_le_mul_right _ (by norm_num)
                _ = 59049 * (91894 * 9 ^ K) := by ring
      have hbound :
          81000 * ((Nat.digits 10 n).prod + (Nat.digits 10 (n / 2)).prod +
            (Nat.digits 10 (n / 4)).prod +
            ∑ q ∈ n.divisors.filter (fun q => 3 ≤ q ∧ q ≠ 4 ∧ q < 10 ^ 7),
              (Nat.digits 10 (n / q)).prod) ≤ 91894 * 9 ^ K :=
        Nat.le_of_mul_le_mul_left hfinal (by norm_num)
      linarith

end OMA.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R1_H2_R1
