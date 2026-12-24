import OMAReductions.R_mse_3206134_R1_H2_R1_H3_R1
import Mathlib

/-!
Sub-reduction of the wide-step five-coprime palindrome problem `mse-3206134.R1.H2.R1.H3.R1.H4`

In the wide branch `4 * a ≤ ((n - 1) * d - 1) ^ 2` only finitely many triples `(n, a, d)` give a
product below a fixed bound. We remove the six-term products below `10 ^ 22` (`H1`) and the
products of at least seven terms below `10 ^ 25` (`H2`). Both are finite checks. The residual
hypothesis (`H3`) keeps the inherited invariants and adds three facts: the first term is at most
the bound of the wide branch, `9 ∣ P` when `3 ∤ d`, and the leading digit equals the last digit
and lies in `{2, 4, 6, 8}`. The residual is still open: it has no bound on `(n, a, d)`.

Source: https://math.stackexchange.com/questions/3206134
-- Credit: @bigdegenenergy
-/

namespace OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1

open Finset OMA.S_mse_3206134

/-- No wide odd-step progression of six terms has a palindromic product in `[10 ^ 16, 10 ^ 22)`. -/
def H1 : Prop :=
  ∀ a d : ℕ, 1 ≤ a → d % 10 = 5 → a % 5 ≠ 0 →
    4 * a ≤ ((6 - 1) * d - 1) ^ 2 →
    let P := ∏ i ∈ range 6, (a + i * d)
    10 ^ 16 ≤ P → P < 10 ^ 22 → ¬ IsPalindrome P

/-- No wide odd-step progression of at least seven terms has a palindromic product in
`[10 ^ 16, 10 ^ 25)`. -/
def H2 : Prop :=
  ∀ n a d : ℕ, 7 ≤ n → 1 ≤ a → d % 10 = 5 → a % 5 ≠ 0 →
    4 * a ≤ ((n - 1) * d - 1) ^ 2 →
    let P := ∏ i ∈ range n, (a + i * d)
    10 ^ 16 ≤ P → P < 10 ^ 25 → ¬ IsPalindrome P

/-- Residual wide branch: at least 23 digits for six terms, at least 26 digits otherwise. -/
def H3 : Prop :=
  ∀ n a d : ℕ, 6 ≤ n → 1 ≤ a → 1 ≤ d → d % 10 = 5 → a % 5 ≠ 0 →
    4 * a ≤ ((n - 1) * d - 1) ^ 2 →
    let P := ∏ i ∈ range n, (a + i * d)
    10 ^ 22 ≤ P →
    (7 ≤ n → 10 ^ 25 ≤ P) →
    (d % 3 ≠ 0 → 9 ∣ P) →
    P / 10 ^ ((Nat.digits 10 P).length - 1) = P % 10 →
    (P % 10 = 2 ∨ P % 10 = 4 ∨ P % 10 = 6 ∨ P % 10 = 8) →
    2 ^ (∑ m ∈ range n, n / 2 ^ (m + 1)) ∣ P →
    16 ∣ P →
    P % 5 = a ^ n % 5 →
    (2 ∣ n → P % 10 = 4 ∨ P % 10 = 6) →
    (4 ∣ n → P % 10 = 6) →
    (5 ∣ n → P % 25 = a ^ n % 25) →
    (20 ∣ n → P % 100 = 76) →
    (∀ k : ℕ, Nat.ofDigits 10 ((Nat.digits 10 P).reverse.take k) = P % 10 ^ k) →
    (Even (Nat.digits 10 P).length → ∃ i < min n 11, 11 ∣ a + i * d) →
    ¬ IsPalindrome P

/-- Among three consecutive terms with step prime to three, one is a multiple of three. -/
theorem three_hit (b d : ℕ) (hd : d % 3 ≠ 0) :
    3 ∣ (b + 0 * d) * (b + 1 * d) * (b + 2 * d) := by
  have h : 3 ∣ b + 0 * d ∨ 3 ∣ b + 1 * d ∨ 3 ∣ b + 2 * d := by
    have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    have hd' : d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases hb with hb | hb | hb <;> rcases hd' with hd' | hd' <;> omega
  rcases h with h | h | h
  · exact (h.mul_right _).mul_right _
  · exact (h.mul_left _).mul_right _
  · exact h.mul_left _

theorem nine_dvd {n : ℕ} (a d : ℕ) (hn : 6 ≤ n) (hd : d % 3 ≠ 0) :
    9 ∣ ∏ i ∈ range n, (a + i * d) := by
  have h1 := three_hit a d hd
  have h2 := three_hit (a + 3 * d) d hd
  have h6 : ∏ i ∈ range 6, (a + i * d) =
      ((a + 0 * d) * (a + 1 * d) * (a + 2 * d)) *
        ((a + 3 * d + 0 * d) * (a + 3 * d + 1 * d) * (a + 3 * d + 2 * d)) := by
    simp only [prod_range_succ, prod_range_zero]
    ring
  have h9 : 9 ∣ ∏ i ∈ range 6, (a + i * d) := by
    rw [h6]
    exact Nat.mul_dvd_mul h1 h2
  exact h9.trans (prod_dvd_prod_of_subset _ _ _ (range_mono hn))

/-- The leading digit of a positive palindrome is its last digit. -/
theorem leading_eq_last {P : ℕ} (hP : 0 < P) (hpal : IsPalindrome P) :
    P / 10 ^ ((Nat.digits 10 P).length - 1) = P % 10 := by
  have hpos : 0 < (Nat.digits 10 P).length :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hP.ne')
  have hlt : P / 10 ^ ((Nat.digits 10 P).length - 1) < 10 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_succ',
      show (Nat.digits 10 P).length - 1 + 1 = (Nat.digits 10 P).length by omega]
    exact Nat.lt_base_pow_length_digits (by decide)
  have h0 : P % 10 = (Nat.digits 10 P).getD 0 0 := by
    rw [Nat.getD_digits P 0 (by decide), pow_zero, Nat.div_one]
  have h1 : P / 10 ^ ((Nat.digits 10 P).length - 1) =
      (Nat.digits 10 P).getD ((Nat.digits 10 P).length - 1) 0 := by
    rw [Nat.getD_digits P _ (by decide), Nat.mod_eq_of_lt hlt]
  rw [h0, h1, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  unfold IsPalindrome at hpal
  have h := List.getElem_reverse (l := Nat.digits 10 P) (i := 0) (by simpa using hpos)
  simp only [hpal, Nat.sub_zero] at h
  exact h.symm

theorem last_digit_cases {P a n : ℕ} (ha5 : a % 5 ≠ 0) (hp2 : P % 2 = 0)
    (hp5 : P % 5 = a ^ n % 5) : P % 10 = 2 ∨ P % 10 = 4 ∨ P % 10 = 6 ∨ P % 10 = 8 := by
  have hne : a ^ n % 5 ≠ 0 := by
    intro hz
    have hprime : Nat.Prime 5 := by decide
    exact ha5 (Nat.mod_eq_zero_of_dvd (hprime.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero hz)))
  omega

theorem main : H1 → H2 → H3 → OMA.R_mse_3206134_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 h3 n a d hn ha hd hd10 ha5 hwide P hge _ hleg h16 hp2 hp5 hm2 hm4 hm5 hm20
    hpref h11 hpal
  have hP : 0 < P := lt_of_lt_of_le (by positivity) hge
  have h22 : 10 ^ 22 ≤ P := by
    by_contra hc
    by_cases h6 : n = 6
    · subst h6
      exact h1 a d ha hd10 ha5 hwide hge (not_le.mp hc) hpal
    · exact h2 n a d (by omega) ha hd10 ha5 hwide hge
        ((not_le.mp hc).trans (by norm_num)) hpal
  have h25 : 7 ≤ n → 10 ^ 25 ≤ P := by
    intro h7
    by_contra hc
    exact h2 n a d h7 ha hd10 ha5 hwide hge (not_le.mp hc) hpal
  exact h3 n a d hn ha hd hd10 ha5 hwide h22 h25 (nine_dvd a d hn) (leading_eq_last hP hpal)
    (last_digit_cases ha5 hp2 hp5) hleg h16 hp5 hm2 hm4 hm5 hm20 hpref h11 hpal

end OMA.R_mse_3206134_R1_H2_R1_H3_R1_H4_R1
