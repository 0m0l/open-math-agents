import OMAStatements.S_arxiv_2306_07911
import Mathlib

open Nat

private lemma factorial_mul_centralBinom (n : ℕ) :
    n ! * centralBinom n = (2 * n - 1)‼ * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcb := succ_mul_centralBinom_succ n
    have hdf : (2 * (n + 1) - 1)‼ = (2 * n + 1) * (2 * n - 1)‼ := by
      cases n with
      | zero => simp
      | succ m =>
        have h1 : 2 * (m + 1 + 1) - 1 = (2 * (m + 1) - 1) + 2 := by omega
        have h2 : 2 * (m + 1) - 1 + 2 = 2 * (m + 1) + 1 := by omega
        rw [h1, doubleFactorial_add_two, h2]
    calc
      (n + 1)! * centralBinom (n + 1)
        = n ! * ((n + 1) * centralBinom (n + 1)) := by
          rw [factorial_succ]; ring
      _ = n ! * (2 * (2 * n + 1) * centralBinom n) := by
          rw [hcb]
      _ = 2 * (2 * n + 1) * (n ! * centralBinom n) := by ring
      _ = 2 * (2 * n + 1) * ((2 * n - 1)‼ * 2 ^ n) := by rw [ih]
      _ = (2 * (n + 1) - 1)‼ * 2 ^ (n + 1) := by
          rw [hdf, pow_succ]; ring

private lemma factorial_mul_catalan (n : ℕ) (hn : 1 ≤ n) :
    n ! * catalan (n - 1) = (2 * n - 3)‼ * 2 ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [add_tsub_cancel_right]
    have hc : (m + 1) * catalan m = centralBinom m := by
      rw [catalan_eq_centralBinom_div]
      exact Nat.mul_div_cancel' (succ_dvd_centralBinom m)
    have h2 : 2 * (m + 1) - 3 = 2 * m - 1 := by omega
    calc
      (m + 1)! * catalan m = m ! * ((m + 1) * catalan m) := by rw [factorial_succ]; ring
      _ = m ! * centralBinom m := by rw [hc]
      _ = (2 * m - 1)‼ * 2 ^ m := factorial_mul_centralBinom m
      _ = (2 * (m + 1) - 3)‼ * 2 ^ m := by rw [h2]

private lemma doubleFactorial_pos_local (n : ℕ) : 0 < n‼ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      rw [doubleFactorial_add_two]
      exact Nat.mul_pos (by omega) (ih k (by omega))

private lemma num_eq_prod_mul_denom (k m : ℕ) (hk : 1 ≤ k) :
    (4 * k + 2 * m - 3)‼ * 2 ^ (2 * k + m - 1) =
      (∏ i ∈ Finset.range m, 2 * (4 * k - 1 + 2 * i)) *
        ((2 * k)! * catalan (2 * k - 1)) := by
  induction m with
  | zero =>
    simp only [mul_zero, add_zero, Finset.range_zero, Finset.prod_empty, one_mul]
    have hk2 : 1 ≤ 2 * k := by omega
    have hcat := factorial_mul_catalan (2 * k) hk2
    have h1 : 2 * (2 * k) - 3 = 4 * k - 3 := by omega
    rw [h1] at hcat
    exact hcat.symm
  | succ m ih =>
    have h1 : 4 * k + 2 * (m + 1) - 3 = (4 * k + 2 * m - 3) + 2 := by omega
    have h2 : 2 * k + (m + 1) - 1 = (2 * k + m - 1) + 1 := by omega
    have h3 : 4 * k + 2 * m - 3 + 2 = 4 * k - 1 + 2 * m := by omega
    rw [h1, doubleFactorial_add_two, h2, pow_succ, h3]
    calc
      (4 * k - 1 + 2 * m) * (4 * k + 2 * m - 3)‼ * (2 ^ (2 * k + m - 1) * 2)
        = (2 * (4 * k - 1 + 2 * m)) * ((4 * k + 2 * m - 3)‼ * 2 ^ (2 * k + m - 1)) := by
          ring
      _ = (2 * (4 * k - 1 + 2 * m)) *
            ((∏ i ∈ Finset.range m, 2 * (4 * k - 1 + 2 * i)) *
              ((2 * k)! * catalan (2 * k - 1))) := by rw [ih]
      _ = (∏ i ∈ Finset.range (m + 1), 2 * (4 * k - 1 + 2 * i)) *
            ((2 * k)! * catalan (2 * k - 1)) := by
          rw [Finset.prod_range_succ]; ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_07911.main := by
  intro k m hkm
  by_cases hk : k = 0
  · subst hk
    have hm : 1 ≤ m := by omega
    simp only [OMA.S_arxiv_2306_07911.attachmentCount, if_pos rfl, mul_zero, zero_add,
      factorial_zero, zero_tsub, catalan_zero, mul_one, Nat.div_one]
    exact factorial_mul_catalan m hm
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    simp only [OMA.S_arxiv_2306_07911.attachmentCount, if_neg hk]
    rw [num_eq_prod_mul_denom k m hk1]
    have hden : 0 < (2 * k)! * catalan (2 * k - 1) := by
      rw [factorial_mul_catalan (2 * k) (by omega)]
      exact Nat.mul_pos (doubleFactorial_pos_local _) (by positivity)
    exact (Nat.mul_div_cancel _ hden).symm
