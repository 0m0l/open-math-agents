import OMAStatements.S_arxiv_2501_00716
import Mathlib

namespace OMA.P_arxiv_2501_00716

open Polynomial
open OMA.S_arxiv_2501_00716

lemma hxi_succ_eq (n : ℕ) :
    hxi (n + 1) = (X * derivative (hxi n) - derivative (hxi n)) * X ^ 2 := by
  rw [hxi]; ring

lemma coeff_succ_lt (n k : ℕ) (hk : k < 2) : (hxi (n + 1)).coeff k = 0 := by
  rw [hxi_succ_eq, coeff_mul_X_pow', if_neg (by omega)]

lemma coeff_succ_add_two (n m : ℕ) :
    (hxi (n + 1)).coeff (m + 2) =
      (m : ℤ) * (hxi n).coeff m - ((m : ℤ) + 1) * (hxi n).coeff (m + 1) := by
  rw [hxi_succ_eq, coeff_mul_X_pow, coeff_sub, coeff_derivative]
  rcases m with _ | j
  · simp
  · rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

lemma coeff_zero_hxi (k : ℕ) : (hxi 0).coeff k = if k = 1 then 1 else if k = 0 then -1 else 0 := by
  rw [hxi, coeff_sub, coeff_X, coeff_one]
  rcases k with _ | _ | k <;> simp

lemma high_zero : ∀ n k : ℕ, 2 * n + 1 < k → (hxi n).coeff k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    rw [coeff_zero_hxi, if_neg (by omega), if_neg (by omega)]
  | succ n ih =>
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [coeff_succ_add_two, ih m (by omega), ih (m + 1) (by omega)]
    ring

lemma lead : ∀ n : ℕ, (hxi n).coeff (2 * n + 1) = ((2 * n - 1).doubleFactorial : ℤ) := by
  intro n
  induction n with
  | zero => rw [coeff_zero_hxi]; simp
  | succ n ih =>
    have h1 : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by ring
    rw [h1, coeff_succ_add_two, ih, high_zero n (2 * n + 1 + 1) (by omega)]
    have h2 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    rw [h2]
    rcases n with _ | n
    · simp
    · have h3 : 2 * (n + 1) + 1 = (2 * (n + 1) - 1) + 2 := by omega
      rw [h3, Nat.doubleFactorial_add_two]
      have h4 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
      rw [h4]
      push_cast
      ring

lemma second : ∀ n : ℕ, 1 ≤ n → 3 * (hxi n).coeff (2 * n) = -((2 * n + 1).doubleFactorial : ℤ) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show 2 * 1 = 0 + 2 from rfl, coeff_succ_add_two, coeff_zero_hxi, coeff_zero_hxi]
    simp [Nat.doubleFactorial]
  | succ n hn ih =>
    have h1 : 2 * (n + 1) = 2 * n + 2 := by ring
    rw [h1, coeff_succ_add_two, lead]
    have h2 : (2 * n + 2 + 1) = (2 * n + 1) + 2 := by ring
    rw [h2, Nat.doubleFactorial_add_two]
    have h3 : 2 * n + 1 = (2 * n - 1) + 2 := by omega
    have e : ((2 * n + 1).doubleFactorial : ℤ) = (2 * n + 1) * ((2 * n - 1).doubleFactorial : ℤ) := by
      rw [h3, Nat.doubleFactorial_add_two]
      push_cast [Nat.cast_sub (show 1 ≤ 2 * n by omega)]
      ring
    have ih' := ih
    rw [e] at ih'
    push_cast
    rw [e]
    linear_combination (2 * (n : ℤ)) * ih'

lemma low_zero : ∀ n k : ℕ, k ≤ n + 1 → (hxi (n + 1)).coeff k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    exact coeff_succ_lt 0 k (by omega)
  | succ n ih =>
    intro k hk
    rcases Nat.lt_or_ge k 2 with h | h
    · exact coeff_succ_lt _ k h
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      rw [coeff_succ_add_two, ih m (by omega), ih (m + 1) (by omega)]
      ring

lemma low : ∀ n : ℕ, (hxi n).coeff (n + 1) = (-1) ^ n * (n.factorial : ℤ) := by
  intro n
  induction n with
  | zero => rw [coeff_zero_hxi]; simp
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 from rfl, coeff_succ_add_two, ih]
    have hz : (n : ℤ) * (hxi n).coeff n = 0 := by
      rcases n with _ | n
      · simp
      · rw [low_zero n (n + 1) le_rfl]; ring
    rw [hz, Nat.factorial_succ]
    push_cast
    ring

theorem solution_main : type_of% @OMA.S_arxiv_2501_00716.main := by
  intro n hn
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  refine ⟨?_, lead (p + 1), second (p + 1) hn, low (p + 1), ?_, ?_⟩
  · apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      exact high_zero _ k (by exact_mod_cast hk)
    · rw [lead]
      exact_mod_cast (Nat.doubleFactorial_pos _).ne'
  · intro k hk
    exact low_zero p k hk
  · intro _
    rw [show p + 1 + 2 = (p + 1) + 2 from rfl, coeff_succ_add_two, low p,
      show p + 1 - 1 = p from rfl, Nat.factorial_succ]
    push_cast
    ring

end OMA.P_arxiv_2501_00716

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_00716.main :=
  OMA.P_arxiv_2501_00716.solution_main
