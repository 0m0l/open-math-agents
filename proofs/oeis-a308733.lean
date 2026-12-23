import OMAStatements.S_oeis_a308733
import Mathlib

/-
One shift lemma K for sums of w p * g (n - d p) over p up to n / d gives the recurrences of pairs,
triples, the unweighted count U and weight; R turns each recurrence into a factor (1 - X^d) of the
generating function, chained down to mk 1 * (1 - X) = 1. Comparing coefficients of the expanded
series identity gives the recurrence.
-/

open OMA.S_oeis_a308733 PowerSeries

open Finset (range)

theorem OMA.solution : type_of% @OMA.S_oeis_a308733.main := by
  have K : ∀ d (w g : ℕ → ℤ) n, 0 < d → ∑ p ∈ range (n / d + 1), w p * g (n - d * p) =
      w 0 * g n + if d ≤ n then ∑ p ∈ range ((n - d) / d + 1), w (p + 1) * g (n - d - d * p) else 0 := by
    intro d w g n hd
    split_ifs
    · rw [Nat.div_eq_sub_div hd ‹_›, Finset.sum_range_succ', add_comm]; simp [mul_add_one, Nat.sub_sub, add_comm]
    · simp_all [Nat.div_eq_of_lt]
  have R : ∀ d (f g : ℕ → ℤ) Q, mk g * Q = 1 → (∀ n, f n = g n + if d ≤ n then f (n - d) else 0) → mk f * ((1 - X ^ d) * Q) = 1 :=
    fun d f g Q e h => by rw [← mul_assoc]; convert e using 2; ext n; simp [mul_sub, coeff_mul_X_pow', h n]
  let U : ℕ → ℤ := fun m => ∑ p ∈ range (m / 4 + 1), triples (m - 4 * p)
  have E : ∀ n, U n = triples n + if 4 ≤ n then U (n - 4) else 0 := fun n => by
    simpa [U] using K 4 (fun _ => 1) triples n four_pos
  set f := mk a
  have h : f - f * X ^ 1 - f * X ^ 2 - f * X ^ 4 + (f + f + f) * X ^ 5 + f * X ^ 6 - f * X ^ 8 - (f + f + f) * X ^ 9 + f * X ^ 10 + f * X ^ 12 + f * X ^ 13 - f * X ^ 14 = X ^ 4 := by
    rw [show f = mk weight * X ^ 4 by ext n; simp [f, a, coeff_mul_X_pow']]
    linear_combination X ^ 4 * R 4 weight U _ (R 4 U triples _ (R 3 triples pairs _ (R 2 pairs 1 _ (mk_one_mul_one_sub_eq_one ℤ)
      fun n => by simp [pairs]; split_ifs <;> omega) fun n => by simpa [triples] using K 3 (fun _ => 1) pairs n three_pos) E) fun n => by
      rw [weight, K 4 _ _ _ four_pos, E]
      split_ifs <;> simp [weight, add_mul, Finset.sum_add_distrib, U]; ring
  use by linear_combination h
  intro n _
  have c := congrArg (coeff n) h
  simp (disch := omega) only [f, map_add, map_sub, coeff_X_pow, coeff_mul_X_pow', coeff_mk, if_pos, if_neg] at c
  linarith
