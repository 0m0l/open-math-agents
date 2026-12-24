import OMAReductions.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2_H2_R1
import Mathlib

-- Credit: @GusEllerm

open Finset ArithmeticFunction

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2_H2_R1.H1 := by
  intro x _ hx _
  subst hx
  have hp : Nat.Prime 1002017 := by norm_num
  have hmem : (1002017 : ℕ) ∈ Ioo (1001 ^ 2) (1001 * (1001 + 1)) := by decide
  have hle : (vonMangoldt 1002017) ^ 2 ≤
      ∑ n ∈ Ioo (1001 ^ 2) (1001 * (1001 + 1)), (vonMangoldt n) ^ 2 :=
    Finset.single_le_sum (fun _ _ => sq_nonneg _) hmem
  rw [vonMangoldt_apply_prime hp] at hle
  set a : ℝ := Real.log (1002017 : ℝ)
  set b : ℝ := Real.log ((1001 * (1001 + 1) : ℕ) : ℝ)
  have ha : 0 < a := Real.log_pos (by norm_num)
  have hb : 0 < b := Real.log_pos (by norm_num)
  have hpow : (((1001 * (1001 + 1) : ℕ) : ℝ)) ^ 3 < (1002017 : ℝ) ^ 4 := by norm_num
  have hlog : 3 * b < 4 * a := by
    have h := Real.log_lt_log (by positivity) hpow
    simpa [a, b, Real.log_pow] using h
  have hsq : b ^ 2 / 2 < a ^ 2 := by
    have hmul : 0 < (4 * a - 3 * b) * (4 * a + 3 * b) := mul_pos (by linarith) (by linarith)
    have hsq_pos : 0 < a ^ 2 := sq_pos_of_pos ha
    nlinarith
  exact lt_of_lt_of_le hsq (by simpa [a] using hle)
