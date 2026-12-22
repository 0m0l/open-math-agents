-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H3_R1_H1_R1
import Mathlib
open Finset in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R4_H3_R1_H1_R1.H1 := by
  intro S K
  constructor
  · simpa using le_sum_condensed' (f := fun n : ℕ => (1:ℚ)/n) (fun m n h k => by gcongr) K
  induction K with
  | zero => simp
  | succ K h =>
    rw [sum_range_succ, sum_filter, ← sum_Ico_consecutive _ Nat.one_le_two_pow (Nat.pow_le_pow_right two_pos K.le_succ), ← sum_filter, mul_add]
    apply add_le_add h
    rw [card_filter, Nat.cast_sum, sum_div, mul_sum]
    refine sum_le_sum fun n hn => ?_
    have ⟨a, b⟩ := mem_Ico.1 hn
    have : (n:ℚ) ≤ 2^K*2 := by exact_mod_cast b.le
    have : (0:ℚ) < n := by exact_mod_cast (Nat.two_pow_pos K).trans_le a
    have : 1/(2:ℚ)^K ≤ 2*(1/n) := by field_simp; assumption
    split_ifs <;> simp_all
