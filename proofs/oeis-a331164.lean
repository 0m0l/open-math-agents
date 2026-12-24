import OMAStatements.S_oeis_a331164
import Mathlib
open OMA.S_oeis_a331164 Finset Real

theorem OMA.solution : type_of% @OMA.S_oeis_a331164.main := .of_bound (37 / log 2) <| by
  filter_upwards [Filter.eventually_ge_atTop 2] with n h
  have L d : layer n d ⊆ Icc (n/2^d-3) (n/2^d+2) := by
    induction d <;> simp only [layer, pow_succ, ← Nat.div_div_eq_div_mul] <;> grind [children]
  have a := (card_le_card (s := expanded n) (t := (Iic (Nat.log 2 n)).biUnion fun d => Icc (n/2^d-3) (n/2^d+2)) fun m i => by
    simp [expanded] at *
    have ⟨⟨d, _, i⟩, _⟩ := i
    have := L d i
    simp at *
    exact ⟨d, Nat.le_log_of_pow_le (by simp) (Nat.div_pos_iff.1 (by omega)).2, this⟩).trans (card_biUnion_le_card_mul _ _ 6 (by simp; grind))
  have b := sum_le_card_nsmul (expanded n) (card ∘ children) 3 (by grind [children])
  simp at a b
  have s : calls n ≤ 37 * Nat.log 2 n := by grind [calls, Nat.log_pos]
  rify at s
  simp [abs_of_nonneg, log_natCast_nonneg]
  grind [logb, natLog_le_logb n 2]
