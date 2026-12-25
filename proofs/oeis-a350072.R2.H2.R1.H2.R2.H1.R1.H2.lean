import OMAReductions.R_oeis_a350072_R2_H2_R1_H2_R2_H1_R1
import Mathlib

/-! A350072, Case A after @aiandcivilization #293399. Geometric sum bounds and the finite base cutoff. -/
-- Credit: @pankajarm

open Finset ArithmeticFunction

private theorem geom_strict_upper (P n : ℕ) (hP : 0 < P) :
    (∑ j ∈ range (n+3), P^j) < (P+1)^(n+2) := by
  induction n with
  | zero =>
    norm_num [sum_range_succ]
    nlinarith
  | succ n ih =>
    rw [show n.succ+3 = n+3+1 by omega, sum_range_succ,
      show n.succ+2 = n+2+1 by omega, pow_succ (P+1), mul_add, mul_one, add_comm]
    exact add_lt_add_of_le_of_lt
      (by rw [show n+3 = n+2+1 by omega, pow_succ]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)) ih

theorem growth : ∀ t P s a b : ℕ, 3 ≤ t → t ≤ P → P < s → s ≤ 2*P → a ≤ 1 →
    (∑ j ∈ Finset.range t, P ^ j) = t ^ a * s ^ b →
    b ≤ t-2 ∧ P < t * 2^(t-2) := by
  intro t P s a b ht hP hs hgap ha he
  have pp : 0 < P := by omega
  have sp : 0 < s := by omega
  have upper : t ^ a * s ^ b < (P+1)^(t-1) := by
    rw [← he]
    simpa only [show t-2-1+3 = t by omega, show t-2-1+2 = t-1 by omega] using
      geom_strict_upper P (t-2-1) pp
  have hb : b ≤ t-2 := by
    by_contra! bad
    have h : (P+1)^(t-1) ≤ t^a * s^b := calc
      _ ≤ s^(t-1) := Nat.pow_le_pow_left hs _
      _ ≤ s^b := Nat.pow_le_pow_right sp (by omega)
      _ ≤ t^a * s^b := le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_pow _ _ (by omega))
    exact (not_lt_of_ge h) upper
  refine ⟨hb, ?_⟩
  have rest : 0 < ∑ j ∈ range (t-1), P^j := by
    apply sum_pos
    · exact fun j _ => pow_pos pp j
    · exact ⟨0, mem_range.mpr (by omega)⟩
  have bound : P * P^(t-2) < (t * 2^(t-2)) * P^(t-2) := calc
    _ = P^(t-1) := by rw [← pow_succ', show t-2+1 = t-1 by omega]
    _ < ∑ j ∈ range t, P^j := by
      conv_rhs => rw [show t = t-1+1 by omega, sum_range_succ]
      exact lt_add_of_pos_left _ rest
    _ = t^a * s^b := he
    _ ≤ t * (2*P)^(t-2) := Nat.mul_le_mul
      (by simpa using Nat.pow_le_pow_right (show 0 < t by omega) ha)
      ((Nat.pow_le_pow_right sp hb).trans (Nat.pow_le_pow_left hgap _))
    _ = _ := by rw [mul_pow, mul_assoc]
  exact lt_of_mul_lt_mul_right bound (Nat.zero_le _)

theorem OMA.solution : OMA.R_oeis_a350072_R2_H2_R1_H2_R2_H1_R1.H2 :=
  growth
