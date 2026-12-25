import OMAReductions.R_oeis_a267970_R2_H1_R1
import Mathlib

-- Credit: @pankajarm
open OMA.S_oeis_a267970 Function Finset

theorem OMA.solution : OMA.R_oeis_a267970_R2_H1_R1.H3 := by
  intro s n
  induction n with
  | zero => simp
  | succ n ih =>
    let A := (range n).filter (fun j => 1 < T^[j] s ∧ T^[j] s % 2 = 1)
    let x := T^[n] s
    have hcard : A.card ≤ n := (card_filter_le _ _).trans_eq (card_range _)
    have hn : n ∉ A := by simp [A]
    change s * 5^A.card ≤ x * 2^(n - A.card) at ih
    dsimp only
    rw [range_add_one, filter_insert, Function.iterate_succ_apply']
    by_cases ho : 1 < x ∧ x % 2 = 1
    · have hstep : x * 5 ≤ T x := by
        rw [T, if_neg (by omega), if_pos ho.1]
        omega
      rw [if_pos ho, card_insert_of_notMem hn, Nat.add_sub_add_right, pow_succ, ← mul_assoc]
      refine (Nat.mul_le_mul_right 5 ih).trans ?_
      rw [mul_right_comm]
      exact Nat.mul_le_mul_right _ hstep
    · have hstep : x ≤ T x * 2 := by
        unfold T
        split_ifs <;> omega
      rw [if_neg ho, show n+1-A.card = n-A.card+1 by omega, pow_succ', ← mul_assoc]
      exact ih.trans (Nat.mul_le_mul_right _ hstep)
