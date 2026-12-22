import OMAStatements.S_oeis_a127800
import Mathlib

open OMA.S_oeis_a127800

theorem OMA.solution : type_of% @OMA.S_oeis_a127800.main := by
  intro r h
  have Q (t : ℕ) : prefixSum r (t + 1) = 2 * Nat.log 2 (t + 1) + 1 := by
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      have := h t
      rcases t with _ | t
      · simp [prefixSum] at this ⊢
        linarith
      · rw [show (t + 2) / 2 = t / 2 + 1 by omega, ih (t / 2) (by omega), if_neg (by omega)] at this
        rw [Nat.log_of_one_lt_of_le (by norm_num) (by omega), show (t + 2) / 2 = t / 2 + 1 by omega]
        push_cast
        linarith
  refine ⟨by simpa [prefixSum] using Q 0, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hr : r (m + 1) = 2 * ((Nat.log 2 (m + 2) : ℚ) - Nat.log 2 (m + 1)) := by
    have := Q (m + 1)
    rw [prefixSum, Q] at this
    linarith
  constructor
  · rintro ⟨_ | k, hk⟩
    · omega
    rw [hr, hk, Nat.log_pow (by norm_num), Nat.log_eq_of_pow_le_of_lt_pow (m := k)] <;> rw [pow_succ] at * <;>
      norm_num <;> omega
  · intro hk
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (m + 1)
    have : m + 2 ≠ 2 ^ (Nat.log 2 (m + 1) + 1) := fun e => hk ⟨_, e⟩
    rw [hr, Nat.log_eq_of_pow_le_of_lt_pow (m := Nat.log 2 (m + 1)) ((Nat.pow_log_le_self 2 (by omega)).trans (by omega))
      (by omega)]
    simp
