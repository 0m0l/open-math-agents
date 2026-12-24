import OMAStatements.S_oeis_a053824
import Mathlib

open OMA.S_oeis_a053824 in
theorem OMA.solution : type_of% @OMA.S_oeis_a053824.main := by
  have step (n : ℕ) : a n = n % 5 + a (n / 5) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · unfold a
      rw [Nat.digits_def' (by decide) h, List.sum_cons]
  have L (k j : ℕ) (h : j < 4 * 5 ^ k) : a (5 ^ k + j) = 1 + a j := by
    induction k generalizing j with
    | zero =>
      norm_num at h
      interval_cases j <;> decide
    | succ k ih =>
      rw [pow_succ] at h ⊢
      rw [step, show (5 ^ k * 5 + j) % 5 = j % 5 by omega,
        show (5 ^ k * 5 + j) / 5 = 5 ^ k + j / 5 by omega, ih _ (by omega)]
      have := step j
      omega
  refine ⟨fun k j h => ?_, fun n _ => ⟨n, fun k hk => ?_⟩⟩
  · unfold rowEntry
    rw [L k j h, L (k+1) j (by rw [pow_succ]; omega)]
  · have := Nat.lt_pow_self (n := k) (show 1 < 5 by decide)
    exact ⟨by omega, L k _ (by omega)⟩
