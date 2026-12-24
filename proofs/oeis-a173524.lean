import OMAStatements.S_oeis_a173524
import Mathlib

open OMA.S_oeis_a173524 in
theorem OMA.solution : type_of% @OMA.S_oeis_a173524.main := by
  have step (n : ℕ) : A053737 n = n % 4 + A053737 (n / 4) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · unfold A053737
      rw [Nat.digits_def' (by decide) h, List.sum_cons]
  have L (k j : ℕ) (h : j < 3 * 4 ^ k) : A053737 (4 ^ k + j) = 1 + A053737 j := by
    induction k generalizing j with
    | zero =>
      norm_num at h
      interval_cases j <;> decide
    | succ k ih =>
      rw [pow_succ] at h ⊢
      rw [step, show (4 ^ k * 4 + j) % 4 = j % 4 by omega,
        show (4 ^ k * 4 + j) / 4 = 4 ^ k + j / 4 by omega, ih _ (by omega)]
      have := step j
      omega
  have A (n : ℕ) : a (n+1) = 1 + A053737 n := by
    have := Nat.lt_pow_self (n := n+1) (show 1 < 4 by decide)
    rw [a, Nat.add_succ_sub_one, L _ _ (by omega)]
  refine ⟨fun n hn => ⟨n, fun k hk => ?_⟩, fun k j h => ?_, by decide, fun i j hj => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := Nat.lt_pow_self (n := k) (show 1 < 4 by decide)
    rw [A, Nat.add_succ_sub_one, L _ _ (by omega)]
  · rw [rowEntry, A, L k j h]
  · rw [A, A, step (4*i+j), show (4*i+j)/4=i by omega]
    omega
