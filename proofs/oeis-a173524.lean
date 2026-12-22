import OMAStatements.S_oeis_a173524
import Mathlib

open OMA.S_oeis_a173524 in
theorem OMA.solution : type_of% @OMA.S_oeis_a173524.main := by
  have L (k r d : ℕ) (h : r < 4 ^ k) (hd4 : d < 4) : A053737 (r + 4 ^ k * d) = d + A053737 r := by
    rcases d.eq_zero_or_pos with rfl | hd
    · simp
    have e := Nat.digits_append_zeroes_append_digits (n := r) (m := d)
      (k := k - (Nat.digits 4 r).length) (show 1 < 4 by norm_num) hd
    rw [Nat.add_sub_cancel' ((Nat.digits_length_le_iff (by norm_num) _).2 h)] at e
    rw [A053737, A053737, ← e, Nat.digits_of_lt 4 d hd.ne' hd4]
    simp [add_comm]
  have A (n : ℕ) : a (n + 1) = 1 + A053737 n := by
    rw [a, show 4 ^ (n + 1) + (n + 1) - 1 = n + 4 ^ (n + 1) * 1 by omega]
    exact L _ n 1 ((Nat.lt_succ_self n).trans (Nat.lt_pow_self (by norm_num))) (by norm_num)
  refine ⟨fun n hn => ⟨n, fun k hk => ?_⟩, fun k j h => ?_, by simp [A, A053737], fun i j hj => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := Nat.lt_pow_self (n := k) (show 1 < 4 by norm_num)
    rw [A, show 4 ^ k + (m + 1) - 1 = m + 4 ^ k * 1 by omega]
    exact L k m 1 (by omega) (by norm_num)
  · obtain ⟨d, r, hr, rfl⟩ : ∃ d r, r < 4 ^ k ∧ j = r + 4 ^ k * d :=
      ⟨_, _, Nat.mod_lt j (by positivity), (Nat.mod_add_div _ _).symm⟩
    have := Nat.lt_of_mul_lt_mul_left (a := 4 ^ k) (by omega : 4 ^ k * d < 4 ^ k * 3)
    rw [A, rowEntry, show 4 ^ k + (r + 4 ^ k * d) = r + 4 ^ k * (d + 1) by ring,
      L k r d hr (by omega), L k r (d + 1) hr (by omega)]
    ring
  · by_cases h0 : j = 0 ∧ i = 0
    · simp [h0]
    rw [A, A, A053737, A053737, add_comm (4 * i), Nat.digits_add 4 (by norm_num) j i hj (not_and_or.1 h0),
      List.sum_cons]
    ring
