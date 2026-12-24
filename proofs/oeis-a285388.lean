import OMAStatements.S_oeis_a285388
import Mathlib

theorem OMA.key_a285388 (N : ℕ) :
    Finset.sum (Finset.range N) (fun k => (Nat.cast (Nat.choose (2 * k) k) : ℚ) / (4 : ℚ) ^ k)
      = 2 * N * (Nat.choose (2 * N) N : ℚ) / 4 ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h := Nat.succ_mul_centralBinom_succ n
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
    have h' : ((n : ℚ) + 1) * (Nat.choose (2 * (n + 1)) (n + 1) : ℚ)
        = 2 * (2 * n + 1) * (Nat.choose (2 * n) n : ℚ) := by exact_mod_cast h
    push_cast
    rw [pow_succ]
    field_simp
    linear_combination (-2 : ℚ) * h'

theorem OMA.solution : type_of% @OMA.S_oeis_a285388.main := by
  intro n hn
  unfold OMA.S_oeis_a285388.sumA
  rw [OMA.key_a285388]
  obtain ⟨m, hm⟩ : ∃ m, 2 * n ^ 2 = m + 1 := ⟨2 * n ^ 2 - 1, by
    have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
    omega⟩
  have h4 : (4 : ℚ) ^ (n ^ 2) = 2 ^ (2 * n ^ 2) := by
    rw [pow_mul]; norm_num
  rw [h4, hm, Nat.add_sub_cancel, pow_succ]
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  push_cast
  field_simp
  ring
