import OMAStatements.S_mo_432947
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_432947.main := by
  have b (k : ℕ) : (k + 1) * Nat.centralBinom k ^ 2 ≤ 16 ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine Nat.le_of_mul_le_mul_left (c := (k + 1) ^ 2) ?_ (by positivity)
      calc _ = (k + 2) * ((k + 1) * Nat.centralBinom (k + 1)) ^ 2 := by ring
        _ ≤ 16 * (k + 1) ^ 2 * ((k + 1) * Nat.centralBinom k ^ 2) := by
          rw [Nat.succ_mul_centralBinom_succ k]
          exact Nat.le.intro (k := Nat.centralBinom k ^ 2 * (12 * k + 8)) (by ring)
        _ ≤ 16 * (k + 1) ^ 2 * 16 ^ k := by gcongr
        _ = _ := by ring
  have s := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine s.of_nonneg_of_le (fun k => by positivity) fun k => ?_
  have := pow_le_pow_left₀ (by positivity) (Nat.cast_le (α := ℝ).2 (b k)) 2
  push_cast at *
  rw [Nat.centralBinom_eq_two_mul_choose] at this
  rw [div_le_div_iff₀ (by positivity) (by positivity), show (256 : ℝ) ^ k = (16 ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  linarith
