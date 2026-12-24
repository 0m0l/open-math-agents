import OMAStatements.S_oeis_a024219
import Mathlib

namespace A024219
open OMA.S_oeis_a024219

lemma floor_val (n : ℕ) (hn : 1 ≤ n) (z : ℤ) (c : ℚ) (hc : c = 2 ∨ c = 4)
    (hz : 4 * (z : ℚ) = 3 * (n : ℚ) ^ 2 + n - c) : a n = z := by
  unfold a
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℚ) < 4 * (3 * (n : ℚ) + 2) := by positivity
  rw [Int.floor_eq_iff, le_div_iff₀ hpos, div_lt_iff₀ hpos, show (z : ℚ) = (3 * n ^ 2 + n - c) / 4 by linarith]
  rcases hc with rfl | rfl <;> constructor <;> nlinarith

def cc (n : ℕ) : ℤ := if n % 4 < 2 then 4 else 2

lemma four_a (n : ℕ) (hn : 1 ≤ n) : 4 * a n = 3 * (n : ℤ) ^ 2 + n - cc n := by
  unfold cc
  obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + n % 4 := ⟨n / 4, by omega⟩
  have hr : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize n % 4 = r at hk hr
  interval_cases r
  · rw [floor_val n hn (12 * k ^ 2 + k - 1) 4 (by simp) (by rw [hk]; push_cast; ring), hk]; push_cast; ring
  · rw [floor_val n hn (12 * k ^ 2 + 7 * k) 4 (by simp) (by rw [hk]; push_cast; ring), hk]; push_cast; ring
  · rw [floor_val n hn (12 * k ^ 2 + 13 * k + 3) 2 (by simp) (by rw [hk]; push_cast; ring), hk]; push_cast; ring
  · rw [floor_val n hn (12 * k ^ 2 + 19 * k + 7) 2 (by simp) (by rw [hk]; push_cast; ring), hk]; push_cast; ring

lemma rec_shift (m : ℕ) :
    a (m + 6) - 3 * a (m + 5) + 4 * a (m + 4) - 4 * a (m + 3) + 3 * a (m + 2) - a (m + 1) = 0 := by
  have : cc (m + 6) - 3 * cc (m + 5) + 4 * cc (m + 4) - 4 * cc (m + 3) + 3 * cc (m + 2) - cc (m + 1) = 0 := by
    unfold cc
    split_ifs <;> omega
  have := four_a (m + 6) (by omega)
  have := four_a (m + 5) (by omega)
  have := four_a (m + 4) (by omega)
  have := four_a (m + 3) (by omega)
  have := four_a (m + 2) (by omega)
  have := four_a (m + 1) (by omega)
  push_cast at *
  linarith

end A024219

open PowerSeries OMA.S_oeis_a024219 A024219 in
theorem OMA.solution : type_of% @OMA.S_oeis_a024219.main := by
  have r (m : ℕ) : a (m + 6) = 3 * a (m + 5) - 4 * a (m + 4) + 4 * a (m + 3) - 3 * a (m + 2) + a (m + 1) := by
    linarith [rec_shift m]
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    simpa using rec_shift m
  · simp only [F]
    ring_nf
    ext n
    rcases n with _ | _ | _ | _ | _ | _ | n <;> simp [coeff_mul_X_pow', coeff_X_pow, coeff_X, ← map_ofNat C, coeff_mul_C, coeff_succ_mul_X, coeff_X_pow_mul', coeff_succ_X_mul, coeff_C_mul, -eq_intCast, r] <;> norm_num [a] <;> ring
