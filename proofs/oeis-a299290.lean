import OMAStatements.S_oeis_a299290
import Mathlib

-- Same argument as the merged proof by @Masquer, with one parity-uniform closed form.

open OMA.S_oeis_a299290 PowerSeries

theorem layers (r m : ℕ) : interiorLayers r m = 4 * (r : ℚ) * m - m * (m + 1) := by
  unfold interiorLayers
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem closed (n : ℕ) : a n = (21 + 3 * (-1) ^ n + 68 * n + 78 * n ^ 2 + 52 * n ^ 3) / 24 := by
  induction n with
  | zero => norm_num [a, shell]
  | succ n ih =>
    rw [a, Finset.sum_range_succ, ← a, ih, shell, layers]
    obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [show (2 * t + 1) / 2 = t by omega, show (2 * t + 2) / 2 = t + 1 by omega]
      push_cast; simp [pow_succ, pow_mul]; ring
    · rw [show (2 * t + 1 + 1) / 2 = t + 1 by omega, show (2 * t + 1 + 2) / 2 = t + 1 by omega]
      push_cast; simp [pow_succ, pow_mul]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a299290.main := by
  refine ⟨?_, fun n h => by rw [closed, h.neg_one_pow]; ring,
    fun n h => by rw [closed, h.neg_one_pow]; ring, fun n hn => ?_⟩
  · show mk a * ((1 - X) ^ 4 * (1 + X)) = (1 + 6 * X + 12 * X ^ 2 + 6 * X ^ 3 + X ^ 4 : PowerSeries ℚ)
    rw [show mk a * ((1 - X) ^ 4 * (1 + X)) = mk a - C 3 * (mk a * X ^ 1) + C 2 * (mk a * X ^ 2)
      + C 2 * (mk a * X ^ 3) - C 3 * (mk a * X ^ 4) + mk a * X ^ 5 by simp only [map_ofNat]; ring,
      show (1 + 6 * X + 12 * X ^ 2 + 6 * X ^ 3 + X ^ 4 : PowerSeries ℚ) = 1 + C 6 * X ^ 1
      + C 12 * X ^ 2 + C 6 * X ^ 3 + X ^ 4 by simp only [map_ofNat]; ring]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_one, coeff_mk]
    rcases lt_or_ge n 5 with h | h
    · interval_cases n <;> norm_num [closed]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      simp [closed, pow_succ]
      ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [closed, pow_succ]
    ring
