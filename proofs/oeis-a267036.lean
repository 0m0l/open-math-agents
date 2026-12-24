import OMAStatements.S_oeis_a267036
import Mathlib

open OMA.S_oeis_a267036 PowerSeries Finset

lemma S (t : ℕ) (i : ℤ) : state t i = decide (i = -t ↔ t % 2 = 0) := by
  have e : ∀ l c r, eca 85 l c r = !r := by decide
  induction t generalizing i <;> rw [Bool.eq_iff_iff, state] <;> simp [*] <;> omega

lemma G (m : ℕ) : ∑ k ∈ range m, (2 : ℤ) ^ (m - (k + 1)) = 2 ^ m - 1 := by
  induction m <;> simp [sum_range_succ', pow_succ, *] <;> ring

lemma K (n : ℕ) : 2 * (a n : ℤ) = (-1) ^ n - 1 + 2 * 4 ^ n := by
  rw [a, sum_range_succ', neg_one_pow_eq_pow_mod_two]
  obtain h | h := n.mod_two_eq_zero_or_one <;>
    simp [S, h, G, pow_mul, Nat.cast_add_one_ne_zero] <;> ring

lemma R (n : ℕ) (hn : 2 < n) : (a n : ℤ) = 4 * a (n - 1) + a (n - 2) - 4 * a (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have := K m; have := K (m + 1); have := K (m + 2); have := K (m + 3)
  simp [pow_add] at *
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a267036.main := by
  refine ⟨K, R, ?_⟩
  rw [← sub_eq_zero, show ∀ F : ℤ⟦X⟧, F * ((1 - X) * (1 + X) * (1 - 4 * X)) - (1 - X + 3 * X ^ 2) =
    F - (4 : ℤ) • (F * X ^ 1 - F * X ^ 3) - F * X ^ 2 - (X ^ 0 - X ^ 1) - (3 : ℤ) • X ^ 2 by intro; ring]
  ext n
  simp only [map_sub, map_zsmul, coeff_mul_X_pow', coeff_mk, coeff_X_pow, smul_eq_mul, map_zero]
  obtain h | h := lt_or_ge 2 n
  · have := R n h
    split_ifs <;> omega
  · interval_cases n <;> decide
