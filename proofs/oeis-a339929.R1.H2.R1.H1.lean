import OMAReductions.R_oeis_a339929_R1_H2_R1
import Mathlib

/-!
# oeis-a339929.R1.H2.R1.H1: integer ratio bounds give the real ratio limit

Given `ε > 0` take `k + 1 > 1 / ε` and the threshold for `k + 1` (at least `1`, so `a n > 0`):
`(k+1) a(n+1) ≤ (k+2) a n` and `(k+1) a n ≤ (k+2) a(n+1)` give
`1 - ε ≤ a(n+1) / a n ≤ 1 + ε`.
-/

open OMA.S_oeis_a339929 in
theorem OMA.solution : OMA.R_oeis_a339929_R1_H2_R1.H1 := by
  intro hA ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  obtain ⟨B, hB⟩ := hA (k + 1) (by omega)
  refine ⟨max B 1, fun n h1 h2 => ?_⟩
  obtain ⟨u, v⟩ := hB n (le_of_max_le_left h1) (le_of_max_le_left h2)
  have hpos : 0 < a n := by have := le_of_max_le_right h1; omega
  generalize a n = x at u v hpos ⊢
  generalize a (n + 1) = y at u v ⊢
  have ha : (0 : ℝ) < x := by exact_mod_cast hpos
  have u' : ((k : ℝ) + 1) * y ≤ ((k : ℝ) + 1 + 1) * x := by exact_mod_cast u
  have v' : ((k : ℝ) + 1) * x ≤ ((k : ℝ) + 1 + 1) * y := by exact_mod_cast v
  have h1' : 1 < ε * ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ hε] at hk
    nlinarith
  have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ ha]
    nlinarith [mul_nonneg (sub_nonneg.2 h1'.le) ha.le]
  · rw [sub_le_iff_le_add, div_le_iff₀ ha]
    nlinarith [mul_nonneg (sub_nonneg.2 h1'.le) ha.le]
