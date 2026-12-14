import OMAReductions.R_oeis_a014201_R1_H2_R1
import Mathlib

-- Step oeis-a014201.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a014201.R1.H2.R1

/-!
Bridge to a big-O bound. Given `ε > 0`, take `k = ⌈1 / ε⌉ + 1`, so `1 / k < ε`. For
`n ≥ max N 1`, taking `(4 k)`-th roots in `Y ^ (4 k) ≤ n ^ (k + 4)` (with `Y` the absolute error)
gives `Y ≤ n ^ (1 / 4 + 1 / k) ≤ n ^ (1 / 4 + ε)`.
-/

open Asymptotics Filter OMA.S_oeis_a014201 in
theorem OMA.solution : OMA.R_oeis_a014201_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a014201_R1_H2_R1.H1
  intro h ε hε _
  set k : ℕ := ⌈1 / ε⌉₊ + 1 with hkdef
  have hkpos : (0 : ℝ) < k := by rw [hkdef]; positivity
  have hk : 1 / ε < (k : ℝ) := by
    rw [hkdef]; push_cast; linarith [Nat.le_ceil (1 / ε)]
  have hinv : 1 / (k : ℝ) ≤ ε := by
    rw [div_le_iff₀ hkpos]
    rw [div_lt_iff₀ hε] at hk
    linarith
  obtain ⟨N, hN⟩ := h k (by omega)
  apply IsBigO.of_bound 1
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have h1 := hN n (le_of_max_le_left hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_of_max_le_right hn)
  set Y : ℝ := |(a n : ℝ) - 2 * (Real.pi / Real.sqrt 3) * n| with hY
  have hY0 : 0 ≤ Y := abs_nonneg _
  have hB : (0 : ℝ) < ((4 * k : ℕ) : ℝ) := by push_cast; positivity
  have hroot : (Y ^ (4 * k)) ^ (1 / ((4 * k : ℕ) : ℝ)) ≤
      ((n : ℝ) ^ (k + 4)) ^ (1 / ((4 * k : ℕ) : ℝ)) :=
    Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have hr1 : (Y ^ (4 * k)) ^ (1 / ((4 * k : ℕ) : ℝ)) = Y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0, mul_one_div_cancel hB.ne', Real.rpow_one]
  have hr2 : ((n : ℝ) ^ (k + 4)) ^ (1 / ((4 * k : ℕ) : ℝ)) =
      (n : ℝ) ^ ((1 : ℝ) / 4 + 1 / (k : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    field_simp
  rw [hr1, hr2] at hroot
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), one_mul]
  calc Y ≤ (n : ℝ) ^ ((1 : ℝ) / 4 + 1 / (k : ℝ)) := hroot
    _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4 + ε) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
