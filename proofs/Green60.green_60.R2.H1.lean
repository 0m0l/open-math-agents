import OMAReductions.R_Green60_green_60_R2
import Mathlib

/-! If `n^(k+1) ≤ s^k` with `k ≥ 1`, then `s ≥ n^(1+1/k)`: the `k`-th power of `n^(1+1/k)` is
`n^(k+1)`, and `x ↦ x^k` is monotone on nonnegative reals. -/

open scoped Pointwise in
theorem OMA.solution : OMA.R_Green60_green_60_R2.H1 := by
  unfold OMA.R_Green60_green_60_R2.H1
  rintro ⟨k, hk, h⟩
  refine ⟨1 / (k : ℝ), by positivity, fun A hA h2 => ?_⟩
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hn : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
  have hs : (0 : ℝ) ≤ ((A + A).card : ℝ) := by positivity
  have hp : 0 ≤ (A.card : ℝ) ^ (1 + 1 / (k : ℝ)) := by positivity
  have e : ((A.card : ℝ) ^ (1 + 1 / (k : ℝ))) ^ k = (A.card : ℝ) ^ (k + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn, ← Real.rpow_natCast]
    congr 1
    field_simp
    push_cast
    ring
  have hh : ((A.card : ℝ) ^ (1 + 1 / (k : ℝ))) ^ k ≤ ((A + A).card : ℝ) ^ k := by
    rw [e]; exact_mod_cast h A hA h2
  exact (pow_le_pow_iff_left₀ hp hs hk.ne').mp hh
