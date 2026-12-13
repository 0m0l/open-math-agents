import OMAReductions.R_OeisA237578_conjecture_3_R1_H2_R1
import Mathlib

/-!
# Step `OeisA237578.conjecture_3.R1.H2.R1.H1`

`(k - 3)^2 < 9 n` in `ℕ` gives `k < 3 √n + 3`: trivially when `k ≤ 3`, and otherwise
`k - 3 = √((k-3)^2) < √(9 n) = 3 √n`.
-/

theorem OMA.solution : OMA.R_OeisA237578_conjecture_3_R1_H2_R1.H1 := by
  intro h n hn
  obtain ⟨k, hk0, hk, hp⟩ := h n hn
  refine ⟨k, hk0, ?_, hp⟩
  have hsn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  rcases Nat.lt_or_ge k 4 with hk3 | hk3
  · have : (k : ℝ) ≤ 3 := by exact_mod_cast (show k ≤ 3 by omega)
    have hpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < n by omega))
    linarith
  · have hc : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have h1 : ((k - 3 : ℕ) : ℝ) ^ 2 < 9 * (n : ℝ) := by exact_mod_cast hk
    rw [hc] at h1
    have h2 : Real.sqrt (((k : ℝ) - 3) ^ 2) < Real.sqrt (9 * (n : ℝ)) :=
      Real.sqrt_lt_sqrt (by positivity) h1
    rw [Real.sqrt_sq (by have : (4 : ℝ) ≤ k := by exact_mod_cast hk3
                         linarith), Real.sqrt_mul (by norm_num),
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)] at h2
    linarith
