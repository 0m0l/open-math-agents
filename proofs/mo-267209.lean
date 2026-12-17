import OMAStatements.S_mo_267209
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_267209.main := by
  refine ⟨?_, by norm_num⟩
  intro p q r hp hpq hqr h
  have inv : ∀ k n : ℕ, 0 < k → k ≤ n → (1:ℚ)/n ≤ 1/k := fun k n hk hkn =>
    one_div_le_one_div_of_le (by exact_mod_cast hk) (by exact_mod_cast hkn)
  have r0 : (0:ℚ) ≤ 1/r := by positivity
  by_cases hp4 : 4 ≤ p
  · have := inv 4 p (by norm_num) hp4
    have := inv 4 q (by norm_num) (by omega)
    have := inv 4 r (by norm_num) (by omega)
    norm_num at *; linarith
  have hp3 : p ≤ 3 := by omega
  interval_cases p
  · by_cases hq6 : 6 ≤ q
    · have := inv 6 q (by norm_num) hq6
      have := inv 6 r (by norm_num) (by omega)
      norm_num at *; linarith
    have hq5 : q ≤ 5 := by omega
    interval_cases q
    · norm_num at *; linarith
    · by_cases hr : 7 ≤ r
      · have := inv 7 r (by norm_num) hr
        norm_num at *; linarith
      · have : r ≤ 6 := by omega
        interval_cases r <;> norm_num at h
    · by_cases hr : 5 ≤ r
      · have := inv 5 r (by norm_num) hr
        norm_num at *; linarith
      · have : r ≤ 4 := by omega
        interval_cases r <;> norm_num at h
    · have := inv 5 r (by norm_num) (by omega)
      norm_num at *; linarith
  · by_cases hq4 : 4 ≤ q
    · have := inv 4 q (by norm_num) hq4
      have := inv 4 r (by norm_num) (by omega)
      norm_num at *; linarith
    have hq3 : q = 3 := by omega
    subst hq3
    by_cases hr : 4 ≤ r
    · have := inv 4 r (by norm_num) hr
      norm_num at *; linarith
    · have : r = 3 := by omega
      subst this
      norm_num at h
