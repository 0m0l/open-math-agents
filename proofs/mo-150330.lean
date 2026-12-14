import OMAStatements.S_mo_150330
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_150330.main := by
  intro t
  have hd : (0:ℚ) < 2*t^2+3 := by positivity
  have h1 : 0 < (t^2+1)/(2*t^2+3) := by positivity
  have h2 : (t^2+1)/(2*t^2+3) < 1 := by
    rw [div_lt_one hd]
    nlinarith [sq_nonneg t]
  refine ⟨h1, h2, fun z hz => ?_⟩
  rw [hz] at h1 h2
  have h3 : (0:ℤ) < z := by exact_mod_cast h1
  have h4 : z < (1:ℤ) := by exact_mod_cast h2
  omega
