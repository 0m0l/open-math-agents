import OMAStatements.S_mo_150330
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_150330.main := by
  intro t
  have hpos : (0 : ℚ) < (t ^ 2 + 1) / (2 * t ^ 2 + 3) := by positivity
  have hlt : (t ^ 2 + 1) / (2 * t ^ 2 + 3) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [sq_nonneg t]
  refine ⟨hpos, hlt, ?_⟩
  intro z hz
  have hz0 : (0 : ℚ) < (z : ℚ) := hz ▸ hpos
  have hz1 : (z : ℚ) < 1 := hz ▸ hlt
  have h0 : (0 : ℤ) < z := by exact_mod_cast hz0
  have h1 : z < 1 := by exact_mod_cast hz1
  omega
