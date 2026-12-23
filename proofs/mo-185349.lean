import OMAStatements.S_mo_185349
import Mathlib

-- Problem: mo-185349
-- Statement: statements/mo-185349.lean (declaration OMA.S_mo_185349.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185349.main) := by
  rintro ⟨c, hc, g, hg, h⟩
  have h1 := (hg.eventually (Filter.eventually_gt_atTop (1 / c))).and (Filter.eventually_ge_atTop 1)
  obtain ⟨n, hn1, hn2⟩ := h1.exists
  have key := h (n:ℤ) 1 (n:ℤ) (by simp)
  have hH : OMA.S_mo_185349.H (n:ℤ) 1 (n:ℤ) = n := by
    simp [OMA.S_mo_185349.H]
    omega
  rw [hH] at key
  have e : (((n:ℤ) ^ 4 + 1 ^ 4 - (n:ℤ) ^ 4 : ℤ) : ℝ) = 1 := by push_cast; ring
  rw [e] at key
  simp at key
  rw [div_lt_iff₀ hc] at hn1
  linarith
