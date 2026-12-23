import OMAStatements.S_mo_60205
import Mathlib

-- Problem: mo-60205
-- Upstream: https://mathoverflow.net/questions/60205
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_60205

theorem OMA.solution : type_of% @OMA.S_mo_60205.main := by
  constructor
  · intro r
    have hc := (Real.cosh_pos r).ne'
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro p q h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      exact Prod.ext (mul_left_cancel₀ hc h₁) h₂
    · rintro ⟨u, v⟩
      exact ⟨(u / Real.cosh r, v), Prod.ext (mul_div_cancel₀ u hc) rfl⟩
    · intro vt vz
      simp [euclidMetric, tubeToPlane, fermiMetric, mul_pow]
  · intro r hr
    constructor
    · simpa [Pi.pow_def] using (Real.hasDerivAt_cosh r).pow 2
    · exact mul_pos (mul_pos (by norm_num) (Real.cosh_pos r)) (Real.sinh_pos_iff.mpr hr)
