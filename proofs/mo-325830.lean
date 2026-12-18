import OMAStatements.S_mo_325830

-- Problem: the cosine expansion identity in MathOverflow 325830
-- Upstream: formal-conjectures statements/mo-325830.lean (declaration OMA.S_mo_325830.main)
-- Credit: @yhay81
-- Counterexample α = π: cos π = -1, while (e^π + e^{-π}) / 2 > 0.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325830.main) := by
  intro h
  have h1 := h Real.pi
  rw [Real.cos_pi] at h1
  linarith [Real.exp_pos Real.pi, Real.exp_pos (-Real.pi)]
