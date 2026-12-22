import OMAStatements.S_mo_182360
import Mathlib

-- Problem: A special non vanishing vector field on $S^{3}$
-- Upstream: formal-conjectures statements/mo-182360.lean:0 (declaration OMA.S_mo_182360.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_182360.main := by
  intro a b c d k hk h
  refine ⟨by ring, ?_, fun t => ⟨?_, ?_⟩⟩
  · by_contra hc
    push_neg at hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    have hb : b = 0 := by linarith
    have hd : d = 0 := (mul_eq_zero.mp h3).resolve_left (by linarith)
    have hc' : c = 0 := (mul_eq_zero.mp h4).resolve_left hk.ne'
    rw [h2, hb, hd, hc'] at h
    norm_num at h
  · linear_combination (a ^ 2 + b ^ 2) * Real.sin_sq_add_cos_sq t
  · linear_combination (c ^ 2 + d ^ 2) * Real.sin_sq_add_cos_sq (k * t)

