import OMAStatements.S_mo_344466
import Mathlib

-- Problem: mo-344466
-- Upstream: https://mathoverflow.net/questions/344466
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344466.main) := by
  intro h
  have hf : OMA.S_mo_344466.InBargmannSpace (fun _ => 1) := by
    refine ⟨fun _ _ => analyticAt_const, ?_⟩
    have hg := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (b := 1) (by simp) 0 (0 : ℂ)
    simpa [Complex.norm_exp, ← Complex.ofReal_pow] using hg.norm
  have hs : OMA.S_mo_344466.SolvesHermite 0 (fun _ => 1) := by
    intro z
    simp
  have he := congrFun (h 0 _ hf hs) 0
  simp at he
