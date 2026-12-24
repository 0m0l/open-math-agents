import OMAStatements.S_mo_334100
import Mathlib

-- Problem: mo-334100
-- Upstream: https://mathoverflow.net/questions/334100
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_334100.main := by
  intro E F _ _ _ _ _ _ f f' a hf
  exact ⟨hf.localInverse f f' a, hf.localInverse_apply_image, hf.eventually_left_inverse,
    hf.eventually_right_inverse, hf.to_localInverse⟩
