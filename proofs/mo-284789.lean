import OMAStatements.S_mo_284789
import Mathlib

-- Problem: mo-284789
-- Upstream: https://mathoverflow.net/questions/284789
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_284789.main := by
  refine ⟨1, 1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, ⟨?_⟩, ?_⟩
  · exact Homeomorph.prodCongr
      ((iccHomeoI _ _ (by norm_num)).trans (iccHomeoI _ _ (by norm_num)).symm)
      ((iccHomeoI _ _ (by norm_num)).trans (iccHomeoI _ _ (by norm_num)).symm)
  · decide +kernel
