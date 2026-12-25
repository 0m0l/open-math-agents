import OMAStatements.S_mo_308744
import Mathlib

-- Problem: mo-308744
-- Upstream: https://mathoverflow.net/questions/308744
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_308744.main := by
  refine ⟨?_, ⟨strictMono_id, continuous_id, Function.bijective_id⟩, ?_, ?_⟩
  · intro f hf hb
    let e := hf.orderIsoOfSurjective f hb.2
    exact ⟨e.map_bot, e.map_top⟩
  · rintro f g ⟨hf, cf, bf⟩ ⟨hg, cg, bg⟩
    exact ⟨hf.comp hg, cf.comp cg, bf.comp bg⟩
  · rintro f ⟨hf, _, bf⟩
    let e := hf.orderIsoOfSurjective f bf.2
    exact ⟨e.symm, ⟨e.symm.strictMono, e.symm.continuous, e.symm.bijective⟩,
      e.symm_apply_apply, e.apply_symm_apply⟩
