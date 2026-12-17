import OMAStatements.S_mo_233788
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_233788.main := by
  intro X K _ _ _ _ ι hι f
  have hc : IsClosed ((Set.range ι)ᶜ) := hι.isOpen_range.isClosed_compl
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hc f
  refine ⟨g, fun ξ => ?_⟩
  rw [← hg]
  rfl
