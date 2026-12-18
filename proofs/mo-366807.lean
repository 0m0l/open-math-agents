import OMAStatements.S_mo_366807
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_366807.main := by
  intro X _ _ _ ⟨x⟩
  have hi : (chartAt ℂ x).target.Infinite := fun hf => Set.infinite_univ ((IsClopen.eq_univ ⟨hf.isClosed, (chartAt ℂ x).open_target⟩ ⟨_, (chartAt ℂ x).map_source (mem_chart_source ℂ x)⟩) ▸ hf)
  have : Infinite X := Set.infinite_univ_iff.1 ((hi.image (chartAt ℂ x).symm.injOn).mono (Set.subset_univ _))
  exact .of_injective (fun y => ⟨fun _ => y, contMDiff_const⟩) fun a b h => congrArg (fun g => g.1 0) h
