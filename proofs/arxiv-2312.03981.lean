import OMAStatements.S_arxiv_2312_03981
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_03981.main := by
  intro G _
  refine ⟨fun _ H _ => inferInstance, ?_⟩
  intro H hH hRF
  rw [Group.residuallyFinite_iff_exists_finiteIndex]
  intro g hg1
  by_cases hg : g ∈ H
  · have hne : (⟨g, hg⟩ : H) ≠ 1 := fun h => hg1 (congrArg Subtype.val h)
    obtain ⟨K, hK, hgK⟩ :=
      (Group.residuallyFinite_iff_exists_finiteIndex.mp hRF) ⟨g, hg⟩ hne
    refine ⟨K.map H.subtype, ?_, ?_⟩
    · rw [Subgroup.finiteIndex_iff, Subgroup.index_map_subtype]
      exact Nat.mul_ne_zero hK.index_ne_zero hH.index_ne_zero
    · rintro ⟨k, hk, hkg⟩
      apply hgK
      have : k = ⟨g, hg⟩ := Subtype.ext hkg
      exact this ▸ hk
  · exact ⟨H, hH, hg⟩
