import OMAStatements.S_arxiv_2610_01915
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_01915.main := by
  intro V _ _ H hH
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ici]
  constructor
  · intro hx
    obtain ⟨m, hm, hmx⟩ := (Set.toFinite H).exists_le_minimal hx
    exact ⟨⟨m, hmx⟩, hm⟩
  · rintro ⟨⟨v, hv⟩, hvx⟩
    exact hH hvx hv.prop
