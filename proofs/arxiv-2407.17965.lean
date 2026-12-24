import OMAStatements.S_arxiv_2407_17965
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_17965.main := by
  intro P _ _ S
  have sub : S ⊆ OMA.S_arxiv_2407_17965.hull S := Set.subset_sInter fun T hT => hT.1
  constructor
  · rintro ⟨m, hm, huniq⟩
    have hSI : S ⊆ Set.Iic m := by
      intro x hx
      obtain ⟨y, hxy, hy⟩ := Set.Finite.exists_le_maximal (Set.toFinite S) hx
      have := huniq y hy
      subst this
      exact hxy
    have hH : OMA.S_arxiv_2407_17965.hull S ⊆ Set.Iic m :=
      Set.sInter_subset_of_mem ⟨hSI, inferInstance⟩
    have hmH : m ∈ OMA.S_arxiv_2407_17965.hull S := sub hm.1
    refine ⟨m, ⟨hmH, fun y hy _ => hH hy⟩, ?_⟩
    intro m' hm'
    exact le_antisymm (hH hm'.1) (hm'.2 hmH (hH hm'.1))
  · rintro ⟨m, hm, huniq⟩
    have hSI : S ⊆ Set.Ici m := by
      intro x hx
      obtain ⟨y, hxy, hy⟩ := Set.Finite.exists_le_minimal (Set.toFinite S) hx
      have := huniq y hy
      subst this
      exact hxy
    have hH : OMA.S_arxiv_2407_17965.hull S ⊆ Set.Ici m :=
      Set.sInter_subset_of_mem ⟨hSI, inferInstance⟩
    have hmH : m ∈ OMA.S_arxiv_2407_17965.hull S := sub hm.1
    refine ⟨m, ⟨hmH, fun y hy _ => hH hy⟩, ?_⟩
    intro m' hm'
    exact le_antisymm (hm'.2 hmH (hH hm'.1)) (hH hm'.1)
