import OMAStatements.S_mo_319692
import Mathlib.Data.Set.Finite.Lemmas

open OMA.S_mo_319692

theorem OMA.solution : type_of% @OMA.S_mo_319692.main := by
  intro X h ε hfin
  refine ⟨?_, ?_⟩
  · intro hne
    obtain ⟨x₀, hx₀, hmin⟩ := Set.exists_min_image {x : X | h x < ε} h hfin hne
    refine ⟨x₀, fun x => ?_⟩
    by_cases hx : h x < ε
    · exact hmin x hx
    · exact le_of_lt (lt_of_lt_of_le hx₀ (le_of_not_gt hx))
  · intro hne
    refine le_csInf hne fun r hr => ?_
    by_contra hlt
    exact hr (hfin.subset fun x hx => lt_of_le_of_lt hx (lt_of_not_ge hlt))
