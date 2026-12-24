import OMAStatements.S_mo_319692
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Archimedean

theorem OMA.solution : type_of% @OMA.S_mo_319692.main := by
  intro X h ε hfin
  refine ⟨?_, ?_⟩
  · intro hne
    have hne' : hfin.toFinset.Nonempty := by
      rcases hne with ⟨x, hx⟩
      exact ⟨x, hfin.mem_toFinset.2 hx⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hfin.toFinset.exists_min_image h hne'
    have hx₀_lt : h x₀ < ε := hfin.mem_toFinset.1 hx₀
    refine ⟨x₀, fun x => ?_⟩
    by_cases hx : h x < ε
    · exact hmin x (hfin.mem_toFinset.2 hx)
    · exact le_trans hx₀_lt.le (not_lt.1 hx)
  · intro hSne
    refine le_csInf hSne ?_
    intro r hr
    by_contra hlt
    have hr_lt : r < ε := not_le.1 hlt
    have hsub : {x : X | h x ≤ r} ⊆ {x : X | h x < ε} :=
      fun x hx => lt_of_le_of_lt hx hr_lt
    exact hr (hfin.subset hsub)
