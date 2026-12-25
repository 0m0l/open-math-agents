import OMAStatements.S_mo_350066

/-!
Source: https://mathoverflow.net/questions/350066
Credit: @Kay0k1

Common subdivision for two straight triangulations of an interval, encoded by finite breakpoint sets containing both endpoints. Union is the least refinement and its exact size accounts for all shared vertices. Not a reference or a higher-dimensional theorem.
-/

open OMA.S_mo_350066

theorem OMA.solution : type_of% @OMA.S_mo_350066.main := by
  intro s t a b c d hs ht
  have h : ({0,1} : Finset ℝ) ⊆ s ∩ t := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨a,c⟩
    · exact Finset.mem_inter.mpr ⟨b,d⟩
  have k := Finset.card_le_card h
  norm_num at k
  have e := Finset.card_union_add_card_inter s t
  refine ⟨s ∪ t, Finset.subset_union_left, Finset.subset_union_right, ?_, ?_, e, by omega⟩
  · intro x hx
    exact (Finset.mem_union.mp hx).elim (hs x) (ht x)
  · exact fun _ f g => Finset.union_subset f g
