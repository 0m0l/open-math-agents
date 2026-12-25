import OMAStatements.S_mo_187697

/-!
Source: https://mathoverflow.net/questions/187697
Credit: @Kay0k1

For an infinite simple monster every homomorphism with finite image is trivial. In particular this excludes nontrivial finite-image unitary representations; infinite-image representations are not classified.
-/

open OMA.S_mo_187697

theorem OMA.solution : type_of% @OMA.S_mo_187697.main := by
  intro G H _ _ _ _ ρ hf
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ρ.ker (by infer_instance) with h | h
  · exact False.elim ((Set.infinite_range_of_injective ((MonoidHom.ker_eq_bot_iff _).mp h)) hf)
  · intro g
    exact (ρ.mem_ker).mp (by rw [h]; trivial)
