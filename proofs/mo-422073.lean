import OMAStatements.S_mo_422073

/-!
Source: https://mathoverflow.net/questions/422073
Credit: @Kay0k1

Finite acting groups are impossible on any noncompact space with a compact set whose translates cover. This excludes all finite candidates for the Whitehead manifold, not infinite groups.
-/

theorem OMA.solution : type_of% @OMA.S_mo_422073.main := by
  intro X G _ _ _ _ K hK cover hn
  by_contra h
  haveI : Finite G := not_infinite_iff_finite.mp h
  apply hn
  have e : (Set.univ : Set X) = ⋃ g : G, (fun k : X => g • k) '' K := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_image, true_iff]
    exact cover x
  rw [e]
  exact isCompact_iUnion fun g => hK.image (continuous_const_smul g)
