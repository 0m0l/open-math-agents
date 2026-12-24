import OMAStatements.S_mo_457563

/-!
Source: https://mathoverflow.net/questions/457563
Credit: @Kay0k1

Conditional mapping-class obstruction for stabilized framings. For compatible ordinary and cylinder class groups, a nonidentity element of the ordinary kernel with a framed lift obstructs faithfulness whenever the framed cylinder kernel of forgetting is trivial. No geometric existence claim.
-/

open OMA.S_mo_457563

theorem OMA.solution : type_of% @OMA.S_mo_457563.main := by
  intro A B C D _ _ _ _ s f u v comm hu h hs
  obtain ⟨c, hn, hv, a, rfl⟩ := h
  have e : s a = s 1 := hu (by rw [comm, hv, map_one, map_one])
  exact hn (by rw [hs e, map_one])
