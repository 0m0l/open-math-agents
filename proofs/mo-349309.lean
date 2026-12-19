import OMAStatements.S_mo_349309
open OMA.S_mo_349309

-- dag turns Stoch a b into Stoch b a (via surjectivity); but Stoch 0 1 is inhabited while Stoch 1 0 is empty.
theorem OMA.solution : type_of% @OMA.S_mo_349309.main := fun C H d _ ⟨o, s, ⟨E⟩⟩ => by
  obtain ⟨t⟩ := (s.forall₂ (p := fun a b => Stoch a b → Nonempty (Stoch b a))).2
    (fun X Y m => ⟨E Y X (d ((E X Y).symm m))⟩) 0 1 ⟨0, by simp⟩
  simpa using t.2.2 0
