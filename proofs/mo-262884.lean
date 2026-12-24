import OMAStatements.S_mo_262884

open OMA.S_mo_262884

theorem OMA.solution : type_of% @OMA.S_mo_262884.main := by
  intro C inst S T
  refine ⟨?_, Set.ext fun f => ?_, Set.ext fun g => ?_⟩
  · exact ⟨fun h g hg f hf => h hf g hg, fun h f hf g hg => h hg f hf⟩
  · exact ⟨fun h g hg => h g (fun k hk => hk g hg),
           fun h g hg => hg f h⟩
  · exact ⟨fun h f hf => h f (fun k hk => hk f hf),
           fun h f hf => hf g h⟩
