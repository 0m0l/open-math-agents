import OMAStatements.S_mo_481299

theorem OMA.solution : type_of% @OMA.S_mo_481299.main := by
  intro α r s
  constructor
  · intro hs ⟨X, hX, step⟩
    induction hs with
    | intro y _ ih =>
      obtain ⟨z, hz, hzy⟩ := step y hX
      exact ih z hzy hz
  · intro h
    apply Classical.byContradiction
    intro hs
    refine h ⟨{y | ¬ Acc r y}, hs, ?_⟩
    intro y hy
    apply Classical.byContradiction
    intro hn
    refine hy (Acc.intro y fun z hzy => ?_)
    exact Classical.byContradiction fun hz => hn ⟨z, hz, hzy⟩
