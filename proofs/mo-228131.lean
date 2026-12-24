import OMAStatements.S_mo_228131

theorem OMA.solution : type_of% @OMA.S_mo_228131.main := by
  intro A B _ _ d δ f p q i j h k hA hB hdi hfi hqf hqδ hfd
  refine ⟨fun b hb => ⟨i (q b), hdi _, k b, ?_⟩, fun a ha => ⟨fun ⟨y, hy⟩ => ?_, fun ⟨x, hx⟩ => ?_⟩⟩
  · rw [hfi]; exact hB b hb
  · have hp : p a = 0 := by rw [← hqf, hy, hqδ]
    have := hA a ha
    rw [hp, map_zero, sub_zero] at this
    exact ⟨h a, this⟩
  · exact ⟨f x, by rw [hx, hfd]⟩
