import OMAStatements.S_mo_47035

theorem OMA.solution : type_of% @OMA.S_mo_47035.main := by
  intro T move sphere standard H inputs
  classical
  let f : T → ℕ := fun t => if h : sphere t then (Classical.choose ((H t).1 h)).length else 0
  refine ⟨inputs.sup f, fun t ht => ⟨fun hs => ?_, fun ⟨p, _, hp⟩ => (H t).2 ⟨p, hp⟩⟩⟩
  have hc := Classical.choose_spec ((H t).1 hs)
  refine ⟨Classical.choose ((H t).1 hs), ?_, hc⟩
  have : f t ≤ inputs.sup f := Finset.le_sup ht
  simpa [f, hs] using this
