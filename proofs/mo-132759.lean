import OMAStatements.S_mo_132759

theorem OMA.solution : type_of% @OMA.S_mo_132759.main := by
  intro W _ e
  have h : Set.range (fun w => e (0,w)) = e '' ({(0:ℝ)} ×ˢ Set.univ) := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨(0, w), ⟨rfl, trivial⟩, rfl⟩
    · rintro ⟨⟨a, w⟩, ⟨ha, -⟩, rfl⟩
      simp only [Set.mem_singleton_iff] at ha
      subst ha
      exact ⟨w, rfl⟩
  have hc : IsClosed (Set.range (fun w => e (0,w))) := by
    rw [h]
    exact e.isClosedMap _ (isClosed_singleton.prod isClosed_univ)
  exact ⟨hc, hc.isComplete⟩
