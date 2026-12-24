import OMAStatements.S_mo_472837

/- References:
Alexander S. Kechris, Classical Descriptive Set Theory, 1995, §14,
analytic sets and the Souslin theorem, https://doi.org/10.1007/978-1-4612-4190-4
-/

theorem OMA.solution : type_of% @OMA.S_mo_472837.main := by
  intro X Y _ _ _ _ _ _ _ _ B hB
  constructor
  · intro h
    have ha : MeasureTheory.AnalyticSet (Prod.fst '' B)ᶜ := h.compl.analyticSet
    rw [MeasureTheory.AnalyticSet] at ha
    rcases ha with hempty | ⟨f, hf, hrange⟩
    · exact ⟨∅, isClosed_empty, by simp [hempty]⟩
    · refine ⟨{p | p.1 = f p.2}, isClosed_eq continuous_fst (hf.comp continuous_snd), ?_⟩
      rw [← hrange]
      ext x
      constructor
      · rintro ⟨⟨y, a⟩, hy, rfl⟩
        exact ⟨a, hy.symm⟩
      · rintro ⟨a, rfl⟩
        exact ⟨(f a, a), rfl, rfl⟩
  · rintro ⟨C, hC, hproj⟩
    apply (hB.analyticSet.image_of_continuous continuous_fst).measurableSet_of_compl
    rw [← hproj]
    exact hC.analyticSet.image_of_continuous continuous_fst
