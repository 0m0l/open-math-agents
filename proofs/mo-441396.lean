import OMAStatements.S_mo_441396

theorem OMA.solution : type_of% @OMA.S_mo_441396.main := by
  have countable_small (S : Set ℝ) (hS : S.Countable) :
      MeasureTheory.volume S = 0 ∧ IsMeagre S := by
    refine ⟨hS.measure_zero MeasureTheory.volume, ?_⟩
    rw [← Set.biUnion_of_singleton S]
    apply isMeagre_biUnion hS
    intro x _
    apply IsNowhereDense.isMeagre
    change interior (closure ({x} : Set ℝ)) = ∅
    rw [closure_singleton, interior_singleton]
  refine ⟨countable_small, ?_, ?_⟩
  · intro h f hf
    exact h f (fun x => (countable_small (f x) (hf x)).1)
  · intro h f hf
    exact h f (fun x => (countable_small (f x) (hf x)).2)
