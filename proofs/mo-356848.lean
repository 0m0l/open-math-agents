import OMAStatements.S_mo_356848

open CategoryTheory MonoidalCategory BraidedCategory in
theorem OMA.solution : type_of% @OMA.S_mo_356848.main := by
  intro C _ _ _ _ _
  refine ⟨fun {X} _ f g => ?_, fun {X Y} _ _ f g => ?_⟩
  · simp only [OMA.S_mo_356848.catTrace, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Preadditive.comp_add]
  · simp only [OMA.S_mo_356848.catTrace, comp_whiskerRight, Category.assoc]
    rw [BraidedCategory.braiding_naturality_left_assoc, ← rightAdjointMate_comp_evaluation,
      ← BraidedCategory.braiding_naturality_right_assoc, ← whisker_exchange_assoc,
      coevaluation_comp_rightAdjointMate_assoc]
