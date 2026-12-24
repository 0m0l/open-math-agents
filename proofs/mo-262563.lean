import OMAStatements.S_mo_262563

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_262563.main := by
  intro C D _ _ F A B q s hs V f hf
  have hsq : F.map s ≫ F.map q = 𝟙 (F.obj B) := by rw [← F.map_comp, hs, F.map_id]
  refine ⟨F.map s ≫ f, ?_, ?_⟩
  · have := hf (F.obj A) (F.map q ≫ F.map s) (𝟙 _) (by
      rw [Category.assoc, hsq, Category.comp_id, Category.id_comp])
    simpa using this
  · intro g hg
    rw [← hg, ← Category.assoc, hsq, Category.id_comp]
