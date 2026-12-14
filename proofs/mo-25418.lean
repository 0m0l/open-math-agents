import OMAStatements.S_mo_25418

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

theorem OMA.solution : type_of% @OMA.S_mo_25418.main := by
  intro C _ _ _ X Y f g h
  obtain ⟨Z, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split Y (𝟙 Y - g ≫ f)
    (by simp [sub_comp, comp_sub, reassoc_of% h])
  exact ⟨Z, i, ⟨(isBinaryBilimitOfTotal ⟨Y, g, r, f, i, h,
    by simpa [comp_sub, sub_comp, h, hir, reassoc_of% h, reassoc_of% hir] using f ≫= hri =≫ r,
    by simpa [comp_sub, sub_comp, h, hir, reassoc_of% h, reassoc_of% hir] using i ≫= hri =≫ g,
    hir⟩ (by simp [hri])).isColimit⟩⟩
