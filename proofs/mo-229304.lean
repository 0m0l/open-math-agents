import OMAStatements.S_mo_229304

-- Credit: @mjkang-estrella

open CategoryTheory Limits Pretriangulated

theorem OMA.solution : type_of% @OMA.S_mo_229304.main := by
  rintro A _ _ _ K hm1 h₀ ⟨T, hT, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩
  -- H^0(K⟦-1⟧) ≅ H^{-1}(K) and H^{-1}(K⟦1⟧) ≅ H^0(K)
  have i₁ : (DerivedCategory.homologyFunctor A 0).obj T.obj₁ ≅
      (DerivedCategory.homologyFunctor A (-1)).obj K :=
    (DerivedCategory.homologyFunctor A 0).mapIso e₁ ≪≫
      ((DerivedCategory.homologyFunctor A 0).shiftIso (-1 : ℤ) 0 (-1) (by norm_num)).app K
  have i₃ : (DerivedCategory.homologyFunctor A (-1)).obj T.obj₃ ≅
      (DerivedCategory.homologyFunctor A 0).obj K :=
    (DerivedCategory.homologyFunctor A (-1)).mapIso e₃ ≪≫
      ((DerivedCategory.homologyFunctor A 0).shiftIso (1 : ℤ) (-1) 0 (by norm_num)).app K
  have z₁ : IsZero ((DerivedCategory.homologyFunctor A 0).obj T.obj₁) := hm1.of_iso i₁
  have z₂ : IsZero ((DerivedCategory.homologyFunctor A (-1)).obj T.obj₂) :=
    hm1.of_iso ((DerivedCategory.homologyFunctor A (-1)).mapIso e₂)
  have hex := DerivedCategory.HomologySequence.exact₃ T hT (-1) 0
  have z₃ : IsZero ((DerivedCategory.homologyFunctor A (-1)).obj T.obj₃) :=
    hex.isZero_X₂ (z₂.eq_of_src _ _) (z₁.eq_of_tgt _ _)
  exact h₀ (z₃.of_iso i₃.symm)
