import OMAStatements.S_mo_442083

open CategoryTheory Limits Pretriangulated

theorem OMA.solution : type_of% @OMA.S_mo_442083.main := by
  intro T₁ _ T₂ _ _ _ _ _ _ F G α hvan
  have hc : ∀ A : T₁, ∃ (Z : T₂) (β : G.obj A ⟶ Z)
      (γ : Z ⟶ (shiftFunctor T₂ (1 : ℤ)).obj (F.obj A)),
      Triangle.mk (α.app A) β γ ∈ distTriang T₂ :=
    fun A => distinguished_cocone_triangle (α.app A)
  choose Z β γ hT using hc
  have hex : ∀ {A B : T₁} (f : A ⟶ B), ∃ w : Z A ⟶ Z B,
      β A ≫ w = G.map f ≫ β B ∧
      w ≫ γ B = γ A ≫ (shiftFunctor T₂ (1 : ℤ)).map (F.map f) := by
    intro A B f
    obtain ⟨c, h1, h2⟩ := complete_distinguished_triangle_morphism _ _ (hT A) (hT B)
      (F.map f) (G.map f) (α.naturality f).symm
    exact ⟨c, h1, h2.symm⟩
  have huniq : ∀ {A B : T₁} (w w' : Z A ⟶ Z B) (g : F.obj A ⟶ F.obj B),
      w ≫ γ B = γ A ≫ (shiftFunctor T₂ (1 : ℤ)).map g →
      w' ≫ γ B = γ A ≫ (shiftFunctor T₂ (1 : ℤ)).map g → w = w' := by
    intro A B w w' g h1 h2
    obtain ⟨h, hh⟩ := Triangle.coyoneda_exact₃ (Triangle.mk (α.app B) (β B) (γ B)) (hT B)
      (w - w') (by
        show (w - w') ≫ γ B = 0
        rw [Preadditive.sub_comp, h1, h2, sub_self])
    have h0 : h = 0 := hvan A B (Z A) (β A) (γ A) (hT A) h
    rw [h0, zero_comp] at hh
    exact sub_eq_zero.mp hh
  let m : ∀ {A B : T₁}, (A ⟶ B) → (Z A ⟶ Z B) := fun f => (hex f).choose
  have hm1 : ∀ {A B : T₁} (f : A ⟶ B), β A ≫ m f = G.map f ≫ β B :=
    fun f => (hex f).choose_spec.1
  have hm2 : ∀ {A B : T₁} (f : A ⟶ B),
      m f ≫ γ B = γ A ≫ (shiftFunctor T₂ (1 : ℤ)).map (F.map f) :=
    fun f => (hex f).choose_spec.2
  refine ⟨{ obj := Z, map := fun f => m f, map_id := ?_, map_comp := ?_ },
    { app := β, naturality := ?_ }, { app := γ, naturality := ?_ }, hT⟩
  · intro A
    exact huniq _ _ (F.map (𝟙 A)) (hm2 _) (by simp)
  · intro A B C f g
    refine huniq _ _ (F.map (f ≫ g)) (hm2 _) ?_
    rw [Category.assoc, hm2 g, ← Category.assoc, hm2 f, Category.assoc]
    simp
  · intro A B f
    simpa using (hm1 f).symm
  · intro A B f
    simpa using hm2 f
