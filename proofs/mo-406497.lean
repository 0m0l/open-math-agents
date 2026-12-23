import OMAStatements.S_mo_406497

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject

theorem OMA.solution : type_of% @OMA.S_mo_406497.main := by
  intro T _ _ _ _ _ _ _ P _ _
  let W := P.trW
  let Q := W.Localization
  let L : T ⥤ Q := W.Q
  have hL : ∀ X : T, IsZero (L.obj X) ↔ P X := by
    intro X
    constructor
    · intro hX
      have h0 : L.map (𝟙 X) = L.map (0 : X ⟶ X) := hX.eq_of_src _ _
      rw [MorphismProperty.map_eq_iff_postcomp L W] at h0
      obtain ⟨Z, s, hs, h0'⟩ := h0
      simp only [Category.id_comp, Limits.zero_comp] at h0'
      subst h0'
      obtain ⟨Y, g, h, hT, hY⟩ := hs
      obtain ⟨r, hr⟩ := Triangle.coyoneda_exact₁ _ hT (𝟙 (X⟦(1 : ℤ)⟧))
        (by change 𝟙 (X⟦(1 : ℤ)⟧) ≫ (0 : X ⟶ Z)⟦(1 : ℤ)⟧' = 0; simp)
      have hret : Retract (X⟦(1 : ℤ)⟧) Y :=
        { i := r
          r := h
          retract := hr.symm }
      exact P.prop_of_iso ((shiftEquiv T (1 : ℤ)).unitIso.app X).symm
        (P.le_shift (-1) _ (P.prop_of_retract hret hY))
    · intro hX
      have hs : W (0 : X ⟶ 0) :=
        ObjectProperty.trW.mk P (contractible_distinguished₂ X) (P.le_shift 1 X hX)
      have := Localization.inverts L W (0 : X ⟶ 0) hs
      exact (L.map_isZero (isZero_zero T)).of_iso (asIso (L.map (0 : X ⟶ 0)))
  let F : T ⥤ AddCommGrpCat :=
    { obj := fun X ↦ AddCommGrpCat.of (∀ A : Q, A ⟶ L.obj X)
      map := fun f ↦ AddCommGrpCat.ofHom
        { toFun := fun φ A ↦ φ A ≫ L.map f
          map_zero' := by ext A; simp
          map_add' := fun φ ψ ↦ by ext A; simp }
      map_id := fun X ↦ by ext φ A; simp
      map_comp := fun f g ↦ by ext φ A; simp }
  have hFzero : F.PreservesZeroMorphisms :=
    ⟨fun {X Y} ↦ by ext φ A; change φ A ≫ L.map 0 = 0; simp⟩
  have hFhom : F.IsHomological := by
    refine ⟨fun T' hT' ↦ ?_⟩
    rw [ShortComplex.ab_exact_iff]
    intro x₂ hx₂
    have ex : ∀ A : Q, ∃ x₁ : A ⟶ L.obj T'.obj₁, x₁ ≫ L.map T'.mor₁ = x₂ A := by
      intro A
      have hA := (preadditiveCoyoneda.obj (Opposite.op A)).map_distinguished_exact _
        (L.map_distinguished T' hT')
      rw [ShortComplex.ab_exact_iff] at hA
      have h : x₂ A ≫ L.map T'.mor₂ = 0 := congrFun hx₂ A
      exact hA (x₂ A) h
    exact ⟨fun A ↦ (ex A).choose, funext fun A ↦ (ex A).choose_spec⟩
  refine ⟨F, hFhom, ?_⟩
  have hFzeroObj : ∀ Y : T, IsZero (F.obj Y) ↔ P Y := by
    intro Y
    rw [← hL Y]
    change Limits.IsZero (AddCommGrpCat.of (∀ A : Q, A ⟶ L.obj Y)) ↔ IsZero (L.obj Y)
    rw [AddCommGrpCat.isZero_of_iff_subsingleton]
    constructor
    · intro hsub
      classical
      let φ : ∀ A : Q, A ⟶ L.obj Y :=
        fun A ↦ if h : A = L.obj Y then eqToHom h else 0
      have hφ : φ (L.obj Y) = (0 : ∀ A : Q, A ⟶ L.obj Y) (L.obj Y) :=
        congrFun (Subsingleton.elim φ 0) (L.obj Y)
      simp only [φ, dif_pos rfl, eqToHom_refl, Pi.zero_apply] at hφ
      exact (IsZero.iff_id_eq_zero (L.obj Y)).2 hφ
    · intro hLY
      refine ⟨fun φ ψ ↦ ?_⟩
      ext A
      exact hLY.eq_of_tgt _ _
  ext X
  change (∀ n : ℤ, IsZero (F.obj (X⟦n⟧))) ↔ P X
  simp only [hFzeroObj]
  exact ⟨fun h ↦ P.prop_of_iso ((shiftFunctorZero T ℤ).app X) (h 0),
    fun h n ↦ P.le_shift n X h⟩
