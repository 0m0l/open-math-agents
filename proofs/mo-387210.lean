import OMAStatements.S_mo_387210

open CategoryTheory CategoryTheory.Functor
universe u v
variable {C D : Type u} [Category.{v} C] [Category.{v} D] (L : C ⥤ D) (R : D ⥤ C)
private theorem post :
    Nonempty (L ⊣ R) ↔ ∀ (K : Type (v + 1)) [Category.{v} K],
      Nonempty ((whiskeringRight K C D).obj L ⊣ (whiskeringRight K D C).obj R) := by
  constructor
  · rintro ⟨a⟩ K _
    exact ⟨a.whiskerRight K⟩
  · intro h
    let K := PUnit.{v+2}
    let : Category.{v} K :=
      { Hom := fun _ _ => PUnit.{v+1}, id := fun _ => PUnit.unit,
        comp := fun _ _ => PUnit.unit }
    let k : K := PUnit.unit
    obtain ⟨a⟩ := h K
    let η : 𝟭 C ⟶ L ⋙ R :=
      { app := fun c => (a.unit.app ((Functor.const K).obj c)).app k
        naturality := fun c c' f => NatTrans.congr_app (a.unit.naturality ((Functor.const K).map f)) k }
    let ε : R ⋙ L ⟶ 𝟭 D :=
      { app := fun d => (a.counit.app ((Functor.const K).obj d)).app k
        naturality := fun d d' f => NatTrans.congr_app (a.counit.naturality ((Functor.const K).map f)) k }
    refine ⟨Adjunction.mkOfUnitCounit {unit := η, counit := ε, left_triangle := ?_, right_triangle := ?_}⟩
    · ext c
      let e := Functor.constComp K c L
      have h := NatTrans.congr_app (a.counit.naturality e.hom) k
      have he : (a.counit.app (((Functor.const K).obj c) ⋙ L)).app k = ε.app (L.obj c) := by
        simpa [e, ε] using h.symm
      simpa [η, he] using NatTrans.congr_app (a.left_triangle_components ((Functor.const K).obj c)) k
    · ext d
      let e := Functor.constComp K d R
      have h := NatTrans.congr_app (a.unit.naturality e.hom) k
      have he : (a.unit.app (((Functor.const K).obj d) ⋙ R)).app k = η.app (R.obj d) := by
        simpa [e, η] using h.symm
      simpa [ε, he] using NatTrans.congr_app (a.right_triangle_components ((Functor.const K).obj d)) k

open Opposite
private theorem pre :
    Nonempty (L ⊣ R) ↔ ∀ (E : Type (v + 1)) [Category.{v} E],
      Nonempty ((whiskeringLeft D C E).obj R ⊣ (whiskeringLeft C D E).obj L) := by
  constructor
  · rintro ⟨a⟩ E _
    exact ⟨a.whiskerLeft E⟩
  · intro h
    obtain ⟨a⟩ := h (Type v)
    let A (c : C) : C ⥤ Type v := coyoneda.obj (op c)
    let B (c : C) : D ⥤ Type v := coyoneda.obj (op (L.obj c))
    let e (c : C) (G : D ⥤ Type v) : (R ⋙ A c ⟶ G) ≃ G.obj (L.obj c) :=
      (a.homEquiv (A c) G).trans coyonedaEquiv
    let η (c : C) : c ⟶ R.obj (L.obj c) := e c (R ⋙ A c) (𝟙 _)
    have ee (c : C) (G : D ⥤ Type v) (f : R ⋙ A c ⟶ G) :
        e c G f = f.app (L.obj c) (η c) := by
      change coyonedaEquiv (a.homEquiv (A c) G f) =
        f.app (L.obj c) (coyonedaEquiv (X := c) (a.homEquiv (A c) (R ⋙ A c) (𝟙 _)))
      simp only [Adjunction.homEquiv_unit, coyonedaEquiv_comp]
      rfl
    let α (c : C) : R ⋙ A c ⟶ B c := (e c (B c)).symm (𝟙 (L.obj c))
    let β (c : C) : B c ⟶ R ⋙ A c := coyonedaEquiv.symm (η c)
    have hα (c : C) : (α c).app (L.obj c) (η c) = 𝟙 (L.obj c) := by
      rw [← ee]
      exact (e c (B c)).apply_symm_apply _
    have hβ (c : C) : (β c).app (L.obj c) (𝟙 (L.obj c)) = η c :=
      (coyonedaEquiv (X := L.obj c) (F := R ⋙ A c)).apply_symm_apply _
    have ab (c : C) : α c ≫ β c = 𝟙 _ := by
      apply (e c (R ⋙ A c)).injective
      rw [ee, NatTrans.comp_app, types_comp_apply, hα, hβ]
    have ba (c : C) : β c ≫ α c = 𝟙 _ := by
      apply (coyonedaEquiv (X := L.obj c)).injective
      rw [coyonedaEquiv_apply, NatTrans.comp_app, types_comp_apply, hβ, hα]
      rfl
    let iso (c : C) : B c ≅ R ⋙ A c := ⟨β c, α c, ba c, ab c⟩
    let E (c : C) (d : D) : (L.obj c ⟶ d) ≃ (c ⟶ R.obj d) :=
      (iso c).app d |>.toEquiv
    have formula (c : C) (d : D) (f : L.obj c ⟶ d) :
        E c d f = η c ≫ R.map f := rfl
    have enat {c c' : C} (f : c ⟶ c') :
        f ≫ η c' = η c ≫ R.map (L.map f) := by
      have hh := NatTrans.congr_app (a.unit.naturality (coyoneda.map f.op)) c'
      have hh' := congrArg (fun g => g (𝟙 c')) hh
      change (a.unit.app (A c)).app c' (f ≫ 𝟙 c') =
        f ≫ (a.unit.app (A c')).app c' (𝟙 c') at hh'
      have hn := (a.unit.app (A c)).naturality f
      have hn' := congrArg (fun g => g (𝟙 c)) hn
      change (a.unit.app (A c)).app c' (𝟙 c ≫ f) =
        (a.unit.app (A c)).app c (𝟙 c) ≫ R.map (L.map f) at hn'
      simp only [Category.comp_id] at hh'
      simp only [Category.id_comp] at hn'
      have unit_eq (x : C) : η x = (a.unit.app (A x)).app x (𝟙 x) := by
        simp [η, e]
        rfl
      rw [unit_eq, unit_eq]
      exact hh'.symm.trans hn'
    refine ⟨Adjunction.mkOfHomEquiv
      { homEquiv := E
        homEquiv_naturality_left_symm := ?_
        homEquiv_naturality_right := ?_ }⟩
    · intro c' c d f g
      apply (E c' d).injective
      rw [Equiv.apply_symm_apply, formula]
      rw [R.map_comp, ← Category.assoc, ← enat, Category.assoc, ← formula, Equiv.apply_symm_apply]
    · intro c d d' f g
      simp only [formula, R.map_comp, Category.assoc]

theorem OMA.solution : type_of% @OMA.S_mo_387210.main := by
  intro C D _ _ L R
  exact ⟨post L R, pre L R⟩

