import OMAStatements.S_mo_297888

open CategoryTheory CategoryTheory.Limits OMA.S_mo_297888

noncomputable section
universe v u
variable {C : Type u} [Category.{v} C] {T : CategoryTheory.Monad C}

private theorem model (A B : T.Algebra) (f : A.A ⟶ B.A) :
    Solves (graph A) B f ↔ T.map f ≫ B.a = A.a ≫ f := by
  change (𝟙 _ ≫ T.map f ≫ B.a = (A.a ≫ T.η.app A.A) ≫ T.map f ≫ B.a) ↔ _
  rw [Category.id_comp, Category.assoc, ← T.η.naturality_assoc, B.unit]
  simp

private theorem post (P : Presentation T) {A B : T.Algebra}
    (f : P.X ⟶ A.A) (h : Solves P A f) (g : A ⟶ B) : Solves P B (f ≫ g.f) := by
  unfold Solves at *
  simp only [Functor.map_comp, Category.assoc, g.h]
  simpa only [Category.assoc] using congrArg (fun k => k ≫ g.f) h

private def embed (T : CategoryTheory.Monad C) : T.Algebra ⥤ Presentation T where
  obj := graph
  map {A B} f := ⟨f.f, fun D g hg =>
    post (graph A) f.f ((model A B f.f).mpr f.h)
      (show B ⟶ D from ⟨g, (model B D g).mp hg⟩)⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

private theorem solution_iff (P : Presentation T) (B : T.Algebra) (f : P.X ⟶ B.A) :
    (∀ (D : T.Algebra) (g : B.A ⟶ D.A), Solves (graph B) D g → Solves P D (f ≫ g)) ↔
      Solves P B f := by
  constructor
  · intro h
    have e := h B (𝟙 _) ((model B B _).mpr (𝟙 B : B ⟶ B).h)
    rwa [Category.comp_id] at e
  · exact fun h D g hg => post P f h (show B ⟶ D from ⟨g, (model B D g).mp hg⟩)

private def liftTerm {X Y : C} (s : X ⟶ T.obj Y) : T.free.obj X ⟶ T.free.obj Y :=
  (T.adj.homEquiv X (T.free.obj Y)).symm s

private theorem adjval {X : C} {B : T.Algebra} (k : T.free.obj X ⟶ B) :
    T.adj.homEquiv X B k = T.η.app X ≫ k.f := by
  change (T.η.app X ≫ 𝟙 (T.obj X)) ≫ k.f = _
  erw [Category.comp_id]

private theorem recover {X : C} {B : T.Algebra} (k : T.free.obj X ⟶ B) :
    T.map (T.adj.homEquiv X B k) ≫ B.a = k.f := by
  erw [adjval k, Functor.map_comp, Category.assoc, k.h]
  exact T.right_unit_assoc X k.f

private theorem factors (P : Presentation T) (B : T.Algebra) (k : T.free.obj P.X ⟶ B) :
    Solves P B (T.adj.homEquiv P.X B k) ↔
      liftTerm (T := T) P.s ≫ k = liftTerm (T := T) P.t ≫ k := by
  rw [← (T.adj.homEquiv P.E B).injective.eq_iff,
    T.adj.homEquiv_naturality_right, T.adj.homEquiv_naturality_right]
  unfold liftTerm
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  unfold Solves
  erw [recover k]
  rfl

variable [HasCoequalizers T.Algebra]

private abbrev objQ (P : Presentation T) :=
  coequalizer (liftTerm (T := T) P.s) (liftTerm (T := T) P.t)

private abbrev projQ (P : Presentation T) : T.free.obj P.X ⟶ objQ P :=
  coequalizer.π (liftTerm (T := T) P.s) (liftTerm (T := T) P.t)

private def homQ (P : Presentation T) (B : T.Algebra) :
    (objQ P ⟶ B) ≃ (P ⟶ (embed T).obj B) where
  toFun f := ⟨T.adj.homEquiv P.X B (projQ P ≫ f), (solution_iff P B _).mpr
    ((factors P B _).mpr (coequalizer.condition_assoc _ _ f))⟩
  invFun g := coequalizer.desc ((T.adj.homEquiv P.X B).symm g.val)
    ((factors P B _).mp (by
      erw [Equiv.apply_symm_apply]; exact (solution_iff P B _).mp g.property))
  left_inv f := by
    apply coequalizer.hom_ext
    rw [coequalizer.π_desc, Equiv.symm_apply_apply]
  right_inv g := by
    apply Subtype.ext
    change T.adj.homEquiv P.X B (coequalizer.π _ _ ≫ coequalizer.desc _ _) = g.val
    rw [coequalizer.π_desc]
    exact (T.adj.homEquiv P.X B).apply_symm_apply g.val

private theorem naturalQ (P : Presentation T) (B D : T.Algebra) (g : B ⟶ D)
    (f : objQ P ⟶ B) : homQ P D (f ≫ g) = homQ P B f ≫ (embed T).map g := by
  apply Subtype.ext
  change T.adj.homEquiv P.X D (projQ P ≫ f ≫ g) =
    T.adj.homEquiv P.X B (projQ P ≫ f) ≫ T.forget.map g
  rw [← Category.assoc, T.adj.homEquiv_naturality_right]

theorem OMA.solution : type_of% @OMA.S_mo_297888.main := by
  intro C _ T _ rel whisk monoT epiQ
  let r : Reflective (embed T) :=
    { map_injective := fun {A B} f g h =>
        CategoryTheory.Monad.Algebra.Hom.ext (congrArg Subtype.val h)
      map_surjective := fun {A B} f =>
        ⟨⟨f.val, (model A B _).mp ((solution_iff (graph A) B _).mp f.property)⟩,
          Subtype.ext rfl⟩
      L := Adjunction.leftAdjointOfEquiv (G := embed T) (F_obj := objQ) homQ naturalQ
      adj := Adjunction.adjunctionOfEquivLeft (G := embed T) (F_obj := objQ) homQ naturalQ }
  letI : Reflective (embed T) := r
  refine ⟨embed T, r, fun _ => rfl, ?_, ?_, fun _ _ _ _ => Iff.rfl, ?_⟩
  · exact CategoryTheory.μ_iso_of_reflective (R := embed T)
  · exact (CategoryTheory.monadicOfReflective (R := embed T)).eqv
  intro P B f g
  have eq (k : r.L.obj P ⟶ B) : r.adj.homEquiv P B k = homQ P B k := by
    rw [Adjunction.homEquiv_unit]
    change homQ P (objQ P) (𝟙 _) ≫ (embed T).map k = _
    rw [← naturalQ, Category.id_comp]
  rw [eq, eq]
  change rel (T.adj.homEquiv P.X B (projQ P ≫ f))
    (T.adj.homEquiv P.X B (projQ P ≫ g)) ↔ _
  constructor
  · intro h
    apply epiQ (liftTerm (T := T) P.s) (liftTerm (T := T) P.t) f g
    have hh := whisk (𝟙 _) _ _ B.a (monoT _ _ h)
    rw [Category.id_comp, Category.id_comp] at hh
    erw [recover (projQ P ≫ f), recover (projQ P ≫ g)] at hh
    exact hh
  · intro h
    have hh := whisk (T.η.app P.X ≫ (projQ P).f) _ _ (𝟙 _) h
    erw [Category.comp_id, Category.comp_id, Category.assoc, Category.assoc] at hh
    erw [adjval (projQ P ≫ f), adjval (projQ P ≫ g)]
    exact hh
