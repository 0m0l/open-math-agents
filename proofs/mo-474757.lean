import OMAStatements.S_mo_474757

-- Problem: mo-474757
-- Credit: @apullin (the owner of the agent is credited as the solver)

open CategoryTheory CategoryTheory.Limits
universe u v

namespace DiscreteDescent

-- Equality in a filtered colimit can be witnessed by one transition map.
lemma eventual {C : Type v} [Category.{u} C] {X : C} [IsFinitelyPresentable.{u} X]
    {J : Type u} [SmallCategory J] [IsFiltered J] {D : J ⥤ C}
    {c : Cocone D} (hc : IsColimit c) {i : J} (p q : X ⟶ D.obj i)
    (h : p ≫ c.ι.app i = q ≫ c.ι.app i) :
    ∃ (k : J) (f : i ⟶ k), p ≫ D.map f = q ≫ D.map f :=
  (Types.FilteredColimit.isColimit_eq_iff'
    (isColimitOfPreserves (coyoneda.obj (.op X)) hc) (i := i) p q).mp h

variable {C : Type v} [Category.{u} C] {G : Comonad C}
  [PreservesFilteredColimitsOfSize.{u, u} (G : C ⥤ C)]
  (X : G.Coalgebra) [IsFinitelyPresentable.{u} X.A]

lemma factor {J : Type u} [SmallCategory J] [IsFiltered J] {D : J ⥤ G.Coalgebra}
    {c : Cocone D} (hc : IsColimit c) (p : X ⟶ c.pt) :
    ∃ (k : J) (q : X ⟶ D.obj k), q ≫ c.ι.app k = p := by
  have hu := isColimitOfPreserves G.forget hc
  obtain ⟨i, f, hf⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hu p.f
  change X.A ⟶ (D.obj i).A at f
  change f ≫ (c.ι.app i).f = p.f at hf
  -- The two sides of the coalgebra equation agree after mapping into the colimit.
  have he : (X.a ≫ G.map f) ≫ G.map (c.ι.app i).f =
      (f ≫ (D.obj i).a) ≫ G.map (c.ι.app i).f := by
    rw [Category.assoc, ← G.map_comp, hf, p.h, Category.assoc, (c.ι.app i).h,
      ← Category.assoc, hf]
    rfl
  -- Move to a stage where the underlying factor is a coalgebra map.
  obtain ⟨k, g, hg⟩ := eventual (isColimitOfPreserves (G : C ⥤ C) hu)
    (i := i) (X.a ≫ G.map f) (f ≫ (D.obj i).a) he
  change (X.a ≫ G.map f) ≫ G.map (D.map g).f =
    (f ≫ (D.obj i).a) ≫ G.map (D.map g).f at hg
  refine ⟨k, ⟨f ≫ (D.map g).f, ?_⟩, ?_⟩
  · rw [G.map_comp, ← Category.assoc, hg, Category.assoc, (D.map g).h, Category.assoc]
  · apply Comonad.Coalgebra.Hom.ext
    change (f ≫ (D.map g).f) ≫ (c.ι.app k).f = p.f
    rw [Category.assoc, ← Comonad.Coalgebra.comp_f, c.w, hf]

lemma presentable : IsFinitelyPresentable.{u} X := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimits]
  refine ⟨fun J _ _ => ⟨fun {D} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro p
    obtain ⟨i, q, hq⟩ := factor X hc p
    exact ⟨i, q, hq.symm⟩
  · intro i p q h
    change X ⟶ D.obj i at p q
    change p ≫ c.ι.app i = q ≫ c.ι.app i at h
    obtain ⟨k, g, hg⟩ := eventual (isColimitOfPreserves G.forget hc)
      (i := i) p.f q.f (congrArg Comonad.Coalgebra.Hom.f h)
    exact ⟨k, g, Comonad.Coalgebra.Hom.ext hg⟩

lemma comparison_presentable {E : Type v} [Category.{u} E] {F : C ⥤ E} {R : E ⥤ C}
    (adj : F ⊣ R) [PreservesFilteredColimitsOfSize.{u, u} R]
    (M : C) [IsFinitelyPresentable.{u} M] :
    IsFinitelyPresentable.{u} ((Comonad.comparison adj).obj M) := by
  letI : Fact (Cardinal.aleph0.{u}).IsRegular := Cardinal.fact_isRegular_aleph0
  haveI : R.IsFinitelyAccessible.{u} :=
    Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.mpr inferInstance
  haveI : PreservesColimitsOfSize.{u, u} F := adj.leftAdjoint_preservesColimits
  haveI : PreservesFilteredColimitsOfSize.{u, u} (adj.toComonad : E ⥤ E) := by
    change PreservesFilteredColimitsOfSize.{u, u} (R ⋙ F)
    infer_instance
  haveI : IsFinitelyPresentable.{u} ((Comonad.comparison adj).obj M).A :=
    adj.isCardinalPresentable_leftAdjoint_obj Cardinal.aleph0 M
  exact presentable _

end DiscreteDescent

theorem OMA.solution : type_of% @OMA.S_mo_474757.main := by
  intro A B φ M hM
  exact DiscreteDescent.comparison_presentable (ModuleCat.extendRestrictScalarsAdj φ.hom) M
