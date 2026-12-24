import Mathlib

/-!
# Strict functoriality of sheaf pushforward, preservation of injectives, and coherent left adjoints

Source: https://mathoverflow.net/questions/481406
This formalizes the 1-categorical facts asserted in comment [2] (and the coherence remark in
comment [5]) on the question:
1. For topological spaces `X, Y, Z : TopCat.{w}` and coefficient category `A : Type u`
   (`[Category.{v} A]`), sheaf pushforward `TopCat.Sheaf.pushforward A` is strictly functorial:
   `pushforward A f ⋙ pushforward A g = pushforward A (f ≫ g)`,
   `pushforward A (𝟙 X) = 𝟭 (X.Sheaf A)`, and pointwise
   `((pushforward A g).obj ((pushforward A f).obj F)).1.obj (op W) = F.1.obj (op ((Opens.map (f ≫ g)).obj W))`.
   Moreover, when `A` is abelian with sheafification on `X, Y, Z`, pushforward lifts strictly
   degreewise to cochain complexes `CochainComplex (X.Sheaf A) ℤ`.
2. Right adjoints of monomorphism-preserving functors preserve injective objects (and hence
   preserve degreewise injective cochain complexes): if `adj : L ⊣ R` and
   `Limits.PreservesMonomorphisms L`, then `Injective I` implies `Injective (R.obj I)`.
3. Taking left adjoints is contravariantly pseudofunctorial: given strict composition of right
   adjoints `R₂ ⋙ R₁ = R₁₂`, `R₃ ⋙ R₂ = R₂₃`, and `R₃ ⋙ R₂ ⋙ R₁ = R₁₂₃` with chosen left
   adjoints `L₁ ⊣ R₁`, `L₂ ⊣ R₂`, `L₃ ⊣ R₃`, `L₁₂ ⊣ R₁₂`, `L₂₃ ⊣ R₂₃`, `L₁₂₃ ⊣ R₁₂₃`, there are
   canonical natural isomorphisms `L_id ≅ 𝟭 _` (when `L_id ⊣ 𝟭 _`), `e₁₂ : L₁ ⋙ L₂ ≅ L₁₂`,
   `e₂₃ : L₂ ⋙ L₃ ≅ L₂₃`, `e₁_₂₃ : L₁ ⋙ L₂₃ ≅ L₁₂₃`, and `e₁₂_₃ : L₁₂ ⋙ L₃ ≅ L₁₂₃`
   uniquely characterized by compatibility with the adjunction units, and satisfying the
   associativity coherence pentagon
   `(Functor.associator L₁ L₂ L₃).hom ≫ Functor.whiskerLeft L₁ e₂₃.hom ≫ e₁_₂₃.hom = Functor.whiskerRight e₁₂.hom L₃ ≫ e₁₂_₃.hom`.

Not formalized: the `∞`-categorical functor `Sh(-, Λ) : Schᵒᵖ → Prᴸ` on étale sites from the
question body.

Credit: @yhay81
-/

namespace OMA.S_mo_481406

open CategoryTheory Limits Opposite TopologicalSpace

universe w v u v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

theorem main :
    (∀ {A : Type u} [Category.{v} A] {X Y Z : TopCat.{w}} (f : X ⟶ Y) (g : Y ⟶ Z),
      TopCat.Sheaf.pushforward A f ⋙ TopCat.Sheaf.pushforward A g =
        TopCat.Sheaf.pushforward A (f ≫ g) ∧
      TopCat.Sheaf.pushforward A (𝟙 X) = 𝟭 (X.Sheaf A) ∧
      (∀ (F : X.Sheaf A) (W : Opens Z),
        ((TopCat.Sheaf.pushforward A g).obj ((TopCat.Sheaf.pushforward A f).obj F)).1.obj (op W) =
          F.1.obj (op ((Opens.map (f ≫ g)).obj W)))) ∧
    (∀ {A : Type u} [Category.{v} A] [Abelian A]
      {X Y Z : TopCat.{w}}
      [HasSheafify (Opens.grothendieckTopology X) A]
      [HasSheafify (Opens.grothendieckTopology Y) A]
      [HasSheafify (Opens.grothendieckTopology Z) A]
      (f : X ⟶ Y) (g : Y ⟶ Z)
      [(TopCat.Sheaf.pushforward A f).PreservesZeroMorphisms]
      [(TopCat.Sheaf.pushforward A g).PreservesZeroMorphisms]
      [(TopCat.Sheaf.pushforward A (f ≫ g)).PreservesZeroMorphisms]
      [(TopCat.Sheaf.pushforward A (𝟙 X)).PreservesZeroMorphisms],
      (TopCat.Sheaf.pushforward A f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          (TopCat.Sheaf.pushforward A g).mapHomologicalComplex (ComplexShape.up ℤ) =
        (TopCat.Sheaf.pushforward A (f ≫ g)).mapHomologicalComplex (ComplexShape.up ℤ) ∧
      (TopCat.Sheaf.pushforward A (𝟙 X)).mapHomologicalComplex (ComplexShape.up ℤ) =
        𝟭 (CochainComplex (X.Sheaf A) ℤ)) ∧
    (∀ {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
      {L : C₁ ⥤ C₂} {R : C₂ ⥤ C₁} (_adj : L ⊣ R) [L.PreservesMonomorphisms]
      (I : C₂) [Injective I],
      Injective (R.obj I) ∧
      (∀ [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [R.PreservesZeroMorphisms]
        (K : CochainComplex C₂ ℤ),
        (∀ n : ℤ, Injective (K.X n)) →
          ∀ n : ℤ, Injective (((R.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).X n))) ∧
    (∀ {C₁ : Type u₁} [Category.{v₁} C₁] {L_id : C₁ ⥤ C₁},
      (L_id ⊣ 𝟭 C₁) → Nonempty (L_id ≅ 𝟭 C₁)) ∧
    (∀ {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
      {C₃ : Type u₃} [Category.{v₃} C₃] {C₄ : Type u₄} [Category.{v₄} C₄]
      {L₁ : C₁ ⥤ C₂} {R₁ : C₂ ⥤ C₁} (adj₁ : L₁ ⊣ R₁)
      {L₂ : C₂ ⥤ C₃} {R₂ : C₃ ⥤ C₂} (adj₂ : L₂ ⊣ R₂)
      {L₃ : C₃ ⥤ C₄} {R₃ : C₄ ⥤ C₃} (adj₃ : L₃ ⊣ R₃)
      {L₁₂ : C₁ ⥤ C₃} (adj₁₂ : L₁₂ ⊣ R₂ ⋙ R₁)
      {L₂₃ : C₂ ⥤ C₄} (adj₂₃ : L₂₃ ⊣ R₃ ⋙ R₂)
      {L₁₂₃ : C₁ ⥤ C₄} (adj₁₂₃ : L₁₂₃ ⊣ R₃ ⋙ R₂ ⋙ R₁),
      ∃ (e₁₂ : L₁ ⋙ L₂ ≅ L₁₂) (e₂₃ : L₂ ⋙ L₃ ≅ L₂₃)
        (e₁_₂₃ : L₁ ⋙ L₂₃ ≅ L₁₂₃) (e₁₂_₃ : L₁₂ ⋙ L₃ ≅ L₁₂₃),
        (Functor.associator L₁ L₂ L₃).hom ≫
            Functor.whiskerLeft L₁ e₂₃.hom ≫ e₁_₂₃.hom =
          Functor.whiskerRight e₁₂.hom L₃ ≫ e₁₂_₃.hom ∧
        (∀ X : C₁, (adj₁.comp adj₂).unit.app X ≫ (R₂ ⋙ R₁).map (e₁₂.hom.app X) =
          adj₁₂.unit.app X) ∧
        (∀ X : C₁, (adj₁.comp adj₂₃).unit.app X ≫ (R₃ ⋙ R₂ ⋙ R₁).map (e₁_₂₃.hom.app X) =
          adj₁₂₃.unit.app X)) := by
  sorry

end OMA.S_mo_481406
