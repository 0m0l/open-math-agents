import Mathlib

/-!
# Oplax monoidal functors as lax monoidal functors on opposite categories (1-categorical case)

Source: https://mathoverflow.net/questions/357958
This formalizes the 1-categorical results stated in the comments on the question:
- Comments [0] and [1]: an oplax monoidal functor `F : C ⥤ D` is equivalent to a lax monoidal
  functor `F.op : Cᵒᵖ ⥤ Dᵒᵖ` between the opposite monoidal categories (using Mathlib's
  `CategoryTheory.monoidalCategoryOp`), and this equivalence maps `(η, δ)` directly to `(η.op, δ.op)`.
- Comments [2] and [3]: promoting a lax (resp. oplax) monoidal functor to a strong monoidal functor
  (`Functor.Monoidal`) is a property (namely that `ε` and `μ`, resp. `η` and `δ`, are isomorphisms),
  with a unique extension when it exists; consequently `F.Monoidal ≃ F.op.Monoidal` compatibly with
  the oplax-to-lax equivalence.
- Comments [1], [2], and [4]: for any adjunction `adj : L ⊣ R`, lax monoidal structures on `R` are
  in bijection with oplax monoidal structures on `L` via the doctrinal mate formulas (expressed via
  `adj.homEquiv` and `adj.unit`), and this dualizes directly along `adj.op : R.op ⊣ L.op`; in
  particular, for a reflexive localization (resp. coreflexive colocalization) with strong monoidal
  left (resp. right) adjoint, the inclusion right (resp. left) adjoint inherits a canonical lax
  (resp. oplax) monoidal structure.
- Comment [6]: the oplax braiding compatibility for `F` matches the lax braiding compatibility for
  `F.op`, opposite monoidal categories inherit symmetry, and `op` preserves binary products in `Cat`
  (as a strong monoidal equivalence when the factors are monoidal).

Not formalized: the `∞`-categorical / `∞`-operad / `Cat_∞` statements from the question body and
comments.

Credit: @yhay81
-/

namespace OMA.S_mo_357958

open CategoryTheory MonoidalCategory BraidedCategory Opposite

universe v₁ v₂ u₁ u₂

theorem main :
    ∀ {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
      {D : Type u₂} [Category.{v₂} D] [MonoidalCategory.{v₂} D]
      (F : C ⥤ D),
      (∃ e : F.OplaxMonoidal ≃ F.op.LaxMonoidal,
        (∀ h : F.OplaxMonoidal,
          @Functor.LaxMonoidal.ε _ _ _ _ _ _ F.op (e h) =
            (@Functor.OplaxMonoidal.η _ _ _ _ _ _ F h).op ∧
          ∀ X Y : C,
            @Functor.LaxMonoidal.μ _ _ _ _ _ _ F.op (e h) (op X) (op Y) =
              (@Functor.OplaxMonoidal.δ _ _ _ _ _ _ F h X Y).op) ∧
        (∀ h : F.LaxMonoidal,
          ((∃ m : F.Monoidal, m.toLaxMonoidal = h) ↔
            IsIso (@Functor.LaxMonoidal.ε _ _ _ _ _ _ F h) ∧
            ∀ X Y : C, IsIso (@Functor.LaxMonoidal.μ _ _ _ _ _ _ F h X Y)) ∧
          ∀ m₁ m₂ : F.Monoidal,
            m₁.toLaxMonoidal = h → m₂.toLaxMonoidal = h → m₁ = m₂) ∧
        (∀ h : F.OplaxMonoidal,
          ((∃ m : F.Monoidal, m.toOplaxMonoidal = h) ↔
            IsIso (@Functor.OplaxMonoidal.η _ _ _ _ _ _ F h) ∧
            ∀ X Y : C, IsIso (@Functor.OplaxMonoidal.δ _ _ _ _ _ _ F h X Y)) ∧
          ∀ m₁ m₂ : F.Monoidal,
            m₁.toOplaxMonoidal = h → m₂.toOplaxMonoidal = h → m₁ = m₂) ∧
        (∃ eM : F.Monoidal ≃ F.op.Monoidal,
          ∀ m : F.Monoidal, (eM m).toLaxMonoidal = e m.toOplaxMonoidal) ∧
        (∀ [BraidedCategory.{v₁} C] [BraidedCategory.{v₂} D] (h : F.OplaxMonoidal),
          (∀ X Y : C,
            @Functor.OplaxMonoidal.δ _ _ _ _ _ _ F h X Y ≫ (β_ (F.obj X) (F.obj Y)).hom =
              F.map (β_ X Y).hom ≫ @Functor.OplaxMonoidal.δ _ _ _ _ _ _ F h Y X) ↔
          (∀ X Y : C,
            (β_ (F.op.obj (op X)) (F.op.obj (op Y))).hom ≫
                @Functor.LaxMonoidal.μ _ _ _ _ _ _ F.op (e h) (op Y) (op X) =
              @Functor.LaxMonoidal.μ _ _ _ _ _ _ F.op (e h) (op X) (op Y) ≫
                F.op.map (β_ (op X) (op Y)).hom))) ∧
      (∀ [SymmetricCategory.{v₁} C] (X Y : Cᵒᵖ),
        (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)) ∧
      (∀ {C₁ : Type u₁} [Category.{v₁} C₁] [MonoidalCategory.{v₁} C₁]
        {C₂ : Type u₂} [Category.{v₂} C₂] [MonoidalCategory.{v₂} C₂],
        ∃ E : (C₁ × C₂)ᵒᵖ ≌ C₁ᵒᵖ × C₂ᵒᵖ, Nonempty E.functor.Monoidal) ∧
      (∀ {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R),
        (∃ ea : R.LaxMonoidal ≃ L.OplaxMonoidal,
          ∀ hR : R.LaxMonoidal,
            @Functor.OplaxMonoidal.η _ _ _ _ _ _ L (ea hR) =
              (adj.homEquiv (𝟙_ C) (𝟙_ D)).symm
                (@Functor.LaxMonoidal.ε _ _ _ _ _ _ R hR) ∧
            ∀ X Y : C,
              @Functor.OplaxMonoidal.δ _ _ _ _ _ _ L (ea hR) X Y =
                (adj.homEquiv (X ⊗ Y) (L.obj X ⊗ L.obj Y)).symm
                  ((adj.unit.app X ⊗ₘ adj.unit.app Y) ≫
                    @Functor.LaxMonoidal.μ _ _ _ _ _ _ R hR (L.obj X) (L.obj Y))) ∧
        (Nonempty R.op.OplaxMonoidal ↔ Nonempty L.op.LaxMonoidal) ∧
        (∀ [IsIso adj.counit] [L.Monoidal], Nonempty R.LaxMonoidal) ∧
        (∀ [IsIso adj.unit] [R.Monoidal], Nonempty L.OplaxMonoidal)) := by
  sorry

end OMA.S_mo_357958
