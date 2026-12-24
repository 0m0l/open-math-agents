import Mathlib

/-!
# Equivalence of comonadicity, conservativity, and faithfulness for 1-topos inverse image functors

Source: https://mathoverflow.net/q/99616 (comment [1] on the question, first comment
by Mike Shulman).

In discussing whether a morphism of locales inducing a conservative pullback on
infinity-toposes can be detected topologically, comment [1] recalls the classical
1-topos characterization: for a geometric morphism `f` between 1-toposes, it is
equivalent for the inverse image functor `f*` to be:
1. comonadic (`Nonempty (ComonadicLeftAdjoint f*)`),
2. conservative (`f*.ReflectsIsomorphisms`), and
3. faithful (`f*.Faithful`).

We state this equivalence both in the general categorical setting (any functor
`F : C ⥤ D` from a balanced category `C` with finite limits that has a right adjoint
and preserves finite limits) and specialized directly to Grothendieck 1-toposes
`Sheaf J₁ (Type w)` and `Sheaf J₂ (Type w)` with `[HasSheafify J₁ (Type w)]` and
`[HasSheafify J₂ (Type w)]` (where `Sheaf J₁ (Type w)` is automatically balanced and
has finite limits).

What is not stated: the question body's open-ended question about localic
infinity-toposes, and the remark about infinity-comonadicity and 0-truncated
infinity-functors.

Conventions: `CategoryTheory.ComonadicLeftAdjoint`, `Functor.ReflectsIsomorphisms`,
`Functor.Faithful`, `Functor.IsLeftAdjoint`, `Limits.PreservesFiniteLimits`,
`Balanced`, and `Sheaf J (Type w)` are Mathlib's standard definitions. Both
categories in the general statement share a Hom-universe `v` (matching Mathlib's
`Comonad.comonadicOfHasPreservesFSplitEqualizersOfReflectsIsomorphisms`), and both
Grothendieck sites share an object universe `u` so both sheaf categories share
Hom-universe `max u w` (for example, `SmallCategory` sites in `Type u` with sheaves
in `Type u`).

Credit: @yhay81
-/

namespace OMA.S_mo_99616

open CategoryTheory CategoryTheory.Limits

universe u u₁ u₂ v v₁ v₂ w

theorem main :
    (∀ (C : Type u₁) [Category.{v} C] [Balanced C] [HasFiniteLimits C]
      (D : Type u₂) [Category.{v} D]
      (F : C ⥤ D) [F.IsLeftAdjoint] [PreservesFiniteLimits F],
        (Nonempty (ComonadicLeftAdjoint F) ↔ F.ReflectsIsomorphisms) ∧
        (F.ReflectsIsomorphisms ↔ F.Faithful) ∧
        (Nonempty (ComonadicLeftAdjoint F) ↔ F.Faithful)) ∧
    (∀ (C₁ : Type u) [Category.{v₁} C₁] (J₁ : GrothendieckTopology C₁)
      [HasSheafify J₁ (Type w)]
      (C₂ : Type u) [Category.{v₂} C₂] (J₂ : GrothendieckTopology C₂)
      [HasSheafify J₂ (Type w)]
      (fStar : Sheaf J₁ (Type w) ⥤ Sheaf J₂ (Type w))
      [fStar.IsLeftAdjoint] [PreservesFiniteLimits fStar],
        (Nonempty (ComonadicLeftAdjoint fStar) ↔ fStar.ReflectsIsomorphisms) ∧
        (fStar.ReflectsIsomorphisms ↔ fStar.Faithful) ∧
        (Nonempty (ComonadicLeftAdjoint fStar) ↔ fStar.Faithful)) := by
  sorry

end OMA.S_mo_99616
