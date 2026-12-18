import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Opposites
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Yoneda

/-!
# MathOverflow 417789: Relative completion of a cocomplete category

Reference: https://mathoverflow.net/questions/417789

We formalize the presheaf construction of Joyal's relative completion embedding
`j = coyoneda.rightOp : C ⥤ (C ⥤ Type 0)ᵒᵖ` for any small category `C`:
1. Bicompleteness: the opposite copresheaf category `(C ⥤ Type 0)ᵒᵖ` has all small limits and all
   small colimits.
2. Full faithfulness and cocontinuity: `j : C ⥤ (C ⥤ Type 0)ᵒᵖ` is fully faithful, preserves all
   small colimits, and reflects all small colimits.
3. Canonical small-limit density: every object `X : (C ⥤ Type 0)ᵒᵖ` is the limit of the canonical
   diagram `CategoryOfElements.π X.unop ⋙ j` of representables.
4. Universal extension and uniqueness: for any complete category `D` and any functor `F : C ⥤ D`,
   there exists an extension `F' : (C ⥤ Type 0)ᵒᵖ ⥤ D` with `j ⋙ F' ≅ F`, and any two
   limit-preserving extensions `G₁, G₂ : (C ⥤ Type 0)ᵒᵖ ⥤ D` of `F` along `j` are naturally
   isomorphic (`G₁ ≅ G₂`).
-/

namespace OMA.S_mo_417789

open CategoryTheory CategoryTheory.Limits Opposite

/-- The presheaf relative completion embedding `j : C ⥤ (C ⥤ Type 0)ᵒᵖ`, defined as
`coyoneda.rightOp`. -/
abbrev relativeCompletionEmbedding (C : Type 0) [SmallCategory C] :
    C ⥤ (C ⥤ Type 0)ᵒᵖ :=
  coyoneda.rightOp

/-- Core theorems on the presheaf relative completion `j : C ⥤ (C ⥤ Type 0)ᵒᵖ`. -/
theorem main :
    -- (1) Bicompleteness of `(C ⥤ Type 0)ᵒᵖ`
    (∀ (C : Type 0) [SmallCategory C],
      HasLimits (C ⥤ Type 0)ᵒᵖ ∧ HasColimits (C ⥤ Type 0)ᵒᵖ) ∧
    -- (2) `j` is fully faithful, preserves all small colimits, and reflects all small colimits
    (∀ (C : Type 0) [SmallCategory C],
      Nonempty (relativeCompletionEmbedding C).FullyFaithful ∧
      PreservesColimits (relativeCompletionEmbedding C) ∧
      ReflectsColimits (relativeCompletionEmbedding C)) ∧
    -- (3) Every object `X : (C ⥤ Type 0)ᵒᵖ` is the canonical limit of representables under `j`
    (∀ (C : Type 0) [SmallCategory C] (X : (C ⥤ Type 0)ᵒᵖ),
      ∃ c : Cone (CategoryOfElements.π X.unop ⋙ relativeCompletionEmbedding C),
        c.pt = X ∧ Nonempty (IsLimit c)) ∧
    -- (4) Universal extension and uniqueness of limit-preserving extensions along `j`
    (∀ (C : Type 0) [SmallCategory C] (D : Type 0) [Category.{0} D] [HasLimits D] (F : C ⥤ D),
      (∃ F' : (C ⥤ Type 0)ᵒᵖ ⥤ D, Nonempty (relativeCompletionEmbedding C ⋙ F' ≅ F)) ∧
      (∀ (G₁ G₂ : (C ⥤ Type 0)ᵒᵖ ⥤ D) [PreservesLimits G₁] [PreservesLimits G₂],
        Nonempty (relativeCompletionEmbedding C ⋙ G₁ ≅ F) →
        Nonempty (relativeCompletionEmbedding C ⋙ G₂ ≅ F) →
        Nonempty (G₁ ≅ G₂))) := by
  sorry

end OMA.S_mo_417789
