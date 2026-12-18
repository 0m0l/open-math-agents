import Mathlib

/-!
# Right transfer of a model structure to operad algebras

Source: https://mathoverflow.net/questions/195711

The question asks for conditions under which the free–forgetful adjunction
for operad algebras transfers the model structure to the algebras, with weak
equivalences and fibrations detected by the forgetful functor, without a
pushout-product hypothesis. We formalize the general transfer criterion from
the discussion, using the full relative cell class in the small object argument.

Let `L : C ⥤ D` be left adjoint to `U : D ⥤ C`, where `C` is a model
category and `D` has finite limits and colimits. Let `I` and `J` be generating
cofibrations and generating trivial cofibrations of `C`, in the sense that
their right lifting classes are respectively the trivial fibrations and the
fibrations. Suppose their images under `L` permit the small object argument.
There is a model structure on `D` in which `U` detects and preserves weak
equivalences and fibrations if and only if `U` sends every transfinite
composition of pushouts of coproducts of maps in `L(J)` to a weak equivalence.
This applies to a free–forgetful adjunction for operad algebras by verifying
the stated hypotheses and the relative cell condition for that adjunction.
-/

namespace OMA.S_mo_195711

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty HomotopicalAlgebra

universe w v₁ v₂ u₁ u₂

theorem main : ∀ {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [ModelCategory C] [HasFiniteLimits D] [HasFiniteColimits D]
    {L : C ⥤ D} {U : D ⥤ C} (adj : L ⊣ U)
    (I J : MorphismProperty C)
    (hI : I.rlp = trivialFibrations C) (hJ : J.rlp = fibrations C)
    [HasSmallObjectArgument.{w} (I.strictMap L)]
    [HasSmallObjectArgument.{w} (J.strictMap L)],
    (∃ M : ModelCategory D,
      @weakEquivalences D _ M.categoryWithWeakEquivalences = (weakEquivalences C).inverseImage U ∧
      @fibrations D _ M.categoryWithFibrations = (fibrations C).inverseImage U) ↔
    transfiniteCompositions.{w} (coproducts.{w} (J.strictMap L)).pushouts ≤
      (weakEquivalences C).inverseImage U := by
  sorry

end OMA.S_mo_195711
