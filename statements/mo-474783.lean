import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Endomorphism k-algebra of a fiber functor into k-modules and canonical representation

Source: https://mathoverflow.net/questions/474783 (question body).

The question recalls Tannaka-Krein reconstruction `Rec(C, F) = End(F)` sending a category `C`
with a fiber functor `F` into `k`-modules to its `k`-algebra of natural endomorphisms `End(F)`.
Here we formalize the algebraic reconstruction properties for any commutative ring `k`, category
`C`, and functor `F : C ⥤ ModuleCat k`:
1. For each object `X : C`, evaluation at `X` defines a `k`-algebra homomorphism
   `ev : CategoryTheory.End F →ₐ[k] Module.End k (F.obj X)` with `ev η = (η.app X).hom` (making
   every `F.obj X` a module over `End(F)`).
2. The evaluations `{ev_X}` are jointly faithful: two natural endomorphisms agreeing at every
   object `X : C` are equal.
3. For every morphism `f : X ⟶ Y` in `C`, `F.map f` is `End(F)`-equivariant:
   `(F.map f).hom ((η.app X).hom v) = (η.app Y).hom ((F.map f).hom v)`.

Credit: @yhay81

Not stated here: monoidal / coalgebra (bialgebra) structure on `End(F)`, finite-dimensionality,
finite ring categories, and the 1-categorical or 2-categorical equivalence between `FBialg` and
`FRCF` / `Fib`.
-/

namespace OMA.S_mo_474783

open CategoryTheory

/-- For any commutative ring `k`, category `C`, and functor `F : C ⥤ ModuleCat k`, evaluation at
each object `X : C` gives a `k`-algebra homomorphism `CategoryTheory.End F →ₐ[k] Module.End k (F.obj X)`,
the family of evaluations is jointly faithful, and every `F.map f` intertwines the action of
`CategoryTheory.End F`. -/
theorem main :
    ∀ (k : Type*) [CommRing k] {C : Type*} [Category C] (F : C ⥤ ModuleCat k),
      (∀ X : C, ∃ ev : CategoryTheory.End F →ₐ[k] Module.End k (F.obj X),
        ∀ η : CategoryTheory.End F, ev η = (η.app X).hom) ∧
      (∀ η θ : CategoryTheory.End F, (∀ X : C, (η.app X).hom = (θ.app X).hom) → η = θ) ∧
      (∀ {X Y : C} (f : X ⟶ Y) (η : CategoryTheory.End F) (v : F.obj X),
        (F.map f).hom ((η.app X).hom v) = (η.app Y).hom ((F.map f).hom v)) := by
  sorry

end OMA.S_mo_474783
