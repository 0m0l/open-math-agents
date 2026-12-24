import Mathlib

/-!
# Johnstone Lemma C2.1.6 for sifted coverages: supersieve and pullback closure

Source: https://mathoverflow.net/q/515360 (background lemma stated in the question body, cited from
Johnstone, Sketches of an Elephant, Lemma C2.1.6).

Given a category `C` and a family of sieves `J : ∀ c : C, Set (Sieve c)` satisfying the coverage
pullback-refinement axiom:
  for every `f : c' ⟶ c` and `U ∈ J c`, there exists `U' ∈ J c'` with `U' ≤ U.pullback f`,
we prove that for every presheaf `A : Cᵒᵖ ⥤ Type w` satisfying `Presieve.IsSheafFor A (U : Presieve c)`
for all `U ∈ J c`:
1. (Johnstone C2.1.6) For every `c : C`, `U ∈ J c`, and sieve `U'` on `c` with `U ≤ U'`, `A` also
   satisfies `Presieve.IsSheafFor A (U' : Presieve c)`.
2. The supersieve closure `supersetClosure J c = {U' | ∃ U ∈ J c, U ≤ U'}` is closed under both
   supersieves and pullbacks, and has the exact same sheaves as `J`.
3. The pullback closure `pullbackClosure J c = {V | ∃ d (f : c ⟶ d) U ∈ J d, V = U.pullback f}`
   has the exact same sheaves as `J`.

We map sieves, pullbacks, and the sheaf condition directly to Mathlib's `CategoryTheory.Sieve`,
`Sieve.pullback`, and `CategoryTheory.Presieve.IsSheafFor`. We do not formalize the
infinity-categorical generalization asked about in the open question.

Credit: @yhay81
-/

namespace OMA.S_mo_515360

open CategoryTheory Opposite

universe u v w

/-- The pullback-refinement axiom for a coverage of sieves `J` on `C`. -/
def HasCoverageRefinement {C : Type u} [Category.{v} C] (J : ∀ c : C, Set (Sieve c)) : Prop :=
  ∀ ⦃c c' : C⦄ (f : c' ⟶ c) ⦃U : Sieve c⦄, U ∈ J c → ∃ U' ∈ J c', U' ≤ U.pullback f

/-- A presheaf `A : Cᵒᵖ ⥤ Type w` is a sheaf for a collection of sieves `J` if it satisfies the
unique amalgamation condition for every sieve `U ∈ J c`. -/
def IsCoverageSheaf {C : Type u} [Category.{v} C] (J : ∀ c : C, Set (Sieve c))
    (A : Cᵒᵖ ⥤ Type w) : Prop :=
  ∀ ⦃c : C⦄ ⦃U : Sieve c⦄, U ∈ J c → Presieve.IsSheafFor A (U : Presieve c)

/-- Closure of `J` under supersieves. -/
def supersetClosure {C : Type u} [Category.{v} C] (J : ∀ c : C, Set (Sieve c))
    (c : C) : Set (Sieve c) :=
  {U' : Sieve c | ∃ U ∈ J c, U ≤ U'}

/-- Closure of `J` under pullbacks along arbitrary morphisms. -/
def pullbackClosure {C : Type u} [Category.{v} C] (J : ∀ c : C, Set (Sieve c))
    (c : C) : Set (Sieve c) :=
  {V : Sieve c | ∃ (d : C) (f : c ⟶ d) (U : Sieve d), U ∈ J d ∧ V = U.pullback f}

theorem main : ∀ {C : Type u} [Category.{v} C] (J : ∀ c : C, Set (Sieve c)), HasCoverageRefinement J → (∀ ⦃c c' : C⦄ (f : c' ⟶ c) ⦃U : Sieve c⦄, U ∈ supersetClosure J c → U.pullback f ∈ supersetClosure J c') ∧ (∀ (A : Cᵒᵖ ⥤ Type w), IsCoverageSheaf J A → ∀ ⦃c : C⦄ ⦃U U' : Sieve c⦄, U ∈ J c → U ≤ U' → Presieve.IsSheafFor A (U' : Presieve c)) ∧ (∀ (A : Cᵒᵖ ⥤ Type w), IsCoverageSheaf (supersetClosure J) A ↔ IsCoverageSheaf J A) ∧ (∀ (A : Cᵒᵖ ⥤ Type w), IsCoverageSheaf (pullbackClosure J) A ↔ IsCoverageSheaf J A) := by sorry

end OMA.S_mo_515360
