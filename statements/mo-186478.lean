import Mathlib

/-!
# The long exact sequence in ordinary sheaf cohomology

Ilya Tsindlekht, answer to Sheaf cohomology on non paracompact topological spaces.
https://mathoverflow.net/questions/186478
https://mathoverflow.net/a/187255

A short exact sequence of abelian sheaves induces a long exact sequence in
ordinary sheaf cohomology on any topological space. We use its Ext model,
with the constant integer sheaf as the first argument.
-/

universe u

open CategoryTheory CategoryTheory.Abelian TopologicalSpace

namespace OMA.S_mo_186478

scoped instance sheafHasExt (X : TopCat.{u}) :
    HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  hasExt_of_enoughInjectives _

theorem main :
    ∀ (X : TopCat.{u})
      (S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})),
      S.ShortExact →
      ∃ δ : ∀ n : ℕ, Sheaf.H S.X₃ n →+ Sheaf.H S.X₁ (n + 1),
        Function.Injective (Sheaf.H.map S.f 0) ∧
        ∀ n : ℕ,
          Function.Exact (Sheaf.H.map S.f n) (Sheaf.H.map S.g n) ∧
          Function.Exact (Sheaf.H.map S.g n) (δ n) ∧
          Function.Exact (δ n) (Sheaf.H.map S.f (n + 1)) := by
  sorry

end OMA.S_mo_186478
