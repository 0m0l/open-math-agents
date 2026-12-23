import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
import Mathlib.CategoryTheory.Sites.Sheaf

/-!
An ordinary sheaf model for *all* representations of the thin path
groupoid. The site is the classifying site, not the open-set site of X.
No smoothness in families is imposed on an ordinary functor.

Take G to be the thin path groupoid and b a set of base points meeting
every piecewise-smooth path component. One point per component suffices.
In that case only the thin LOOP GROUPS at those points are needed.
An object of the site is a small family of base points. A map consists
of a function of indexing sets and, at each index, a thin path class
between the corresponding base points. A family of maps covers exactly
when jointly surjective on indices, so even the empty family can cover
the empty object. Holonomies are retained, not quotiented by ordinary
homotopy.

The result works for every small groupoid and complete coefficient
category (in particular sets and vector spaces), and includes the
natural transformations. It makes no assertion identifying arbitrary
functors with smooth connections.
-/
namespace OMA.S_mo_282173
open CategoryTheory CategoryTheory.Limits

abbrev Site {G B : Type} [Groupoid.{0} G] (b : B → G) :=
  FormalCoproduct.{0} (InducedCategory G b)

theorem main :
    ∀ (G : Type) [Groupoid.{0} G] (B : Type) (b : B → G),
      (∀ x : G, ∃ y : B, Nonempty (b y ⟶ x)) →
      ∃ J : GrothendieckTopology (Site b),
        (∀ (X : Site b) (S : Sieve X), S ∈ J X ↔
          ∀ i : X.I, ∃ (Y : Site b) (f : Y ⟶ X) (j : Y.I), S f ∧ f.f j = i) ∧
        (∀ (A : Type 1) [Category.{0} A] [HasLimits A],
          Nonempty ((G ⥤ A) ≌ Sheaf J A)) := by
  sorry
end OMA.S_mo_282173
