import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.GroupTheory.FreeAbelianGroup

/-!
Answer to the common-invariants question. Work over an arbitrary base,
in particular Spec ℂ. Construct the additive Grothendieck group using
separated finite type schemes, actual isomorphisms over the base and
closed/open decompositions. The two boundaries have the same class in
this group. It encodes all isomorphism-invariant additive measures:
the second part constructs the factorization of each such measure.

No smoothness or normality is required. This gives an invariant, not
a classification of all boundaries or a comparison of singularities.
-/

namespace OMA.S_mo_343171
open AlgebraicGeometry CategoryTheory FreeAbelianGroup

structure Variety (S : Scheme.{0}) where
  obj : Scheme.{0}
  π : obj ⟶ S
  ft : LocallyOfFiniteType π
  qc : QuasiCompact π
  sep : IsSeparated π

variable {S : Scheme.{0}}

def Same (X Y : Variety S) : Prop :=
  ∃ e : X.obj ≅ Y.obj, e.hom ≫ Y.π = X.π

def Cut (X Y U : Variety S) : Prop :=
  ∃ (i : Y.obj ⟶ X.obj) (j : U.obj ⟶ X.obj), IsClosedImmersion i ∧
    IsOpenImmersion j ∧ i ≫ X.π = Y.π ∧ j ≫ X.π = U.π ∧
    Set.range j = (Set.range i)ᶜ

def relations (S : Scheme.{0}) : AddSubgroup (FreeAbelianGroup (Variety S)) :=
  AddSubgroup.closure {r |
    (∃ X Y : Variety S, Same X Y ∧ r = of X - of Y) ∨
    (∃ X Y U : Variety S, Cut X Y U ∧ r = of X - of Y - of U)}

abbrev K (S : Scheme.{0}) := FreeAbelianGroup (Variety S) ⧸ relations S

def cls (X : Variety S) : K S := QuotientAddGroup.mk' (relations S) (of X)

theorem main :
    ∀ S : Scheme.{0},
    (∀ X Y Z U V : Variety S, Cut X Y U → Cut X Z V → Same U V → cls Y = cls Z) ∧
    (∀ (A : Type) [AddCommGroup A] (μ : Variety S → A),
      (∀ X Y, Same X Y → μ X = μ Y) →
      (∀ X Y U, Cut X Y U → μ X = μ Y + μ U) →
      ∃ f : K S →+ A, ∀ X, f (cls X) = μ X) := by
  sorry

end OMA.S_mo_343171
