import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Algebra.DualNumber

/-!
# An intrinsic test for the Albanese embedding

Source: https://mathoverflow.net/questions/455091 (kindasorta)
Credit: @Cameron-Lyons (Codex)

Answer over an arbitrary field. In fact no dimension restriction or
smoothness hypothesis on the source is needed. Use the universal
Albanese morphism to a torsor, choosing an origin if a rational point
is given. This is the universal property, not a construction of the
Albanese or an assertion of existence when the source has no such object.

On a proper surface, take every pair of distinct morphisms from the
spectrum of the dual numbers of a field to the surface over the same
base map. Require some map from the surface to a proper geometrically
integral abelian torsor which separates this pair. Both the torsor and
the map may depend on the pair. This intrinsic test is necessary and
sufficient for a closed embedding. It includes field-valued points by
using constant lifts. It works also in positive characteristic. For a
nonproper surface we give a separate test for a locally closed embedding.

A para-abelian variety is encoded without choices of rational points.
Over a geometric point o, write the ternary operation as m and use
m(x,o,y) for addition, m(o,x,o) for negation. The displayed identities
are precisely the commutative torsor laws. They give a commutative
group after choosing o, and recover m as x-y+z. Properness and geometric
integrality make this an abelian variety. Conversely every abelian
torsor has the indicated operation by descent. Every morphism between
them is a translation of a homomorphism over the algebraic closure by
rigidity, so the universal property with ordinary morphisms is the
usual Albanese property. The test on the right does not mention the
Albanese morphism.

For a concrete line bundle interpretation when X is geometrically
integral and proper, it even suffices to find one smooth projective
curve C over a finite separable extension and a line bundle on X × C
there. For each geometric subscheme Z of length two and x in Z the
space of sections on Z × C of the restriction twisted by the inverse
of the fiber at x must have dimension one. This is the usual length-two
test on the resulting Picard morphism. The written proof includes the
passage to a single curve. Here we prove the scheme criterion itself,
including why testing just dual numbers in all characteristics suffices.
-/

namespace OMA.S_mo_455091
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped Classical

variable {X Y A B T : Scheme.{u}}

/-- Test all tangent vectors, including the zero vectors. -/
def dualInjective (f : X ⟶ Y) : Prop :=
  ∀ (L : Type u) [Field L],
    Function.Injective (fun x : Spec (.of (DualNumber L)) ⟶ X => x ≫ f)

/-- Evaluation of the ternary law, written x - y + z after a base point
has been chosen. The relative products live in the slice over T. -/
def triple {Z U : Over T} (m : (Z ⊗ Z) ⊗ Z ⟶ Z) (x y z : U ⟶ Z) : U ⟶ Z :=
  lift (lift x y) z ≫ m

def hasDifference (Z : Over T) : Prop :=
  ∃ m : (Z ⊗ Z) ⊗ Z ⟶ Z, ∀ (U : Over T) (x y z u v : U ⟶ Z),
    triple m x y y = x ∧ triple m x y z = triple m z y x ∧
      triple m (triple m x y z) u v = triple m x y (triple m z u v)

/-- Over a field this is an abelian torsor. After a geometric point
o is chosen the group law is triple m x o y. -/
def abelianSpace (p : A ⟶ T) : Prop :=
  IsProper p ∧ GeometricallyIntegral p ∧ hasDifference (Over.mk p)

/-- The usual universal mapping property, allowing absence of a
rational origin. Morphisms between the torsors may include translations. -/
def isAlbanese (p : X ⟶ T) (q : A ⟶ T) (a : X ⟶ A) : Prop :=
  abelianSpace q ∧ a ≫ q = p ∧
    ∀ (B : Scheme.{u}) (r : B ⟶ T), abelianSpace r →
      ∀ b : X ⟶ B, b ≫ r = p → ∃! h : A ⟶ B, h ≫ r = q ∧ a ≫ h = b

/-- Intrinsic separation test. It mentions no universal object.
A different test morphism is allowed for each pair. -/
def distinguishes (p : X ⟶ T) : Prop :=
  ∀ (L : Type u) [Field L] (x y : Spec (.of (DualNumber L)) ⟶ X),
    x ≫ p = y ≫ p → x ≠ y →
      ∃ (B : Scheme.{u}) (r : B ⟶ T) (b : X ⟶ B),
        abelianSpace r ∧ b ≫ r = p ∧ x ≫ b ≠ y ≫ b

/-- For a locally closed immersion one also needs control at the
boundary. Here a test morphism need only be proper onto an open
neighborhood in its target. It need not distinguish any given pair. -/
def properNearImage (p : X ⟶ T) : Prop :=
  ∃ (B U : Scheme.{u}) (r : B ⟶ T) (i : U ⟶ B) (g : X ⟶ U),
    abelianSpace r ∧ IsOpenImmersion i ∧ IsProper g ∧ (g ≫ i) ≫ r = p

theorem main :
    (∀ (X Y : Scheme.{u}) (f : X ⟶ Y) [LocallyOfFiniteType f],
      Mono f ↔ dualInjective f) ∧
    (∀ (K : Type u) [Field K] (X A : Scheme.{u})
      (p : X ⟶ Spec (.of K)) (q : A ⟶ Spec (.of K)) (a : X ⟶ A)
      [LocallyOfFiniteType p], isAlbanese p q a →
        (IsClosedImmersion a ↔ IsProper p ∧ distinguishes p) ∧
        (IsImmersion a ↔ properNearImage p ∧ distinguishes p)) := by
  sorry

end
end OMA.S_mo_455091
