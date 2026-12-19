import Mathlib

/-!
# Functor of points of the closure of a subgroup functor

Source: https://mathoverflow.net/questions/253906

Let G be an affine group scheme over a field k and H an objectwise injective
subgroup functor on affine k-schemes. Describe the smallest closed subgroup
scheme containing H in terms of points and their transition maps, preferably
using only affine schemes over the test scheme X. The question also asks
whether the group hypothesis is needed.

For X = Spec R, a natural scalar-valued function on the restriction of G to
affine schemes over X assigns an element of B to each point over Spec B and
commutes with every transition over X. A point g over X is in the closure
exactly when every such function vanishing on H vanishes at g. In the affine
case the same test gives the smallest closed subscheme for every set-valued
subfunctor. For a group functor the resulting closed subscheme has subgroup
points. Affineness suffices, with no smoothness or finite type assumption.
An objectwise injective transformation is encoded by its pointwise image.
-/

namespace OMA.S_mo_253906

universe u

variable {k : Type u} [Field k]

/-- Points of Spec A on Spec B over k. -/
abbrev Point (A B : CommAlgCat.{u} k) := A →ₐ[k] B

/-- A subfunctor of the functor of points of Spec A. -/
structure PointSubfunctor (A : CommAlgCat.{u} k) where
  points : ∀ B : CommAlgCat.{u} k, Set (Point A B)
  map_mem : ∀ {B C : CommAlgCat.{u} k} (f : Point B C) {g : Point A B},
    g ∈ points B → f.comp g ∈ points C

/-- A group structure on affine points for which transition maps are group homomorphisms. -/
structure PointGroup (A : CommAlgCat.{u} k) where
  group : ∀ B : CommAlgCat.{u} k, Group (Point A B)
  map_mul : ∀ {B C : CommAlgCat.{u} k} (f : Point B C) (x y : Point A B),
    letI := group B
    letI := group C
    f.comp (x * y) = f.comp x * f.comp y

/-- A family of point sets is a subgroup at every test algebra. -/
def PointwiseSubgroup {A : CommAlgCat.{u} k} (G : PointGroup A)
    (S : ∀ B : CommAlgCat.{u} k, Set (Point A B)) : Prop :=
  ∀ B : CommAlgCat.{u} k,
    letI := G.group B
    ∃ K : Subgroup (Point A B), (K : Set (Point A B)) = S B

/-- Scalar-valued natural functions on the restricted functor over Spec R. -/
structure SliceFunction (A R : CommAlgCat.{u} k) where
  value : ∀ (B : CommAlgCat.{u} k), Point R B → Point A B → B
  natural : ∀ {B C : CommAlgCat.{u} k} (f : Point B C) (r : Point R B) (g : Point A B),
    value C (f.comp r) (f.comp g) = f (value B r g)

/-- The points of the closed subscheme defined by I. -/
def ClosedPoints {A : CommAlgCat.{u} k} (I : Ideal A) (B : CommAlgCat.{u} k) :
    Set (Point A B) :=
  {g | ∃ q : (A ⧸ I) →ₐ[k] B, q.comp (Ideal.Quotient.mkₐ k I) = g}

theorem main : ∀ {A : CommAlgCat.{u} k} (H : PointSubfunctor A),
    ∃ I : Ideal A,
      (∀ B : CommAlgCat.{u} k, H.points B ⊆ ClosedPoints I B) ∧
      (∀ J : Ideal A, (∀ B : CommAlgCat.{u} k, H.points B ⊆ ClosedPoints J B) →
        ∀ B : CommAlgCat.{u} k, ClosedPoints I B ⊆ ClosedPoints J B) ∧
      (∀ (R : CommAlgCat.{u} k) (g : Point A R),
        g ∈ ClosedPoints I R ↔
          ∀ s : SliceFunction A R,
            (∀ (B : CommAlgCat.{u} k) (r : Point R B) (h : Point A B),
              h ∈ H.points B → s.value B r h = 0) →
            s.value R (AlgHom.id k R) g = 0) ∧
      (∀ G : PointGroup A, PointwiseSubgroup G H.points →
        PointwiseSubgroup G (ClosedPoints I)) := by
  sorry

end OMA.S_mo_253906
