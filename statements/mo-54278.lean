import Mathlib

namespace OMA.S_mo_54278

open AlgebraicTopology CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff

universe u

noncomputable abbrev singularChains :=
  (singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj (ModuleCat.of ℤ (ULift.{u} ℤ))

noncomputable abbrev Chain (X : TopCat.{u}) (k : ℕ) :=
  (singularChains.obj X).X k

noncomputable abbrev chainBoundary (X : TopCat.{u}) (k : ℕ) :
    Chain X (k + 1) →ₗ[ℤ] Chain X k :=
  ((singularChains.obj X).d (k + 1) k).hom

noncomputable abbrev pushChain {X Y : TopCat.{u}} (f : X ⟶ Y) (k : ℕ) :
    Chain X k →ₗ[ℤ] Chain Y k :=
  ((singularChains.map f).f k).hom

/-- For relative cycles, equality in integral singular homology of the pair. -/
def SameRelativeClass {A X : TopCat.{u}} (i : A ⟶ X) (k : ℕ)
    (c c' : Chain X k) : Prop :=
  ∃ (w : Chain X (k + 1)) (a : Chain A k),
    c - c' = chainBoundary X k w + pushChain i k a

def IsRelativeCycle {A X : TopCat.{u}} (i : A ⟶ X) (k : ℕ)
    (c : Chain X (k + 1)) : Prop :=
  ∃ a : Chain A k, chainBoundary X k c = pushChain i k a

abbrev subsetInclusion {X : Type u} [TopologicalSpace X] (s : Set X) :
    TopCat.of s ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- A fundamental cycle restricts at each specified interior point to a generator
of the relative homology at that point. -/
def IsFundamentalAt {X : Type u} [TopologicalSpace X] (k : ℕ)
    (s : Set X) (c : Chain (TopCat.of X) (k + 1)) : Prop :=
  ∀ x ∈ s,
    let i := subsetInclusion ({x}ᶜ : Set X)
    IsRelativeCycle i k c ∧
      (∀ y, IsRelativeCycle i k y →
        ∃ z : ℤ, SameRelativeClass i (k + 1) y (z • c)) ∧
      (∀ z : ℤ, SameRelativeClass i (k + 1) (z • c) 0 → z = 0)

section

variable {k : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) N]

abbrev Boundary (k : ℕ) (X : Type u) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (k + 1)) X] :=
  (𝓡∂ (k + 1)).boundary X

variable [ChartedSpace (EuclideanSpace ℝ (Fin k)) (Boundary k M)]
  [ChartedSpace (EuclideanSpace ℝ (Fin k)) (Boundary k N)]

noncomputable abbrev boundaryMap (φ : Boundary k M ≃ₘ⟮𝓡 k, 𝓡 k⟯ Boundary k N) :
    TopCat.of (Boundary k M) ⟶ TopCat.of (Boundary k N) :=
  TopCat.ofHom ⟨φ, φ.continuous⟩

noncomputable abbrev Glued (φ : Boundary k M ≃ₘ⟮𝓡 k, 𝓡 k⟯ Boundary k N) :=
  pushout (subsetInclusion (Boundary k M))
    (boundaryMap φ ≫ subsetInclusion (Boundary k N))

end

/--
Juan OS, Orientation of a glued manifold.
https://mathoverflow.net/questions/54278

If the orientations on the two pieces are induced by one orientation on their
gluing, the induced orientations on their common boundary are opposite under
the gluing diffeomorphism. This is the comparison clarified in comments
135452 and 135454. The conclusion says that the sum of the two boundary
fundamental cycles, transported to the second boundary, is a singular boundary.

The question asks for fundamental classes and cites the relative Mayer–Vietoris
direct sum. We use integral singular chains representing those classes. The
compatibility premise expresses that the two relative fundamental classes are
the components of the image of the global fundamental class in that direct sum.
We use ordinary global fundamental classes as in the question's use of absolute
top homology and Ryan Budney's linked compact-manifold formulation. Each
fundamental class is specified by its local generator condition at every
interior point, as in his follow-up comment.
https://math.stackexchange.com/a/20585

The oriented manifolds in the question use the usual Hausdorff, second-countable
smooth manifold convention. Their diffeomorphic boundaries are the boundary
subtypes with their induced smooth structures, expressed by smooth inclusions
with injective derivative. The gluing is their topological pushout. The
outward-first convention in the question is expressed by the usual connecting
map, taking the singular boundary of a lift of a relative cycle. The dimension
is written k + 1 since the comparison takes place in boundary degree k.
In dimension zero the manifold boundaries are empty and there is no
orientation comparison at a boundary point. Empty and disconnected boundaries
are allowed in positive dimension.

Not stated here: the tangent-space argument already known to the asker, and the
request for a particular proof length.

Numerical controls used the two oriented intervals glued along their
endpoints and the two oriented triangles glued along their edges, giving
a circle and a sphere respectively. In each case we added the signed
boundary coefficient vectors in the common boundary. The sums were
(0, 0) and (0, 0, 0) for orientations induced from the gluing. Flipping
just one piece gave (-2, 2) and (2, -2, 2).
-/
theorem main :
    ∀ (k : ℕ) (M N : Type u) [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
    [ChartedSpace (EuclideanHalfSpace (k + 1)) N]
    [IsManifold (𝓡∂ (k + 1)) ∞ M] [IsManifold (𝓡∂ (k + 1)) ∞ N]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) (Boundary k M)]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) (Boundary k N)]
    [IsManifold (𝓡 k) ∞ (Boundary k M)] [IsManifold (𝓡 k) ∞ (Boundary k N)]
    (hM : ContMDiff (𝓡 k) (𝓡∂ (k + 1)) ∞ (Subtype.val : Boundary k M → M))
    (hN : ContMDiff (𝓡 k) (𝓡∂ (k + 1)) ∞ (Subtype.val : Boundary k N → N))
    (hMImm : ∀ x, Function.Injective
      (mfderiv (𝓡 k) (𝓡∂ (k + 1)) (Subtype.val : Boundary k M → M) x))
    (hNImm : ∀ x, Function.Injective
      (mfderiv (𝓡 k) (𝓡∂ (k + 1)) (Subtype.val : Boundary k N → N) x))
    (φ : Boundary k M ≃ₘ⟮𝓡 k, 𝓡 k⟯ Boundary k N),
    let iM := subsetInclusion ((𝓡∂ (k + 1)).boundary M)
    let iN := subsetInclusion ((𝓡∂ (k + 1)).boundary N)
    let f := boundaryMap φ
    let jM : TopCat.of M ⟶ Glued φ := pushout.inl iM (f ≫ iN)
    let jN : TopCat.of N ⟶ Glued φ := pushout.inr iM (f ≫ iN)
    ∀ (c : Chain (Glued φ) (k + 1))
      (m : Chain (TopCat.of M) (k + 1)) (n : Chain (TopCat.of N) (k + 1))
      (bM : Chain (TopCat.of (Boundary k M)) k) (bN : Chain (TopCat.of (Boundary k N)) k),
      chainBoundary (Glued φ) k c = 0 →
      chainBoundary (TopCat.of M) k m = pushChain iM k bM →
      chainBoundary (TopCat.of N) k n = pushChain iN k bN →
      IsFundamentalAt k Set.univ c →
      IsFundamentalAt k ((𝓡∂ (k + 1)).interior M) m →
      IsFundamentalAt k ((𝓡∂ (k + 1)).interior N) n →
      SameRelativeClass (iN ≫ jN) (k + 1) c
        (pushChain jM (k + 1) m + pushChain jN (k + 1) n) →
      ∃ w : Chain (TopCat.of (Boundary k N)) (k + 1),
        chainBoundary (TopCat.of (Boundary k N)) k w = pushChain f k bM + bN := by
  sorry

end OMA.S_mo_54278
