import Mathlib

/-!
# Global sections for torus fiber bundle

Source: https://mathoverflow.net/questions/150701
Asked by Benoit. Credit: @evnsnclr

This states the last question in part 2. For a locally trivial torus bundle between
smooth manifolds with the indicated short exact sequence of fundamental groups,
a torsion extension class implies that the pullback bundle has a section over
some finite cover of the base.

The opening sentence is interpreted with the usual Hausdorff, second-countable,
finite-dimensional smooth manifolds without boundary. The local trivializations are
topological, as Benoit specifies in comment 386722, and sections are continuous.
The torus is a finite product of the circle ℝ/ℤ, with no choice of a principal
bundle structure, as clarified in comment 386505. The single sequence of
fundamental groups in part 2 is read on a connected base with compatible
basepoints. The fiber over the image of the chosen total-space point is the
pointed torus in that sequence. The arrows are induced by inclusion and projection.

The torsion condition uses a normalized set-theoretic lift and its factor cocycle.
A positive multiple of the cocycle must be a coboundary for the conjugation
action on the fiber group. In multiplicative notation this multiple is a power,
and the coboundary equality is written in the total-space group using the
injective inclusion. The last sentence of part 2 is read using a surjective
finite-sheeted covering map. A continuous lift of that map to the total space
is equivalent to a section of the pullback.

Controls: the product bundle has the trivial factor cocycle with multiplier one
and the identity cover. For the nonsplit extensions of ℤ/m by ℤ² with total
group ℤ², the inclusion sends (a,b) to (ma,b) and the quotient reduces the first
coordinate. For m = 2, 3, 4, checked numerically that the m-fold carry cocycle
equals the coboundary of the residue representative in the first coordinate.
This checks the torsion condition even when the extension does not split over
the original group.

Not stated here: part 1 asks for the obstruction and its Leray description.
The first question in part 2 asks for the separate comparison between the
obstruction and the group extension class.
-/

namespace OMA.S_mo_150701

open scoped Manifold ContDiff

universe u v

/-- Torsion of the class of an extension with abelian kernel. -/
def HasTorsionExtensionClass {A E G : Type*} [Group A] [Group E] [Group G]
    (i : A →* E) (p : E →* G) : Prop :=
  ∃ (lift : G → E) (factor : G → G → A),
    Function.RightInverse lift p ∧ lift 1 = 1 ∧
    (∀ g h, i (factor g h) = lift g * lift h * (lift (g * h))⁻¹) ∧
    ∃ (m : ℕ) (cochain : G → A), 0 < m ∧
      ∀ g h, (i (factor g h)) ^ m =
        i (cochain g) * (lift g * i (cochain h) * (lift g)⁻¹) *
          (i (cochain (g * h)))⁻¹

abbrev FiberAt {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    (p : C(X, B)) (b : B) :=
  {x : X // p x = b}

noncomputable def fiberInclusionOnFundamentalGroup {X B : Type*} [TopologicalSpace X]
    [TopologicalSpace B] (p : C(X, B)) (x : X) :
    FundamentalGroup (FiberAt p (p x)) ⟨x, rfl⟩ →* FundamentalGroup X x :=
  FundamentalGroup.map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(FiberAt p (p x), X)) ⟨x, rfl⟩

def HasSectionAfterFiniteCover {X : Type u} {B : Type v}
    [TopologicalSpace X] [TopologicalSpace B] (p : C(X, B)) : Prop :=
  ∃ (B' : Type v) (_ : TopologicalSpace B') (q : C(B', B)),
    IsCoveringMap q ∧ Function.Surjective q ∧
    (∀ b : B, Finite (FiberAt q b)) ∧
    ∃ s : C(B', X), ∀ y, p (s y) = q y

theorem main : ∀ (X : Type u) (B : Type v) (dimX dimB n : ℕ)
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (EuclideanSpace ℝ (Fin dimX)) X] [IsManifold (𝓡 dimX) ∞ X]
    [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [ConnectedSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin dimB)) B] [IsManifold (𝓡 dimB) ∞ B]
    (p : C(X, B)) (x : X)
    (_ : ∀ b : B, ∃ t : Bundle.Trivialization (Fin n → UnitAddCircle) p,
      b ∈ t.baseSet),
    let i := fiberInclusionOnFundamentalGroup p x
    let p₁ := FundamentalGroup.map p x
    Function.Injective i → Function.MulExact i p₁ → Function.Surjective p₁ →
    HasTorsionExtensionClass i p₁ → HasSectionAfterFiniteCover p := by
  sorry

end OMA.S_mo_150701
