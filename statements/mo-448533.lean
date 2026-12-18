import Mathlib

/-!
# Path category and classifying space

Source: https://mathoverflow.net/questions/448533
Credit: @samuelkahessay

The author xuexing lu specifies in a comment that paths are identified by
diffeomorphisms of the closed interval. "Directed" means endpoint-preserving.
We take the action of a continuous map on a path to be postcomposition.
These conventions matter for the premise that P is a functor.

We answer the three questions together.
* Even allowing any choice of a small category at each X, a homotopy
  equivalence with its classifying space for every X is impossible. The
  CW-type issue was raised in the comments on the question.
* Without needing composition in P, at the canonical vertices of G(D)
  there is a path (equivalently a class of directed paths) precisely for
  pairs related by zigzags in D. A one-way arrow category cannot even
  embed fully faithfully in any such path category.
* The indicated P itself cannot be defined as a functor, even allowing
  arbitrary choices of composition and identities. Consequently there
  is no adjunction or pair of inverse functors with G as posed.
-/

namespace OMA.S_mo_448533

open CategoryTheory Set Simplicial unitInterval
open scoped ContDiff
universe u

/-- Equivalence of representatives under oriented interval diffeomorphisms.
Smoothness up to the boundary is expressed using real functions restricted
to the closed interval, in both directions. -/
def SamePath {X : Type*} [TopologicalSpace X] (p q : C(I, X)) : Prop :=
  ∃ (e : I ≃ₜ I) (f g : ℝ → ℝ), e 0 = 0 ∧ e 1 = 1 ∧ StrictMono e ∧
    ContDiffOn ℝ ∞ f (Icc 0 1) ∧ ContDiffOn ℝ ∞ g (Icc 0 1) ∧
    (∀ t : I, f t = e t) ∧ (∀ t : I, g t = e.symm t) ∧ ∀ t, p t = q (e t)

/-- Category and functor laws expressed on representatives. The object
map is the underlying function, the arrow map is postcomposition.
Both respect identities and composition of maps definitionally. A
multiplication is only constrained for composable pairs. Requiring a
representative for each product does not require any continuity of the
choice, and products need only be well-defined up to SamePath. -/
def PathFunctorExists : Prop :=
  ∃ (one : ∀ X : TopCat.{0}, X → C(I, X))
    (mul : ∀ X : TopCat.{0}, C(I, X) → C(I, X) → C(I, X)),
  (∀ (X : TopCat.{0}) (x : X), one X x 0 = x ∧ one X x 1 = x) ∧
  (∀ (X : TopCat.{0}) (p q : C(I, X)), p 1 = q 0 →
    mul X p q 0 = p 0 ∧ mul X p q 1 = q 1) ∧
  (∀ (X : TopCat.{0}) (p : C(I, X)), SamePath (mul X (one X (p 0)) p) p) ∧
  (∀ (X : TopCat.{0}) (p : C(I, X)), SamePath (mul X p (one X (p 1))) p) ∧
  (∀ (X : TopCat.{0}) (p q r : C(I, X)), p 1 = q 0 → q 1 = r 0 →
    SamePath (mul X (mul X p q) r) (mul X p (mul X q r))) ∧
  (∀ (X : TopCat.{0}) (p q p' q' : C(I, X)), p 1 = q 0 →
    SamePath p p' → SamePath q q' → SamePath (mul X p q) (mul X p' q')) ∧
  (∀ (X Y : TopCat.{0}) (f : C(X, Y)) (x : X),
    SamePath (f.comp (one X x)) (one Y (f x))) ∧
  (∀ (X Y : TopCat.{0}) (f : C(X, Y)) (p q : C(I, X)), p 1 = q 0 →
    SamePath (f.comp (mul X p q)) (mul Y (f.comp p) (f.comp q)))

/-- The usual inclusion of objects as vertices of the classifying space. -/
noncomputable def vertex {D : Type u} [SmallCategory D] (x : D) :
    SSet.toTop.obj (nerve D) :=
  TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app (nerve D)).app _ (nerveEquiv.symm x))

theorem main :
    (¬ ∀ X : TopCat.{0}, ∃ (D : Type u) (_ : SmallCategory D),
      Nonempty (ContinuousMap.HomotopyEquiv X (SSet.toTop.obj (nerve D)))) ∧
    (∀ (D : Type u) [SmallCategory D] (x y : D),
      Nonempty (Path (vertex x) (vertex y)) ↔ Zigzag x y) ∧
    (∀ X : TopCat.{u}, ¬ ∃ f : Fin 2 → X, ∀ i j, i ≤ j ↔ Nonempty (Path (f i) (f j))) ∧
    ¬ PathFunctorExists := by
  sorry

end OMA.S_mo_448533

