import Mathlib

/-!
# Flatness, "Continuously varying fibers", and bordism (the bordism-to-flatness direction)

Source: https://mathoverflow.net/questions/343304 (user30211, 7 October 2019)
Credit: @sobrien032

Question (MathOverflow 343304). “How might we express that
$F_U : \mathcal{O}_I(U) \rightarrow \mathcal{O}_X(F^{-1}(U))$ is a flat map in terms of boordisms?
Perhaps boordisms correspond to flat maps of $C^{\infty}$-schemes $F : X \rightarrow I$?”

Scope: narrower than the question. main states that every parametrized smooth manifold bordism of positive dimension over the unit interval induces a flat map on sections over every open subset of the interval. It leaves out the converse and the questions asking for geometric characterizations of flatness.

`main` states the affirmative forward implication of the suggested correspondence.

* The unit interval `Interval` is the real closed interval with Mathlib's smooth
  manifold-with-boundary structure. The source is a positive-dimensional Hausdorff,
  second-countable smooth real manifold with boundary, modeled on the Euclidean half-space.
* A parametrized bordism is a proper smooth map whose manifold boundary is exactly the
  union of the two endpoint fibers. Both endpoints are regular values. Regularity is
  expressed using the differential of the real-valued height, since the inclusion of
  the interval into the real line is an isomorphism on tangent spaces. This allows the
  interior critical levels of the bordism pictured in the question.
* The smooth manifolds carry their usual sheaves of smooth real functions, including
  smoothness up to the boundary. `sectionPullback` is the section map of Mathlib's
  `smoothSheafCommRingHom`, given by precomposition on the inverse image of the open set.
  Flatness means ordinary commutative ring flatness.
* The request for geometric intuition and the broader question with arbitrary
  smooth-scheme target are requests for explanations and are omitted.
-/

namespace OMA.S_mo_343304

open TopologicalSpace Opposite
open scoped Manifold ContDiff

local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

abbrev Interval := Set.Icc (0 : ℝ) 1

/-- A smooth height on a manifold whose boundary consists of its regular endpoint fibers. -/
def IsBordismHeight {n : ℕ} [NeZero n] {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace n) X] [IsManifold (𝓡∂ n) ∞ X]
    (F : C^∞⟮𝓡∂ n, X; 𝓡∂ 1, Interval⟯) : Prop :=
  IsProperMap (F : X → Interval) ∧
  (∀ x : X, x ∈ (𝓡∂ n).boundary X ↔ F x = ⊥ ∨ F x = ⊤) ∧
  (∀ x : X, F x = ⊥ ∨ F x = ⊤ →
    Function.Surjective (mfderiv (𝓡∂ n) 𝓘(ℝ) (fun y : X => (F y : ℝ)) x))

/-- The map on smooth real sections over an open subset of the target. -/
noncomputable def sectionPullback {n : ℕ} [NeZero n] {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace n) X] [IsManifold (𝓡∂ n) ∞ X]
    (F : C^∞⟮𝓡∂ n, X; 𝓡∂ 1, Interval⟯) (U : Opens Interval) :=
  ((F.contMDiff.smoothSheafCommRingHom (I := 𝓘(ℝ)) (R := ℝ) (𝓡∂ 1) Interval F).hom.app
    (op U)).hom

theorem main : ∀ (n : ℕ) [NeZero n] (X : Type) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace (EuclideanHalfSpace n) X]
    [IsManifold (𝓡∂ n) ∞ X] (F : C^∞⟮𝓡∂ n, X; 𝓡∂ 1, Interval⟯),
    IsBordismHeight F → ∀ U : Opens Interval, (sectionPullback F U).Flat := by
  sorry

end OMA.S_mo_343304
